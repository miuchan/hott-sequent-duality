import CubicalRankedWallChartConversion

namespace NatCubical.RankedFiniteWalls

open BoundSides (CubeSub)
open SimpleFunctions (Ty ReductionPath)
open NatCubical.Glue.Sections (CubeEquivalent cube_lift_identity)

variable {rank : Ty}

theorem FaceJoin.symm {left right : Term rank Γ d A} (join : FaceJoin left right) : FaceJoin right left := by
  obtain ⟨_, _, one, next, same⟩ := join
  exact ⟨_, _, next, one, same.symm⟩

private theorem FaceJoin.under {left right : Term rank Γ d A} (join : FaceJoin left right)
    (context : Term rank Γ d A → Term rank Δ e B)
    (steps : ∀ {a b}, Step rank a b → Step rank (context a) (context b))
    (faces : ∀ {a b}, SameFaces rank a b → SameFaces rank (context a) (context b)) :
    FaceJoin (context left) (context right) := by
  obtain ⟨_, _, one, next, same⟩ := join
  exact ⟨_, _, one.lift context (fun move => .single (steps move)),
    next.lift context (fun move => .single (steps move)), faces same⟩

private def WallFaceJoin (left right : Walls rank Γ d) : Prop :=
  ∃ a b, WallSteps left a ∧ WallSteps right b ∧ WallFaces rank a b

abbrev FaceLocalAt (term : Term rank Γ d A) : Prop :=
  ∀ {left right}, Step rank term left → Step rank term right → FaceJoin left right

private abbrev WallFaceLocalAt (walls : Walls rank Γ d) : Prop :=
  ∀ {left right}, WallStep rank walls left → WallStep rank walls right → WallFaceJoin left right

private theorem box_faceLocal (cap : Term rank Γ d rank) (walls : Walls rank Γ d)
    (ready : walls.checkEndpointCharts = true) (capLocal : FaceLocalAt cap)
    (sideLocal : WallFaceLocalAt walls) : FaceLocalAt (.box cap walls) := by
  intro left right first next
  cases first with
  | full _ chosen =>
    cases next with
    | full _ selected =>
      have first := Active.reindex CubeSub.identity chosen
      have next := Active.reindex CubeSub.identity selected
      have tied := walls.checked_full_peak ready CubeSub.identity first next
      simpa only [Walls.reindex_identity, cube_lift_identity, Term.reindex_identity] using tied
    | cap _ change => exact (full_cap_peak change chosen).symm.faceJoin
    | walls _ change => exact (full_wall_step_peak cap chosen change).faceJoin
  | cap _ change =>
    cases next with
    | full _ chosen => exact (full_cap_peak change chosen).faceJoin
    | cap _ other =>
      exact (capLocal change other).under (fun value => Term.box value walls)
        (Step.cap walls) (fun related => .box related (WallFaces.refl walls))
    | walls _ sideChange => exact (independent_box change sideChange).faceJoin
  | walls _ change =>
    cases next with
    | full _ chosen => exact (full_wall_step_peak cap chosen change).symm.faceJoin
    | cap _ capChange => exact (independent_box capChange change).symm.faceJoin
    | walls _ other =>
      obtain ⟨left, right, a, b, agree⟩ := sideLocal change other
      exact ⟨.box cap left, .box cap right, Steps.box (.refl cap) a, Steps.box (.refl cap) b,
        .box (SameFaces.refl cap) agree⟩

private theorem app_faceLocal (fn : Term rank Γ d (.arrow A B)) (arg : Term rank Γ d A)
    (fnLocal : FaceLocalAt fn) (argLocal : FaceLocalAt arg) : FaceLocalAt (.app fn arg) := by
  intro left right one two
  cases one with
  | beta operand body =>
    cases two with
    | beta _ _ => exact (Joinable.refl _).faceJoin
    | fn _ moved => exact (app_beta_fn_peak body arg moved).faceJoin
    | arg _ moved => exact (beta_argument_peak body moved).faceJoin
  | fn _ change =>
    cases two with
    | beta operand body => exact (app_beta_fn_peak body arg change).symm.faceJoin
    | fn _ other =>
      exact (fnLocal change other).under (fun function => .app function arg)
        (Step.fn arg) (fun same => .app same (SameFaces.refl arg))
    | arg _ moved => exact (independent_application change moved).faceJoin
  | arg _ change =>
    cases two with
    | beta _ body => exact (beta_argument_peak body change).symm.faceJoin
    | fn _ moved => exact (independent_application moved change).symm.faceJoin
    | arg _ other =>
      exact (argLocal change other).under (Term.app fn)
        (Step.arg fn) (fun same => .app (SameFaces.refl fn) same)

private theorem cut_faceLocal (arg : Term rank Γ d A) (body : Term rank (A :: Γ) d B)
    (argLocal : FaceLocalAt arg) (bodyLocal : FaceLocalAt body) : FaceLocalAt (.cut arg body) := by
  intro left right one two
  cases one with
  | principal _ _ =>
    cases two with
    | principal _ _ => exact (Joinable.refl _).faceJoin
    | cutArg _ moved => exact (principal_argument_peak body moved).faceJoin
    | cutBody _ moved => exact (principal_body_peak arg moved).faceJoin
  | cutArg _ change =>
    cases two with
    | principal _ _ => exact (principal_argument_peak body change).symm.faceJoin
    | cutArg _ other =>
      exact (argLocal change other).under (fun operand => .cut operand body)
        (Step.cutArg body) (fun same => .cut same (SameFaces.refl body))
    | cutBody _ moved => exact (independent_cut change moved).faceJoin
  | cutBody _ change =>
    cases two with
    | principal _ _ => exact (principal_body_peak arg change).symm.faceJoin
    | cutArg _ moved => exact (independent_cut moved change).symm.faceJoin
    | cutBody _ other =>
      exact (bodyLocal change other).under (Term.cut arg)
        (Step.cutBody arg) (fun same => .cut (SameFaces.refl arg) same)

mutual
def Term.checkChartCoherent : Term rank Γ d A → Bool
  | .var _ => true
  | .lam body => body.checkChartCoherent
  | .app fn arg => fn.checkChartCoherent && arg.checkChartCoherent
  | .cut arg body => arg.checkChartCoherent && body.checkChartCoherent
  | .box cap walls => cap.checkChartCoherent && (walls.checkChartCoherent && walls.checkEndpointCharts)

def Walls.checkChartCoherent : Walls rank Γ d → Bool
  | .nil => true
  | .cons _ side rest => side.checkChartCoherent && rest.checkChartCoherent
end

mutual
/-- Source certificates for competing endpoints give all local joins
modulo guard equality. The ordinary mixed peaks retain their original
literal joins. -/
theorem Term.chartCoherent_local : (term : Term rank Γ d A) → term.checkChartCoherent = true → FaceLocalAt term
  | .var _, _, _, _, impossible, _ => by cases impossible
  | .lam body, coherent, _, _, first, next => by
    obtain ⟨_, rfl, l⟩ := lambda_step_inv first
    obtain ⟨_, rfl, r⟩ := lambda_step_inv next
    exact (body.chartCoherent_local coherent l r).under Term.lam Step.lam SameFaces.lam
  | .app fn arg, coherent, _, _, first, next => by
    have done := (Bool.and_eq_true _ _).mp coherent
    exact app_faceLocal fn arg (fn.chartCoherent_local done.1) (arg.chartCoherent_local done.2) first next
  | .cut arg body, coherent, _, _, first, next => by
    have done := (Bool.and_eq_true _ _).mp coherent
    exact cut_faceLocal arg body (arg.chartCoherent_local done.1) (body.chartCoherent_local done.2) first next
  | .box cap walls, coherent, _, _, first, next => by
    have done := (Bool.and_eq_true _ _).mp coherent
    have fields := (Bool.and_eq_true _ _).mp done.2
    exact box_faceLocal cap walls fields.2 (cap.chartCoherent_local done.1) (walls.chartCoherent_local fields.1) first next

private theorem Walls.chartCoherent_local : (walls : Walls rank Γ d) → walls.checkChartCoherent = true →
    WallFaceLocalAt walls
  | .nil, _, _, _, impossible, _ => by cases impossible
  | .cons guard side rest, coherent, _, _, first, next => by
    have done := (Bool.and_eq_true _ _).mp coherent
    cases first with
    | head _ _ step =>
      cases next with
      | head _ _ other =>
        obtain ⟨left, right, a, b, same⟩ := side.chartCoherent_local done.1 step other
        exact ⟨.cons guard left rest, .cons guard right rest,
          WallSteps.cons guard a (.refl _), WallSteps.cons guard b (.refl _),
          .cons rfl same (WallFaces.refl rest)⟩
      | tail _ _ later =>
        exact ⟨_, _, .single (.tail guard _ later), .single (.head guard _ step), WallFaces.refl _⟩
    | tail _ _ step =>
      cases next with
      | head _ _ other =>
        exact ⟨_, _, .single (.head guard _ other), .single (.tail guard _ step), WallFaces.refl _⟩
      | tail _ _ other =>
        obtain ⟨left, right, a, b, same⟩ := rest.chartCoherent_local done.2 step other
        exact ⟨.cons guard side left, .cons guard side right,
          WallSteps.cons guard (.refl _) a, WallSteps.cons guard (.refl _) b,
          .cons rfl (SameFaces.refl side) same⟩
end

def ChartCoherentFrom (term : Term rank Γ d A) : Prop :=
  ∀ reached, Steps term reached → reached.checkChartCoherent = true

def FaceConfluentFrom (term : Term rank Γ d A) : Prop :=
  ∀ {left right}, Steps term left → Steps term right → FaceJoin left right

/-- Local joins combine by replaying out of related guards, so the
Newman argument needs only coherence of the actually reachable terms. -/
theorem ChartCoherentFrom.confluent {term : Term rank Γ d A} (stable : ChartCoherentFrom term) :
    FaceConfluentFrom term := by
  induction term using (stronglyNormalizing rank Γ d A).induction with
  | h term earlier =>
    intro left right leftPath rightPath
    cases leftPath with
    | refl => exact (show Joinable term right from ⟨right, rightPath, .refl _⟩).faceJoin
    | more leftStep tailLeft =>
      cases rightPath with
      | refl => exact (show Joinable left term from ⟨left, .refl _, .more leftStep tailLeft⟩).faceJoin
      | more rightStep tailRight =>
        obtain ⟨_, _, fromFirst, fromSecond, meet⟩ :=
          term.chartCoherent_local (stable term (.refl _)) leftStep rightStep
        obtain ⟨_, _, fromLeft, fromCross, sameFirst⟩ :=
          earlier _ leftStep (fun _ path => stable _ (.more leftStep path)) tailLeft fromFirst
        obtain ⟨_, replayedCross, crosses⟩ := fromCross.faces_transport meet
        obtain ⟨_, _, moreCross, fromRight, sameSecond⟩ :=
          earlier _ rightStep (fun _ path => stable _ (.more rightStep path))
            (fromSecond.trans replayedCross) tailRight
        obtain ⟨_, replayedLeft, finish⟩ := moreCross.faces_transport (crosses.symm.trans sameFirst.symm)
        exact ⟨_, _, fromLeft.trans replayedLeft, fromRight, finish.symm.trans sameSecond⟩

def Term.checkChartCoherentFrom (term : Term rank Γ d A) : Bool :=
  term.checkReachable Term.checkChartCoherent

theorem Term.checkChartCoherentFrom_iff (term : Term rank Γ d A) :
    term.checkChartCoherentFrom = true ↔ ChartCoherentFrom term :=
  term.checkReachable_iff Term.checkChartCoherent

theorem Term.checked_face_confluent (term : Term rank Γ d A) (accepted : term.checkChartCoherentFrom = true) :
    FaceConfluentFrom term :=
  (term.checkChartCoherentFrom_iff.mp accepted).confluent

/-- Test every terminal result at the current cube against the
chosen result, comparing canonical guard labels exactly. -/
def Term.checkFaceConfluence (term : Term rank Γ d A) : Bool :=
  (term.findFinish (fun result => !result.canonicalFaces.literalEqual
    term.normalize.normal.canonicalFaces)).isNone

theorem Term.checkFaceConfluence_iff (term : Term rank Γ d A) :
    term.checkFaceConfluence = true ↔ FaceConfluentFrom term := by
  let reference := term.normalize
  let rejects := fun result : Term rank Γ d A => !result.canonicalFaces.literalEqual reference.normal.canonicalFaces
  constructor
  · intro passed left right fromLeft fromRight
    have inspect {final : Term rank Γ d A} (path : Steps term final) (done : Terminal final) :
        SameFaces rank final reference.normal := by
      by_cases same : final.canonicalFaces = reference.normal.canonicalFaces
      · exact (final.canonicalFaces_eq_iff _).mp same
      · have miss : rejects final = true := by
          change (!final.canonicalFaces.literalEqual reference.normal.canonicalFaces) = true
          cases compared : final.canonicalFaces.literalEqual reference.normal.canonicalFaces with
          | false => rfl
          | true => exact (same ((final.canonicalFaces.literalEqual_iff _).mp compared)).elim
        have found := term.findFinish_complete rejects ⟨final, path, done, miss⟩
        change (term.findFinish rejects).isNone = true at passed
        cases seen : term.findFinish rejects with
        | none => simp [seen] at found
        | some other => simp [seen] at passed
    let leftEnd := left.normalize
    let rightEnd := right.normalize
    have leftFaces := inspect (fromLeft.trans leftEnd.path) leftEnd.terminal
    have rightFaces := inspect (fromRight.trans rightEnd.path) rightEnd.terminal
    exact ⟨leftEnd.normal, rightEnd.normal, leftEnd.path, rightEnd.path, leftFaces.trans rightFaces.symm⟩
  · intro confluence
    change (term.findFinish rejects).isNone = true
    cases seen : term.findFinish rejects with
    | none => rfl
    | some other =>
      obtain ⟨_, _, fromOther, fromReference, faces⟩ := confluence other.path reference.path
      have old := Terminal.eq_of_steps other.terminal fromOther
      have new := Terminal.eq_of_steps reference.terminal fromReference
      have matched : SameFaces rank other.result reference.normal := new.symm ▸ old.symm ▸ faces
      have accepts := (other.result.canonicalFaces.literalEqual_iff _).mpr matched.canonical_eq
      have contradictory := other.accepted
      change (!other.result.canonicalFaces.literalEqual reference.normal.canonicalFaces) = true at contradictory
      rw [accepts] at contradictory
      contradiction

theorem Term.checked_face_resume (term : Term rank Γ d A) (sub : CubeSub d e)
    (accepted : (term.reindex sub).checkFaceConfluence = true) :
    SameFaces rank (term.normalize.normal.reindex sub).normalize.normal (term.reindex sub).normalize.normal := by
  let resumed := (term.normalize.normal.reindex sub).normalize
  let direct := (term.reindex sub).normalize
  have confluent : FaceConfluentFrom (term.reindex sub) :=
    (term.reindex sub).checkFaceConfluence_iff.mp accepted
  obtain ⟨_, _, fromResume, fromDirect, matched⟩ :=
    confluent ((term.pulledNormalization sub).trans resumed.path) direct.path
  have old := Terminal.eq_of_steps resumed.terminal fromResume
  have new := Terminal.eq_of_steps direct.terminal fromDirect
  exact new.symm ▸ old.symm ▸ matched

def faceSetoid (rank : Ty) (Γ : List Ty) (d : Nat) (A : Ty) : Setoid (Term rank Γ d A) where
  r := SameFaces rank
  iseqv := ⟨SameFaces.refl, SameFaces.symm, SameFaces.trans⟩

abbrev GuardQuotient (rank : Ty) (Γ : List Ty) (d : Nat) (A : Ty) :=
  Quotient (faceSetoid rank Γ d A)

namespace GuardQuotient

def quote (term : Term rank Γ d A) : GuardQuotient rank Γ d A :=
  Quotient.mk _ term

theorem quote_eq_iff (left right : Term rank Γ d A) : quote left = quote right ↔ SameFaces rank left right :=
  ⟨Quotient.exact, fun same => @Quotient.sound _ (faceSetoid rank Γ d A) left right same⟩

def Step (left right : GuardQuotient rank Γ d A) : Prop :=
  ∃ first next : Term rank Γ d A, quote first = left ∧ quote next = right ∧ RankedFiniteWalls.Step rank first next

abbrev Steps : GuardQuotient rank Γ d A → GuardQuotient rank Γ d A → Prop :=
  ReductionPath Step

theorem Step.replay {term : Term rank Γ d A} {next : GuardQuotient rank Γ d A}
    (move : Step (quote term) next) :
    ∃ written, RankedFiniteWalls.Step rank term written ∧ quote written = next := by
  obtain ⟨first, after, start, finish, step⟩ := move
  obtain ⟨written, replayed, same⟩ := step.faces_transport ((quote_eq_iff _ _).mp start)
  exact ⟨written, replayed, ((quote_eq_iff _ _).mpr same).symm.trans finish⟩

theorem Steps.replay {first final : GuardQuotient rank Γ d A} (path : Steps first final)
    (term : Term rank Γ d A) (start : quote term = first) :
    ∃ written, RankedFiniteWalls.Steps term written ∧ quote written = final := by
  induction path generalizing term with
  | refl => exact ⟨term, .refl _, start⟩
  | more move _ later =>
    have localMove : Step (quote term) _ := start.symm ▸ move
    obtain ⟨middle, represented, now⟩ := localMove.replay
    obtain ⟨written, tail, finish⟩ := later middle now
    exact ⟨written, .more represented tail, finish⟩

theorem quote_steps {left right : Term rank Γ d A} (path : RankedFiniteWalls.Steps left right) :
    Steps (quote left) (quote right) :=
  path.lift quote (fun move => .single ⟨_, _, rfl, rfl, move⟩)

/-- Matching guards can be changed between any two steps without
losing a strictly terminating progression of actual representatives. -/
theorem stronglyNormalizing (rank : Ty) (Γ : List Ty) (d : Nat) (A : Ty) :
    WellFounded (fun next first : GuardQuotient rank Γ d A => Step first next) := by
  have every (term : Term rank Γ d A) :
      Acc (fun next first : GuardQuotient rank Γ d A => Step first next) (quote term) := by
    induction term using (RankedFiniteWalls.stronglyNormalizing rank Γ d A).induction with
    | h term earlier =>
      apply Acc.intro
      intro target move
      obtain ⟨written, progressed, equal⟩ := Step.replay move
      exact equal ▸ earlier written progressed
  exact ⟨fun q => Quotient.inductionOn q every⟩

def ConfluentFrom (q : GuardQuotient rank Γ d A) : Prop :=
  ∀ {left right}, Steps q left → Steps q right →
    ∃ common, Steps left common ∧ Steps right common

theorem confluent_iff (term : Term rank Γ d A) :
    ConfluentFrom (quote term) ↔ FaceConfluentFrom term := by
  constructor
  · intro coherent left right fromLeft fromRight
    obtain ⟨_, earlier, next⟩ := coherent (quote_steps fromLeft) (quote_steps fromRight)
    obtain ⟨a, leftPath, leftEnd⟩ := earlier.replay left rfl
    obtain ⟨b, rightPath, rightEnd⟩ := next.replay right rfl
    exact ⟨a, b, leftPath, rightPath, (quote_eq_iff _ _).mp (leftEnd.trans rightEnd.symm)⟩
  · intro coherent qLeft qRight fromLeft fromRight
    obtain ⟨l, pathLeft, readsLeft⟩ := fromLeft.replay term rfl
    obtain ⟨r, pathRight, readsRight⟩ := fromRight.replay term rfl
    obtain ⟨leftEnd, rightEnd, a, b, equal⟩ := coherent pathLeft pathRight
    exact ⟨quote leftEnd, readsLeft ▸ quote_steps a,
      ((quote_eq_iff _ _).mpr equal).symm ▸ readsRight ▸ quote_steps b⟩

theorem check_iff (term : Term rank Γ d A) :
    term.checkFaceConfluence = true ↔ ConfluentFrom (quote term) :=
  term.checkFaceConfluence_iff.trans (confluent_iff term).symm

def reindex (input : GuardQuotient rank Γ d A) (sub : CubeSub d e) : GuardQuotient rank Γ e A :=
  Quotient.lift (fun term => quote (term.reindex sub))
    (fun _ _ same => (quote_eq_iff _ _).mpr (SameFaces.reindex (fun _ _ => rfl) same)) input

theorem reindex_identity (input : GuardQuotient rank Γ d A) : reindex input CubeSub.identity = input := by
  refine Quotient.inductionOn input ?_
  intro written
  exact congrArg quote written.reindex_identity

theorem reindex_comp (input : GuardQuotient rank Γ d A) (first : CubeSub d e) (next : CubeSub e f) :
    reindex (reindex input first) next = reindex input (first.thenDo next) := by
  refine Quotient.inductionOn input ?_
  intro written
  exact congrArg quote (Term.reindex_comp first next written)

theorem reindex_equivalent (input : GuardQuotient rank Γ d A) {first next : CubeSub d e}
    (same : CubeEquivalent first next) : reindex input first = reindex input next := by
  refine Quotient.inductionOn input ?_
  intro written
  exact (quote_eq_iff _ _).mpr ((SameFaces.refl written).reindex same)

theorem Step.reindex (sub : CubeSub d e) {left right : GuardQuotient rank Γ d A}
    (step : Step left right) : Step (reindex left sub) (reindex right sub) := by
  obtain ⟨first, next, rfl, rfl, moved⟩ := step
  exact ⟨first.reindex sub, next.reindex sub, rfl, rfl, RankedFiniteWalls.Step.reindex sub moved⟩

mutual
def CutFree : Term rank Γ d A → Prop
  | .var _ => True
  | .lam body => CutFree body
  | .app fn arg => CutFree fn ∧ CutFree arg
  | .cut _ _ => False
  | .box cap walls => CutFree cap ∧ WallCutFree walls

def WallCutFree : Walls rank Γ d → Prop
  | .nil => True
  | .cons _ side tail => CutFree side ∧ WallCutFree tail
end

mutual
theorem cutFree_of_terminal : (term : Term rank Γ d A) → Terminal term → CutFree term
  | .var _, _ => True.intro
  | .lam body, done => cutFree_of_terminal body (fun _ step => done _ (.lam step))
  | .app fn arg, done =>
    ⟨cutFree_of_terminal fn (fun _ step => done _ (.fn arg step)),
      cutFree_of_terminal arg (fun _ step => done _ (.arg fn step))⟩
  | .cut arg body, done => done _ (.principal arg body)
  | .box cap walls, done =>
    ⟨cutFree_of_terminal cap (fun _ step => done _ (.cap walls step)),
      wallCutFree_of_terminal walls (fun _ step => done _ (.walls cap step))⟩

theorem wallCutFree_of_terminal : (walls : Walls rank Γ d) →
    (∀ next, ¬ WallStep rank walls next) → WallCutFree walls
  | .nil, _ => True.intro
  | .cons guard side tail, done =>
    ⟨cutFree_of_terminal side (fun _ step => done _ (.head guard tail step)),
      wallCutFree_of_terminal tail (fun _ step => done _ (.tail guard side step))⟩
end

/-- Choose a canonical guard representative before running the raw
normalizer, so the executable result is well defined on the quotient. -/
def normalize (input : GuardQuotient rank Γ d A) : GuardQuotient rank Γ d A :=
  Quotient.lift (fun written : Term rank Γ d A => quote written.canonicalFaces.normalize.normal)
    (fun _ _ same => congrArg (fun canonical => quote canonical.normalize.normal) (SameFaces.canonical_eq same)) input

theorem normalize_path (input : GuardQuotient rank Γ d A) : Steps input (normalize input) := by
  refine Quotient.inductionOn input ?_
  intro written
  change Steps (quote written) (quote written.canonicalFaces.normalize.normal)
  have start := (quote_eq_iff _ _).mpr written.same_canonicalFaces
  exact start.symm ▸ quote_steps written.canonicalFaces.normalize.path

theorem normalize_terminal (input : GuardQuotient rank Γ d A) :
    ∀ next, ¬ Step (normalize input) next := by
  refine Quotient.inductionOn input ?_
  intro written next moved
  obtain ⟨after, progressed, _⟩ := moved.replay
  exact written.canonicalFaces.normalize.terminal after progressed

theorem normalize_cutFree (input : GuardQuotient rank Γ d A) :
    ∃ representative : Term rank Γ d A, quote representative = normalize input ∧ CutFree representative := by
  refine Quotient.inductionOn input ?_
  intro written
  exact ⟨written.canonicalFaces.normalize.normal, rfl,
    cutFree_of_terminal _ written.canonicalFaces.normalize.terminal⟩

end GuardQuotient

namespace ChartExamples

private def variableTerm : Term .nat [.nat] d .nat := .var .here

private def firstWall : Term .nat [.nat] 2 .nat :=
  .box variableTerm (.cons .bottom variableTerm .nil)

private def nextWall : Term .nat [.nat] 2 .nat :=
  .box variableTerm (.cons (.meet (.literal 1 true) (.literal 1 false)) variableTerm .nil)

private def program : Term .nat [.nat] 1 .nat :=
  .box variableTerm (.cons .top firstWall (.cons .top nextWall .nil))

/-- Contradictory written guards can distinguish raw terminal terms,
even while every peak joins modulo the original face algebra. -/
theorem face_confluent_without_literal_confluence : FaceConfluentFrom program ∧ ¬ ConfluentFrom program := by
  refine ⟨program.checked_face_confluent (by cbv), ?_⟩
  intro same
  have rejected : program.checkConfluence = false := by cbv
  exact Bool.noConfusion (rejected.symm.trans (program.checkConfluence_iff.mpr same))

#guard !(ConflictingWalls.source.checkChartCoherent)
#guard program.checkChartCoherentFrom
#guard program.checkFaceConfluence

end ChartExamples

end NatCubical.RankedFiniteWalls
