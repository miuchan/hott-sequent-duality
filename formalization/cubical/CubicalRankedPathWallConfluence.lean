import CubicalRankedPathWallChartJoin

namespace NatCubical.RankedPathWalls

open BoundSides (CubeSub)
open SimpleFunctions (ReductionPath ReductionJoin)
open NatCubical.Glue.Sections (CubeEquivalent cube_lift_identity)

variable {rank : Shape}

private theorem CubeJoin.refl (term : Term rank Γ d A) : CubeJoin term term :=
  Joinable.cubeJoin (ReductionJoin.refl _ term)

theorem CubeJoin.symm {left right : Term rank Γ d A} (join : CubeJoin left right) : CubeJoin right left := by
  obtain ⟨_, _, one, next, same⟩ := join
  exact ⟨_, _, next, one, same.symm⟩

private theorem CubeJoin.under {left right : Term rank Γ d A} (join : CubeJoin left right)
    (context : Term rank Γ d A → Term rank Δ e B)
    (steps : ∀ {a b}, Step rank a b → Step rank (context a) (context b))
    (faces : ∀ {a b}, SameCube rank a b → SameCube rank (context a) (context b)) :
    CubeJoin (context left) (context right) := by
  obtain ⟨_, _, one, next, same⟩ := join
  exact ⟨_, _, one.lift context (fun move => .single (steps move)),
    next.lift context (fun move => .single (steps move)), faces same⟩

private def WallCubeJoin (left right : Walls rank Γ d) : Prop :=
  ∃ a b, WallSteps left a ∧ WallSteps right b ∧ WallCube rank a b

abbrev CubeLocalAt (term : Term rank Γ d A) : Prop :=
  ∀ {left right}, Step rank term left → Step rank term right → CubeJoin left right

private abbrev WallCubeLocalAt (walls : Walls rank Γ d) : Prop :=
  ∀ {left right}, WallStep rank walls left → WallStep rank walls right → WallCubeJoin left right

private theorem box_cubeLocal (cap : Term rank Γ d rank) (walls : Walls rank Γ d)
    (ready : walls.checkEndpointCharts = true) (capLocal : CubeLocalAt cap)
    (sideLocal : WallCubeLocalAt walls) : CubeLocalAt (.box cap walls) := by
  intro left right first next
  cases first with
  | full _ chosen =>
    cases next with
    | full _ selected =>
      have first := Active.reindex CubeSub.identity chosen
      have next := Active.reindex CubeSub.identity selected
      have tied := walls.checked_full_peak ready CubeSub.identity first next
      simpa only [Walls.reindex_identity, cube_lift_identity, Term.reindex_identity] using tied
    | cap _ change => exact (Joinable.cubeJoin (full_cap_peak change chosen)).symm
    | walls _ change => exact (full_wall_step_peak cap chosen change).cubeJoin
  | cap _ change =>
    cases next with
    | full _ chosen => exact (full_cap_peak change chosen).cubeJoin
    | cap _ other =>
      exact (capLocal change other).under (fun value => Term.box value walls)
        (Step.cap walls) (fun related => .box related (WallCube.refl walls))
    | walls _ sideChange => exact (independent_box change sideChange).cubeJoin
  | walls _ change =>
    cases next with
    | full _ chosen => exact (Joinable.cubeJoin (full_wall_step_peak cap chosen change)).symm
    | cap _ capChange => exact (Joinable.cubeJoin (independent_box capChange change)).symm
    | walls _ other =>
      obtain ⟨left, right, a, b, agree⟩ := sideLocal change other
      exact ⟨.box cap left, .box cap right, Steps.box (.refl cap) a, Steps.box (.refl cap) b,
        .box (SameCube.refl cap) agree⟩

private theorem app_cubeLocal (fn : Term rank Γ d (.arrow A B)) (arg : Term rank Γ d A)
    (fnLocal : CubeLocalAt fn) (argLocal : CubeLocalAt arg) : CubeLocalAt (.app fn arg) := by
  intro left right one two
  cases one with
  | beta operand body =>
    cases two with
    | beta _ _ => exact CubeJoin.refl _
    | fn _ moved => exact (app_beta_fn_peak body arg moved).cubeJoin
    | arg _ moved => exact (beta_argument_peak body moved).cubeJoin
  | fn _ change =>
    cases two with
    | beta operand body => exact (Joinable.cubeJoin (app_beta_fn_peak body arg change)).symm
    | fn _ other =>
      exact (fnLocal change other).under (fun function => .app function arg)
        (Step.fn arg) (fun same => .app same (SameCube.refl arg))
    | arg _ moved => exact (independent_application change moved).cubeJoin
  | arg _ change =>
    cases two with
    | beta _ body => exact (Joinable.cubeJoin (beta_argument_peak body change)).symm
    | fn _ moved => exact (Joinable.cubeJoin (independent_application moved change)).symm
    | arg _ other =>
      exact (argLocal change other).under (Term.app fn)
        (Step.arg fn) (fun same => .app (SameCube.refl fn) same)

private theorem path_app_cubeLocal (operand : Term rank Γ d (.path A)) (position : BoundSides.Dimension d)
    (operandLocal : CubeLocalAt operand) : CubeLocalAt (.pathApp operand position) := by
  intro left right first second
  cases first with
  | pathBeta body _ =>
    cases second with
    | pathBeta _ _ => exact CubeJoin.refl _
    | pathApp _ changed => exact (path_beta_operand_peak body position changed).cubeJoin
  | pathApp _ changed =>
    cases second with
    | pathBeta body _ => exact (Joinable.cubeJoin (path_beta_operand_peak body position changed)).symm
    | pathApp _ alsoChanged =>
      exact (operandLocal changed alsoChanged).under (fun p => Term.pathApp p position)
        (Step.pathApp position) (fun equal => .pathApp equal (fun _ => rfl))

private theorem cut_cubeLocal (arg : Term rank Γ d A) (body : Term rank (A :: Γ) d B)
    (argLocal : CubeLocalAt arg) (bodyLocal : CubeLocalAt body) : CubeLocalAt (.cut arg body) := by
  intro left right one two
  cases one with
  | principal _ _ =>
    cases two with
    | principal _ _ => exact CubeJoin.refl _
    | cutArg _ moved => exact (principal_argument_peak body moved).cubeJoin
    | cutBody _ moved => exact (principal_body_peak arg moved).cubeJoin
  | cutArg _ change =>
    cases two with
    | principal _ _ => exact (Joinable.cubeJoin (principal_argument_peak body change)).symm
    | cutArg _ other =>
      exact (argLocal change other).under (fun operand => .cut operand body)
        (Step.cutArg body) (fun same => .cut same (SameCube.refl body))
    | cutBody _ moved => exact (independent_cut change moved).cubeJoin
  | cutBody _ change =>
    cases two with
    | principal _ _ => exact (Joinable.cubeJoin (principal_body_peak arg change)).symm
    | cutArg _ moved => exact (Joinable.cubeJoin (independent_cut moved change)).symm
    | cutBody _ other =>
      exact (bodyLocal change other).under (Term.cut arg)
        (Step.cutBody arg) (fun same => .cut (SameCube.refl arg) same)

mutual
def Term.checkChartCoherent : Term rank Γ d A → Bool
  | .var _ => true
  | .lam body => body.checkChartCoherent
  | .app fn arg => fn.checkChartCoherent && arg.checkChartCoherent
  | .cut arg body => arg.checkChartCoherent && body.checkChartCoherent
  | .pathLam body => body.checkChartCoherent
  | .pathApp path _ => path.checkChartCoherent
  | .box cap walls => cap.checkChartCoherent && (walls.checkChartCoherent && walls.checkEndpointCharts)

def Walls.checkChartCoherent : Walls rank Γ d → Bool
  | .nil => true
  | .cons _ side rest => side.checkChartCoherent && rest.checkChartCoherent
end

mutual
/-- Source certificates for competing endpoints give all local joins
modulo cubical equality. The ordinary mixed peaks retain their original
literal joins. -/
theorem Term.chartCoherent_local : (term : Term rank Γ d A) → term.checkChartCoherent = true → CubeLocalAt term
  | .var _, _, _, _, impossible, _ => by cases impossible
  | .lam body, coherent, _, _, first, next => by
    obtain ⟨_, rfl, l⟩ := lambda_step_inv first
    obtain ⟨_, rfl, r⟩ := lambda_step_inv next
    exact (body.chartCoherent_local coherent l r).under Term.lam Step.lam SameCube.lam
  | .app fn arg, coherent, _, _, first, next => by
    have done := (Bool.and_eq_true _ _).mp coherent
    exact app_cubeLocal fn arg (fn.chartCoherent_local done.1) (arg.chartCoherent_local done.2) first next
  | .cut arg body, coherent, _, _, first, next => by
    have done := (Bool.and_eq_true _ _).mp coherent
    exact cut_cubeLocal arg body (arg.chartCoherent_local done.1) (body.chartCoherent_local done.2) first next
  | .pathLam body, coherent, _, _, first, next => by
    obtain ⟨_, rfl, l⟩ := pathLam_step_inv first
    obtain ⟨_, rfl, r⟩ := pathLam_step_inv next
    exact (body.chartCoherent_local coherent l r).under Term.pathLam Step.pathLam SameCube.pathLam
  | .pathApp path position, coherent, _, _, first, next =>
    path_app_cubeLocal path position (path.chartCoherent_local coherent) first next
  | .box cap walls, coherent, _, _, first, next => by
    have done := (Bool.and_eq_true _ _).mp coherent
    have fields := (Bool.and_eq_true _ _).mp done.2
    exact box_cubeLocal cap walls fields.2 (cap.chartCoherent_local done.1) (walls.chartCoherent_local fields.1) first next

private theorem Walls.chartCoherent_local : (walls : Walls rank Γ d) → walls.checkChartCoherent = true →
    WallCubeLocalAt walls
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
          .cons rfl same (WallCube.refl rest)⟩
      | tail _ _ later =>
        exact ⟨_, _, .single (.tail guard _ later), .single (.head guard _ step), WallCube.refl _⟩
    | tail _ _ step =>
      cases next with
      | head _ _ other =>
        exact ⟨_, _, .single (.head guard _ other), .single (.tail guard _ step), WallCube.refl _⟩
      | tail _ _ other =>
        obtain ⟨left, right, a, b, same⟩ := rest.chartCoherent_local done.2 step other
        exact ⟨.cons guard side left, .cons guard side right,
          WallSteps.cons guard (.refl _) a, WallSteps.cons guard (.refl _) b,
          .cons rfl (SameCube.refl side) same⟩
end

def ChartCoherentFrom (term : Term rank Γ d A) : Prop :=
  ∀ reached, Steps term reached → reached.checkChartCoherent = true

def CubeConfluentFrom (term : Term rank Γ d A) : Prop :=
  ∀ {left right}, Steps term left → Steps term right → CubeJoin left right

/-- Local joins combine by replaying out of related geometry, so the
Newman argument needs only coherence of the actually reachable terms. -/
theorem ChartCoherentFrom.confluent {term : Term rank Γ d A} (stable : ChartCoherentFrom term) :
    CubeConfluentFrom term := by
  induction term using (stronglyNormalizing rank Γ d A).induction with
  | h term earlier =>
    intro left right leftPath rightPath
    cases leftPath with
    | refl => exact (show Joinable term right from ⟨right, rightPath, .refl _⟩).cubeJoin
    | more leftStep tailLeft =>
      cases rightPath with
      | refl => exact (show Joinable left term from ⟨left, .refl _, .more leftStep tailLeft⟩).cubeJoin
      | more rightStep tailRight =>
        obtain ⟨_, _, fromFirst, fromSecond, meet⟩ :=
          term.chartCoherent_local (stable term (.refl _)) leftStep rightStep
        obtain ⟨_, _, fromLeft, fromCross, sameFirst⟩ :=
          earlier _ leftStep (fun _ path => stable _ (.more leftStep path)) tailLeft fromFirst
        obtain ⟨_, replayedCross, crosses⟩ := fromCross.cube_transport meet
        obtain ⟨_, _, moreCross, fromRight, sameSecond⟩ :=
          earlier _ rightStep (fun _ path => stable _ (.more rightStep path))
            (fromSecond.trans replayedCross) tailRight
        obtain ⟨_, replayedLeft, finish⟩ := moreCross.cube_transport (crosses.symm.trans sameFirst.symm)
        exact ⟨_, _, fromLeft.trans replayedLeft, fromRight, finish.symm.trans sameSecond⟩

def Term.checkChartCoherentFrom (term : Term rank Γ d A) : Bool :=
  term.checkReachable Term.checkChartCoherent

theorem Term.checkChartCoherentFrom_iff (term : Term rank Γ d A) :
    term.checkChartCoherentFrom = true ↔ ChartCoherentFrom term :=
  term.checkReachable_iff Term.checkChartCoherent

theorem Term.checked_cube_confluent (term : Term rank Γ d A) (accepted : term.checkChartCoherentFrom = true) :
    CubeConfluentFrom term :=
  (term.checkChartCoherentFrom_iff.mp accepted).confluent

/-- Test every terminal result at the current cube against the
chosen result, comparing canonical guard and position labels exactly. -/
def Term.checkCubeConfluence (term : Term rank Γ d A) : Bool :=
  (term.findFinish (fun result => !result.canonicalCube.literalEqual
    term.normalize.normal.canonicalCube)).isNone

theorem Term.checkCubeConfluence_iff (term : Term rank Γ d A) :
    term.checkCubeConfluence = true ↔ CubeConfluentFrom term := by
  let reference := term.normalize
  let rejects := fun result : Term rank Γ d A => !result.canonicalCube.literalEqual reference.normal.canonicalCube
  constructor
  · intro passed left right fromLeft fromRight
    have inspect {final : Term rank Γ d A} (path : Steps term final) (done : Terminal final) :
        SameCube rank final reference.normal := by
      by_cases same : final.canonicalCube = reference.normal.canonicalCube
      · exact (final.canonicalCube_eq_iff _).mp same
      · have miss : rejects final = true := by
          change (!final.canonicalCube.literalEqual reference.normal.canonicalCube) = true
          cases compared : final.canonicalCube.literalEqual reference.normal.canonicalCube with
          | false => rfl
          | true => exact (same ((final.canonicalCube.literalEqual_iff _).mp compared)).elim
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
      have matched : SameCube rank other.result reference.normal := new.symm ▸ old.symm ▸ faces
      have accepts := (other.result.canonicalCube.literalEqual_iff _).mpr matched.canonical_eq
      have contradictory := other.accepted
      change (!other.result.canonicalCube.literalEqual reference.normal.canonicalCube) = true at contradictory
      rw [accepts] at contradictory
      contradiction

theorem Term.checked_cube_resume (term : Term rank Γ d A) (sub : CubeSub d e)
    (accepted : (term.reindex sub).checkCubeConfluence = true) :
    SameCube rank (term.normalize.normal.reindex sub).normalize.normal (term.reindex sub).normalize.normal := by
  let resumed := (term.normalize.normal.reindex sub).normalize
  let direct := (term.reindex sub).normalize
  have confluent : CubeConfluentFrom (term.reindex sub) :=
    (term.reindex sub).checkCubeConfluence_iff.mp accepted
  obtain ⟨_, _, fromResume, fromDirect, matched⟩ :=
    confluent ((term.normalize.path.reindex sub).trans resumed.path) direct.path
  have old := Terminal.eq_of_steps resumed.terminal fromResume
  have new := Terminal.eq_of_steps direct.terminal fromDirect
  exact new.symm ▸ old.symm ▸ matched

def cubeSetoid (rank : Shape) (Γ : List Shape) (d : Nat) (A : Shape) : Setoid (Term rank Γ d A) where
  r := SameCube rank
  iseqv := ⟨SameCube.refl, SameCube.symm, SameCube.trans⟩

abbrev CubeQuotient (rank : Shape) (Γ : List Shape) (d : Nat) (A : Shape) :=
  Quotient (cubeSetoid rank Γ d A)

namespace CubeQuotient

def quote (term : Term rank Γ d A) : CubeQuotient rank Γ d A :=
  Quotient.mk _ term

theorem quote_eq_iff (left right : Term rank Γ d A) : quote left = quote right ↔ SameCube rank left right :=
  ⟨Quotient.exact, fun same => @Quotient.sound _ (cubeSetoid rank Γ d A) left right same⟩

def Step (left right : CubeQuotient rank Γ d A) : Prop :=
  ∃ first next : Term rank Γ d A, quote first = left ∧ quote next = right ∧ RankedPathWalls.Step rank first next

abbrev Steps : CubeQuotient rank Γ d A → CubeQuotient rank Γ d A → Prop :=
  ReductionPath Step

theorem Step.replay {term : Term rank Γ d A} {next : CubeQuotient rank Γ d A}
    (move : Step (quote term) next) :
    ∃ written, RankedPathWalls.Step rank term written ∧ quote written = next := by
  obtain ⟨first, after, start, finish, step⟩ := move
  obtain ⟨written, replayed, same⟩ := step.cube_transport ((quote_eq_iff _ _).mp start)
  exact ⟨written, replayed, ((quote_eq_iff _ _).mpr same).symm.trans finish⟩

theorem Steps.replay {first final : CubeQuotient rank Γ d A} (path : Steps first final)
    (term : Term rank Γ d A) (start : quote term = first) :
    ∃ written, RankedPathWalls.Steps term written ∧ quote written = final := by
  induction path generalizing term with
  | refl => exact ⟨term, .refl _, start⟩
  | more move _ later =>
    have localMove : Step (quote term) _ := start.symm ▸ move
    obtain ⟨middle, represented, now⟩ := localMove.replay
    obtain ⟨written, tail, finish⟩ := later middle now
    exact ⟨written, .more represented tail, finish⟩

theorem quote_steps {left right : Term rank Γ d A} (path : RankedPathWalls.Steps left right) :
    Steps (quote left) (quote right) :=
  path.lift quote (fun move => .single ⟨_, _, rfl, rfl, move⟩)

/-- Equivalent coordinate data can be changed between any two steps without
losing a strictly terminating progression of actual representatives. -/
theorem stronglyNormalizing (rank : Shape) (Γ : List Shape) (d : Nat) (A : Shape) :
    WellFounded (fun next first : CubeQuotient rank Γ d A => Step first next) := by
  have every (term : Term rank Γ d A) :
      Acc (fun next first : CubeQuotient rank Γ d A => Step first next) (quote term) := by
    induction term using (RankedPathWalls.stronglyNormalizing rank Γ d A).induction with
    | h term earlier =>
      apply Acc.intro
      intro target move
      obtain ⟨written, progressed, equal⟩ := Step.replay move
      exact equal ▸ earlier written progressed
  exact ⟨fun q => Quotient.inductionOn q every⟩

def ConfluentFrom (q : CubeQuotient rank Γ d A) : Prop :=
  ∀ {left right}, Steps q left → Steps q right →
    ∃ common, Steps left common ∧ Steps right common

theorem confluent_iff (term : Term rank Γ d A) :
    ConfluentFrom (quote term) ↔ CubeConfluentFrom term := by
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
    term.checkCubeConfluence = true ↔ ConfluentFrom (quote term) :=
  term.checkCubeConfluence_iff.trans (confluent_iff term).symm

def reindex (input : CubeQuotient rank Γ d A) (sub : CubeSub d e) : CubeQuotient rank Γ e A :=
  Quotient.lift (fun term => quote (term.reindex sub))
    (fun _ _ same => (quote_eq_iff _ _).mpr (SameCube.reindex (fun _ _ => rfl) same)) input

theorem reindex_identity (input : CubeQuotient rank Γ d A) : reindex input CubeSub.identity = input := by
  refine Quotient.inductionOn input ?_
  intro written
  exact congrArg quote written.reindex_identity

theorem reindex_comp (input : CubeQuotient rank Γ d A) (first : CubeSub d e) (next : CubeSub e f) :
    reindex (reindex input first) next = reindex input (first.thenDo next) := by
  refine Quotient.inductionOn input ?_
  intro written
  exact congrArg quote (Term.reindex_comp first next written)

theorem reindex_equivalent (input : CubeQuotient rank Γ d A) {first next : CubeSub d e}
    (same : CubeEquivalent first next) : reindex input first = reindex input next := by
  refine Quotient.inductionOn input ?_
  intro written
  exact (quote_eq_iff _ _).mpr ((SameCube.refl written).reindex same)

theorem Step.reindex (sub : CubeSub d e) {left right : CubeQuotient rank Γ d A}
    (step : Step left right) : Step (reindex left sub) (reindex right sub) := by
  obtain ⟨first, next, rfl, rfl, moved⟩ := step
  exact ⟨first.reindex sub, next.reindex sub, rfl, rfl, RankedPathWalls.Step.reindex sub moved⟩

mutual
def CutFree : Term rank Γ d A → Prop
  | .var _ => True
  | .lam body => CutFree body
  | .app fn arg => CutFree fn ∧ CutFree arg
  | .cut _ _ => False
  | .pathLam body => CutFree body
  | .pathApp path _ => CutFree path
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
  | .pathLam body, done => cutFree_of_terminal body (fun _ move => done _ (.pathLam move))
  | .pathApp path position, done =>
    cutFree_of_terminal path (fun _ move => done _ (.pathApp position move))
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

/-- Choose a representative with canonical cubical data before running the raw
normalizer, so the executable result is well defined on the quotient. -/
def normalize (input : CubeQuotient rank Γ d A) : CubeQuotient rank Γ d A :=
  Quotient.lift (fun written : Term rank Γ d A => quote written.canonicalCube.normalize.normal)
    (fun _ _ same => congrArg (fun canonical => quote canonical.normalize.normal) (SameCube.canonical_eq same)) input

theorem normalize_path (input : CubeQuotient rank Γ d A) : Steps input (normalize input) := by
  refine Quotient.inductionOn input ?_
  intro written
  change Steps (quote written) (quote written.canonicalCube.normalize.normal)
  have start := (quote_eq_iff _ _).mpr written.same_canonicalCube
  exact start.symm ▸ quote_steps written.canonicalCube.normalize.path

theorem normalize_terminal (input : CubeQuotient rank Γ d A) :
    ∀ next, ¬ Step (normalize input) next := by
  refine Quotient.inductionOn input ?_
  intro written next moved
  obtain ⟨after, progressed, _⟩ := moved.replay
  exact written.canonicalCube.normalize.terminal after progressed

theorem normalize_cutFree (input : CubeQuotient rank Γ d A) :
    ∃ representative : Term rank Γ d A, quote representative = normalize input ∧ CutFree representative := by
  refine Quotient.inductionOn input ?_
  intro written
  exact ⟨written.canonicalCube.normalize.normal, rfl,
    cutFree_of_terminal _ written.canonicalCube.normalize.terminal⟩

end CubeQuotient

end NatCubical.RankedPathWalls
