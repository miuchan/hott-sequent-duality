import CubicalRecursiveCircleContextReduction

namespace NatCubical.DependentVectors.RecursiveCircle

open BoundSides (Covers CubeSub Profile liftProfile pullCube)
open SimpleFunctions (ChartImage ReductionPath)

mutual
  /-- Simultaneous edits are assembled from disjoint contractions.
      Each field may be kept, contracted, or edited recursively. -/
  inductive RawSync : {d : Nat} → Profile d → Expr d → Expr d → Prop
    | keep {chart : Profile d} (term : Expr d) : RawSync chart term term
    | contract {chart : Profile d} : RawContextStep chart left right → RawSync chart left right
    | hcomp {chart : Profile d} :
        RawSync chart firstCap nextCap → RawRowsSync chart firstRows nextRows →
          RawSync chart (.hcomp firstCap firstRows) (.hcomp nextCap nextRows)
  inductive RawRowsSync : {d : Nat} → Profile d → Rows d → Rows d → Prop
    | empty {chart : Profile d} : RawRowsSync chart .empty .empty
    | cons {chart : Profile d} (face : Profile d) :
        RawSync (liftProfile (chart ++ face)) firstLine nextLine →
          RawRowsSync chart firstTail nextTail →
          RawRowsSync chart (.cons face firstLine firstTail) (.cons face nextLine nextTail)
end

mutual
  theorem RawSync.unchanged_or_decreases {chart : Profile d} {left right : Expr d}
      (move : RawSync chart left right) : left = right ∨ right.contextWeight < left.contextWeight :=
    match move with
    | .keep _ => .inl rfl
    | .contract step => .inr step.decreases
    | .hcomp cap rows => by
      rcases cap.unchanged_or_decreases with rfl | capDecrease
      · rcases rows.unchanged_or_decreases with rfl | rowDecrease
        · exact .inl rfl
        · exact .inr (Nat.add_lt_add_right (Nat.add_lt_add_left rowDecrease _) 1)
      · rcases rows.unchanged_or_decreases with rfl | rowDecrease
        · exact .inr (Nat.add_lt_add_right (Nat.add_lt_add_right capDecrease _) 1)
        · exact .inr (Nat.add_lt_add_right (Nat.add_lt_add_of_lt_of_le capDecrease (Nat.le_of_lt rowDecrease)) 1)
  termination_by structural move

  theorem RawRowsSync.unchanged_or_decreases {chart : Profile d} {left right : Rows d}
      (move : RawRowsSync chart left right) : left = right ∨ right.contextWeight < left.contextWeight :=
    match move with
    | .empty => .inl rfl
    | .cons _ line tail => by
      rcases line.unchanged_or_decreases with rfl | lineDecrease
      · rcases tail.unchanged_or_decreases with rfl | tailDecrease
        · exact .inl rfl
        · exact .inr (Nat.add_lt_add_left tailDecrease _)
      · rcases tail.unchanged_or_decreases with rfl | tailDecrease
        · exact .inr (Nat.add_lt_add_right lineDecrease _)
        · exact .inr (Nat.add_lt_add_of_lt_of_le lineDecrease (Nat.le_of_lt tailDecrease))
  termination_by structural move
end

/-- Certify the changed source and target together, without demanding
    that any intermediate one-field edit be well typed. -/
def SynchronousStep (chart : Profile d) (left right : Expr d) : Prop :=
  RawSync chart left right ∧ left ≠ right ∧ SystemEquation chart left right

theorem SynchronousStep.decreases {chart : Profile d} {left right : Expr d}
    (move : SynchronousStep chart left right) : right.contextWeight < left.contextWeight :=
  move.1.unchanged_or_decreases.resolve_left move.2.1

theorem synchronousStep_wellFounded (chart : Profile d) :
    WellFounded (fun next current : Expr d => SynchronousStep chart current next) :=
  Subrelation.wf (fun move => move.decreases) (measure Expr.contextWeight).wf

theorem ContextStep.toSynchronous {chart : Profile d} {left right : Expr d}
    (move : ContextStep chart left right) : SynchronousStep chart left right := by
  have decreases := move.1.decreases
  exact ⟨.contract move.1, fun equal => by cases equal; exact (Nat.lt_irrefl _ decreases).elim, move.2⟩

mutual
  def rawSynchronousCandidates (chart : Profile d) (term : Expr d) : List (Expr d) :=
    match term with
    | .atom _ => term :: rawContextCandidates chart term
    | .hcomp cap rows =>
      term :: ((rawSynchronousCandidates chart cap).flatMap (fun nextCap =>
        (rawSynchronousRows chart rows).map (Expr.hcomp nextCap)) ++ rawContextCandidates chart term)

  def rawSynchronousRows (chart : Profile d) (rows : Rows d) : List (Rows d) :=
    match rows with
    | .empty => [.empty]
    | .cons face line tail =>
      (rawSynchronousCandidates (liftProfile (chart ++ face)) line).flatMap (fun nextLine =>
        (rawSynchronousRows chart tail).map (Rows.cons face nextLine))
end

mutual
  theorem mem_rawSynchronousCandidates_iff (chart : Profile d) (source target : Expr d) :
      target ∈ rawSynchronousCandidates chart source ↔ RawSync chart source target :=
    match source with
    | .atom value => by
      simp only [rawSynchronousCandidates, List.mem_cons, mem_rawContextCandidates_iff]
      constructor
      · rintro (rfl | move)
        · exact .keep _
        · exact .contract move
      · intro move
        cases move with
        | keep => exact .inl rfl
        | contract move => exact .inr move
    | .hcomp cap rows => by
      simp only [rawSynchronousCandidates, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map,
        mem_rawContextCandidates_iff]
      constructor
      · rintro (rfl | ⟨nextCap, capMember, nextRows, rowsMember, rfl⟩ | move)
        · exact .keep _
        · exact .hcomp ((mem_rawSynchronousCandidates_iff chart cap nextCap).mp capMember)
            ((mem_rawSynchronousRows_iff chart rows nextRows).mp rowsMember)
        · exact .contract move
      · intro move
        cases move with
        | keep => exact .inl rfl
        | contract move => exact .inr (.inr move)
        | hcomp capMove rowMove =>
          exact .inr (.inl ⟨_, (mem_rawSynchronousCandidates_iff chart _ _).mpr capMove,
            _, (mem_rawSynchronousRows_iff chart _ _).mpr rowMove, rfl⟩)
  termination_by structural source

  theorem mem_rawSynchronousRows_iff (chart : Profile d) (source target : Rows d) :
      target ∈ rawSynchronousRows chart source ↔ RawRowsSync chart source target :=
    match source with
    | .empty => by
      simp only [rawSynchronousRows, List.mem_singleton]
      constructor
      · rintro rfl
        exact .empty
      · intro move
        cases move
        rfl
    | .cons face line tail => by
      simp only [rawSynchronousRows, List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨nextLine, lineMember, nextTail, tailMember, rfl⟩
        exact .cons face ((mem_rawSynchronousCandidates_iff (liftProfile (chart ++ face)) line nextLine).mp lineMember)
          ((mem_rawSynchronousRows_iff chart tail nextTail).mp tailMember)
      · intro move
        cases move with
        | cons _ lineMove tailMove =>
          exact ⟨_, (mem_rawSynchronousCandidates_iff (liftProfile (chart ++ face)) _ _).mpr lineMove,
            _, (mem_rawSynchronousRows_iff chart _ _).mpr tailMove, rfl⟩
  termination_by structural source
end

def synchronousCandidates (chart : Profile d) (term : Expr d) : List (Expr d) :=
  (rawSynchronousCandidates chart term).filter (fun next =>
    decide (term ≠ next) && checkHeadConversionRaw chart term next)

theorem mem_synchronousCandidates_iff (chart : Profile d) (source target : Expr d) :
    target ∈ synchronousCandidates chart source ↔ SynchronousStep chart source target := by
  simp only [synchronousCandidates, List.mem_filter, mem_rawSynchronousCandidates_iff, Bool.and_eq_true,
    decide_eq_true_eq, checkHeadConversionRaw_iff, SynchronousStep]

abbrev SynchronousPath (chart : Profile d) := ReductionPath (SynchronousStep chart)

def SynchronousNormal (chart : Profile d) (term : Expr d) : Prop :=
  ∀ next, ¬ SynchronousStep chart term next

theorem SynchronousNormal.contextNormal {chart : Profile d} {term : Expr d} (normal : SynchronousNormal chart term) :
    ContextNormal chart term :=
  fun next move => normal next move.toSynchronous

theorem contextPath_synchronous {chart : Profile d} {left right : Expr d} (path : ContextPath chart left right) :
    SynchronousPath chart left right :=
  path.lift id (fun move => .single move.toSynchronous)

def nextSynchronousStep (chart : Profile d) (term : Expr d) :
    Option { next : Expr d // SynchronousStep chart term next } :=
  match found : synchronousCandidates chart term with
  | [] => none
  | next :: _ =>
    some ⟨next, (mem_synchronousCandidates_iff chart term next).mp (found.symm ▸ List.mem_cons_self)⟩

theorem nextSynchronousStep_none_iff (chart : Profile d) (term : Expr d) :
    nextSynchronousStep chart term = none ↔ SynchronousNormal chart term := by
  unfold nextSynchronousStep
  split
  · rename_i noCandidates
    constructor
    · intro _ next move
      have found := (mem_synchronousCandidates_iff chart term next).mpr move
      rw [noCandidates] at found
      exact nomatch found
    · intro _
      rfl
  · rename_i next rest found
    constructor
    · intro impossible
      cases impossible
    · intro normal
      exact (normal next ((mem_synchronousCandidates_iff chart term next).mp
        (found.symm ▸ List.mem_cons_self))).elim

structure SynchronousNormalization (chart : Profile d) (term : Expr d) where
  result : Expr d
  reached : SynchronousPath chart term result
  typed : SystemTyped result
  normal : SynchronousNormal chart result

def normalizeSynchronous (chart : Profile d) (term : Expr d) (typed : SystemTyped term) :
    SynchronousNormalization chart term :=
  match selected : nextSynchronousStep chart term with
  | none => ⟨term, .refl term, typed, (nextSynchronousStep_none_iff chart term).mp selected⟩
  | some move =>
    let rest := normalizeSynchronous chart move.val move.property.2.2.typed.2
    ⟨rest.result, .more move.property rest.reached, rest.typed, rest.normal⟩
termination_by term.contextWeight
decreasing_by exact move.property.decreases

theorem synchronousPath_equation {chart : Profile d} {left right : Expr d} (path : SynchronousPath chart left right) :
    SystemTyped left → SystemEquation chart left right := by
  induction path with
  | refl term =>
    intro valid
    exact .extensional valid valid (systemEq_refl chart term valid)
  | more step _ ih =>
    intro _
    exact step.2.2.trans (ih step.2.2.typed.2)

theorem synchronousPaths_confluent_modulo {chart : Profile d} {source left right : Expr d}
    (typed : SystemTyped source) (first : SynchronousPath chart source left) (next : SynchronousPath chart source right) :
    ∃ leftResult rightResult, SynchronousPath chart left leftResult ∧ SynchronousPath chart right rightResult ∧
      SynchronousNormal chart leftResult ∧ SynchronousNormal chart rightResult ∧ SystemEq chart leftResult rightResult := by
  have firstEq := synchronousPath_equation first typed
  have nextEq := synchronousPath_equation next typed
  let leftNormal := normalizeSynchronous chart left firstEq.typed.2
  let rightNormal := normalizeSynchronous chart right nextEq.typed.2
  have final := (synchronousPath_equation leftNormal.reached firstEq.typed.2).symm.trans
    (firstEq.symm.trans (nextEq.trans (synchronousPath_equation rightNormal.reached nextEq.typed.2)))
  exact ⟨_, _, leftNormal.reached, rightNormal.reached, leftNormal.normal, rightNormal.normal,
    contextNormal_equivalent final leftNormal.normal.contextNormal rightNormal.normal.contextNormal⟩

theorem checkSynchronousNormalForms_iff (chart : Profile d) (left right : Expr d)
    (leftTyped : SystemTyped left) (rightTyped : SystemTyped right) :
    checkSystemEq chart (normalizeSynchronous chart left leftTyped).result
      (normalizeSynchronous chart right rightTyped).result = true ↔ SystemEquation chart left right := by
  let first := normalizeSynchronous chart left leftTyped
  let next := normalizeSynchronous chart right rightTyped
  have before := synchronousPath_equation first.reached leftTyped
  have after := synchronousPath_equation next.reached rightTyped
  constructor
  · intro checked
    exact before.trans ((checkSystemEq_sound chart first.typed next.typed checked).trans after.symm)
  · intro same
    exact (checkSystemEq_iff _ _ _).mpr
      (contextNormal_equivalent (before.symm.trans (same.trans after)) first.normal.contextNormal next.normal.contextNormal)

private theorem RawRowsSync.keeping (chart : Profile d) (rows : Rows d) : RawRowsSync chart rows rows :=
  match rows with
  | .empty => .empty
  | .cons face line tail => .cons face (.keep line) (RawRowsSync.keeping chart tail)
termination_by structural rows

/-- Synchronize a cap contraction and a contraction of the first full
    line. Only the two whole boxes must be typed. The ambient equation
    follows by closing the changed full line at its actual upper end. -/
theorem synchronousCapLine_of_full {chart face : Profile d} {firstCap nextCap : Expr d}
    {firstLine nextLine : Expr (d+1)} {tail : Rows d}
    (cap : RawContextStep chart firstCap nextCap)
    (line : ContextStep (liftProfile (chart ++ face)) firstLine nextLine)
    (before : SystemTyped (.hcomp firstCap (.cons face firstLine tail)))
    (after : SystemTyped (.hcomp nextCap (.cons face nextLine tail))) (active : Covers chart face) :
    SynchronousStep chart (.hcomp firstCap (.cons face firstLine tail)) (.hcomp nextCap (.cons face nextLine tail)) := by
  have projected : ChartImage (CubeSub.close true) (liftProfile (chart ++ face)) chart := by
    change ∃ pulled ∈ BoundSides.pullCube (CubeSub.close true) (liftProfile (chart ++ face)), Covers chart pulled
    rw [← CubeSub.close_fromBasic, BoundSides.pullCube_basic, BoundSides.pull_close_liftProfile]
    refine ⟨chart ++ face, List.mem_cons_self, ?_⟩
    intro literal member
    rcases List.mem_append.mp member with inChart | inFace
    · exact inChart
    · exact active literal inFace
  have weight : (Expr.hcomp nextCap (.cons face nextLine tail)).contextWeight <
      (Expr.hcomp firstCap (.cons face firstLine tail)).contextWeight :=
    Nat.add_lt_add_right (Nat.add_lt_add_of_lt_of_le cap.decreases
      (Nat.le_of_lt (Nat.add_lt_add_right line.1.decreases tail.contextWeight))) 1
  refine ⟨.hcomp (.contract cap) (.cons face (.contract line.1) (RawRowsSync.keeping chart tail)), ?_, ?_⟩
  · intro equal
    rw [equal] at weight
    exact Nat.lt_irrefl _ weight
  · exact (SystemEquation.full before (wall := (face, firstLine)) List.mem_cons_self active).trans
      ((line.2.reindex (CubeSub.close true) projected).trans
        (SystemEquation.full after (wall := (face, nextLine)) List.mem_cons_self active).symm)

private theorem RawRowsSync.withFaces {chart : Profile d} {left right : Expr (d+1)} {firstTail nextTail : Rows d}
    (faces : List (Profile d)) (move : ∀ face ∈ faces, RawSync (liftProfile (chart ++ face)) left right)
    (tail : RawRowsSync chart firstTail nextTail) :
    RawRowsSync chart (Rows.withFaces left firstTail faces) (Rows.withFaces right nextTail faces) := by
  induction faces with
  | nil => exact tail
  | cons face rest ih =>
    exact .cons face (move face List.mem_cons_self)
      (ih (fun other member => move other (List.mem_cons_of_mem _ member)))

private theorem atomic_reindex {source : Profile d} {value : CircleAtom d}
    (different : value.observe source ≠ value) (sub : CubeSub d e) {target : Profile e}
    (forced : ChartImage sub source target) :
    RawContextStep target (Expr.atom (value.reindex sub)) (.atom ((value.observe source).reindex sub)) := by
  cases value with
  | base => exact (different (by simp [CircleAtom.observe])).elim
  | loop dimension =>
    have before : (CircleAtom.loop dimension).observe source = .base := by
      cases valid : CCHMGeometry.consistentB (BoundSides.signed source) with
      | false => simp [CircleAtom.observe, valid]
      | true =>
        cases endpoint : (forcesCircleEndpointB source dimension false || forcesCircleEndpointB source dimension true) with
        | false => exact (different (by simp [CircleAtom.observe, valid, endpoint])).elim
        | true => simp [CircleAtom.observe, valid, endpoint]
    have eq := ((CircleAtom.loop dimension).observe_sound source).reindex sub forced
    rw [before] at eq
    have after : (CircleAtom.loop (dimension.subst sub)).observe target = .base :=
      eq.observe_eq.trans (by simp [CircleAtom.reindex, CircleAtom.observe])
    have step := RawContextStep.atomic (chart := target) (value := .loop (dimension.subst sub)) (by
      intro equal
      rw [after] at equal
      cases equal)
    rw [after] at step
    rw [before]
    exact step

private theorem imageWall {rows : Rows d} {wall : Profile d × Expr (d+1)} (member : wall ∈ rows.entries)
    (sub : CubeSub d e) {face : Profile e} (pulled : face ∈ pullCube sub wall.1) :
    (face, wall.2.reindex sub.lift) ∈ (rows.reindex sub).entries := by
  rw [Rows.reindexed_entries]
  exact List.mem_flatMap.mpr ⟨wall, member, List.mem_map.mpr ⟨face, pulled, rfl⟩⟩

mutual
  /-- A single contextual edit can become several simultaneous edits
      when a source guard splits under De Morgan substitution. -/
  theorem RawContextStep.reindex_sync {source : Profile d} {left right : Expr d}
      (move : RawContextStep source left right) (sub : CubeSub d e) {target : Profile e}
      (forced : ChartImage sub source target) : RawSync target (left.reindex sub) (right.reindex sub) :=
    match move with
    | .atomic different => .contract (atomic_reindex different sub forced)
    | @RawContextStep.full _ _ cap rows wall member active => by
      obtain ⟨face, hit, visible⟩ := BoundSides.pullCube_restrict sub active forced
      change RawSync target (.hcomp (cap.reindex sub) (rows.reindex sub)) ((wall.2.endpoint true).reindex sub)
      rw [← Expr.endpoint_reindex]
      exact .contract (.full (imageWall member sub hit) visible)
    | .cap move => .hcomp (move.reindex_sync sub forced) (RawRowsSync.keeping target _)
    | .rows move => .hcomp (.keep _) (move.reindex_sync sub forced)
  termination_by structural move

  theorem RawRowStep.reindex_sync {source : Profile d} {left right : Rows d}
      (move : RawRowStep source left right) (sub : CubeSub d e) {target : Profile e}
      (forced : ChartImage sub source target) : RawRowsSync target (left.reindex sub) (right.reindex sub) :=
    match move with
    | .line face move =>
      RawRowsSync.withFaces (pullCube sub face)
        (fun _face hit => move.reindex_sync sub.lift (BoundSides.pullCube_lift_coverage sub
          (BoundSides.pullCube_append_coverage sub forced hit))) (RawRowsSync.keeping target _)
    | .tail face move =>
      RawRowsSync.withFaces (pullCube sub face) (fun _ _ => .keep _) (move.reindex_sync sub forced)
  termination_by structural move
end

mutual
  theorem RawSync.reindex {source : Profile d} {left right : Expr d} (move : RawSync source left right)
      (sub : CubeSub d e) {target : Profile e} (forced : ChartImage sub source target) :
      RawSync target (left.reindex sub) (right.reindex sub) :=
    match move with
    | .keep _ => .keep _
    | .contract move => move.reindex_sync sub forced
    | .hcomp cap rows => .hcomp (cap.reindex sub forced) (rows.reindex sub forced)
  termination_by structural move

  theorem RawRowsSync.reindex {source : Profile d} {left right : Rows d} (move : RawRowsSync source left right)
      (sub : CubeSub d e) {target : Profile e} (forced : ChartImage sub source target) :
      RawRowsSync target (left.reindex sub) (right.reindex sub) :=
    match move with
    | .empty => .empty
    | .cons face move rest =>
      RawRowsSync.withFaces (pullCube sub face)
        (fun _face hit => move.reindex sub.lift (BoundSides.pullCube_lift_coverage sub
          (BoundSides.pullCube_append_coverage sub forced hit))) (rest.reindex sub forced)
  termination_by structural move
end

/-- Reindex checked parallel edits. Stuttering is possible when all
    edited fields disappear under pulled guards. -/
theorem SynchronousStep.reindex {source : Profile d} {left right : Expr d}
    (move : SynchronousStep source left right) (sub : CubeSub d e) {target : Profile e}
    (forced : ChartImage sub source target) :
    left.reindex sub = right.reindex sub ∨ SynchronousStep target (left.reindex sub) (right.reindex sub) := by
  by_cases equal : left.reindex sub = right.reindex sub
  · exact .inl equal
  · exact .inr ⟨move.1.reindex sub forced, equal, move.2.2.reindex sub forced⟩

theorem synchronousPath_reindex {source : Profile d} {left right : Expr d}
    (path : SynchronousPath source left right) (sub : CubeSub d e) {target : Profile e}
    (forced : ChartImage sub source target) : SynchronousPath target (left.reindex sub) (right.reindex sub) :=
  path.lift (Expr.reindex sub) (fun move => by
    rcases move.reindex sub forced with equal | carried
    · rw [equal]
      exact .refl _
    · exact .single carried)

theorem normalizeSynchronous_reindex {source : Profile d} (term : Expr d) (typed : SystemTyped term)
    (sub : CubeSub d e) {target : Profile e} (forced : ChartImage sub source target) :
    SystemEq target
      (normalizeSynchronous target (term.reindex sub) (systemTyped_reindex term typed sub)).result
      (normalizeSynchronous target ((normalizeSynchronous source term typed).result.reindex sub)
        (systemTyped_reindex _ (normalizeSynchronous source term typed).typed sub)).result := by
  let old := normalizeSynchronous source term typed
  let direct := normalizeSynchronous target (term.reindex sub) (systemTyped_reindex term typed sub)
  let after := normalizeSynchronous target (old.result.reindex sub) (systemTyped_reindex _ old.typed sub)
  have transported := (synchronousPath_equation old.reached typed).reindex sub forced
  have first := synchronousPath_equation direct.reached (systemTyped_reindex term typed sub)
  have next := synchronousPath_equation after.reached (systemTyped_reindex _ old.typed sub)
  exact contextNormal_equivalent (first.symm.trans (transported.trans next))
    direct.normal.contextNormal after.normal.contextNormal

namespace Examples

private theorem singletonTyped (face : Profile d) {cap : Expr d} {line : Expr (d+1)}
    (capTyped : SystemTyped cap) (lineTyped : SystemTyped line)
    (lowerTyped : SystemTyped (line.endpoint false)) (upperTyped : SystemTyped (line.endpoint true))
    (lower : SystemEq face cap (line.endpoint false)) :
    SystemTyped (.hcomp cap (.cons face line .empty)) := by
  apply (systemTyped_hcomp_iff _ _).mpr
  refine ⟨⟨capTyped, ?_⟩, ?_⟩
  · intro row member
    simp only [Rows.entries, List.mem_singleton] at member
    subst row
    exact ⟨⟨lineTyped, lowerTyped, upperTyped⟩, lower⟩
  · intro left inLeft right inRight
    simp only [Rows.entries, List.mem_singleton] at inLeft inRight
    subst left
    subst right
    exact systemEq_refl _ _ lineTyped

private def face : Profile 1 := [(0, true)]
private def inner : Expr 2 := .hcomp (.atom .base) (.cons [] (.atom .base) .empty)
private def original : Expr 1 := .hcomp (inner.endpoint false) (.cons face inner .empty)
private def capOnly : Expr 1 := .hcomp (.atom .base) (.cons face inner .empty)
private def lineOnly : Expr 1 := .hcomp (inner.endpoint false) (.cons face (.atom .base) .empty)
private def joint : Expr 1 := .hcomp (.atom .base) (.cons face (.atom .base) .empty)

private theorem innerTyped : SystemTyped inner :=
  singletonTyped [] (systemTyped_atom _) (systemTyped_atom _) (systemTyped_atom _) (systemTyped_atom _) (.atom (.refl _))

private theorem originalTyped : SystemTyped original :=
  singletonTyped face (systemTyped_reindex inner innerTyped (CubeSub.close false)) innerTyped
    (systemTyped_reindex inner innerTyped (CubeSub.close false))
    (systemTyped_reindex inner innerTyped (CubeSub.close true))
    (systemEq_refl _ _ (systemTyped_reindex inner innerTyped (CubeSub.close false)))

private theorem jointTyped : SystemTyped joint :=
  singletonTyped face (systemTyped_atom _) (systemTyped_atom _) (systemTyped_atom _) (systemTyped_atom _) (.atom (.refl _))

private theorem faceConsistent : CCHMGeometry.Consistent (BoundSides.signed face) :=
  (CCHMGeometry.consistentB_iff _).mp rfl

private theorem capOnly_untyped : ¬ SystemTyped capOnly := by
  intro typed
  have wrong := ((systemTyped_hcomp_iff _ _).mp typed).1.2 (face, inner) List.mem_cons_self |>.2
  change SystemEq face (.atom .base)
    (.hcomp (.atom .base) ((Rows.cons [] (.atom .base) .empty).reindex (CubeSub.close false))) at wrong
  cases wrong with
  | empty impossible => exact impossible faceConsistent

private theorem lineOnly_untyped : ¬ SystemTyped lineOnly := by
  intro typed
  have wrong := ((systemTyped_hcomp_iff _ _).mp typed).1.2 (face, .atom .base) List.mem_cons_self |>.2
  change SystemEq face
    (.hcomp (.atom .base) ((Rows.cons [] (.atom .base) .empty).reindex (CubeSub.close false))) (.atom .base) at wrong
  cases wrong with
  | empty impossible => exact impossible faceConsistent

private theorem bothMove : SynchronousStep face original joint :=
  synchronousCapLine_of_full
    (.full (wall := ([], .atom .base)) List.mem_cons_self (BoundSides.covers_empty _))
    (HeadStep.toContext (.full innerTyped (wall := ([], .atom .base)) List.mem_cons_self (BoundSides.covers_empty _)))
    originalTyped jointTyped (fun _ present => present)

example : ¬ ContextStep face original capOnly := fun move => capOnly_untyped move.2.typed.2
example : ¬ ContextStep face original lineOnly := fun move => lineOnly_untyped move.2.typed.2
example : SynchronousStep face original joint := bothMove

private theorem rawBoxStep_cases {chart : Profile d} {cap : Expr d} {rows : Rows d} {target : Expr d}
    (move : RawContextStep chart (.hcomp cap rows) target) :
    (∃ line ∈ rows.entries, Covers chart line.1 ∧ line.2.endpoint true = target) ∨
      (∃ nextCap, Expr.hcomp nextCap rows = target) ∨ (∃ nextRows, Expr.hcomp cap nextRows = target) := by
  cases move with
  | full member active => exact .inl ⟨_, member, active, rfl⟩
  | cap _ => exact .inr (.inl ⟨_, rfl⟩)
  | rows _ => exact .inr (.inr ⟨_, rfl⟩)

-- Choosing the original full side changes the guard to the inner full
-- guard []; the synchronized edit keeps the exterior guard [i=1].
example : ¬ RawContextStep face original joint := by
  intro move
  rcases rawBoxStep_cases move with ⟨wall, member, _, output⟩ | ⟨_, output⟩ | ⟨_, output⟩
  · simp only [Rows.entries, List.mem_singleton] at member
    subst wall
    change Expr.hcomp (.atom .base) (.cons [] (.atom .base) .empty) = joint at output
    have guards := (Rows.cons.inj (Expr.hcomp.inj output).2).1
    cases guards
  · have line := (Rows.cons.inj (Expr.hcomp.inj output).2).2.1
    cases line
  · have cap := (Expr.hcomp.inj output).1
    change Expr.hcomp _ _ = .atom .base at cap
    cases cap

#guard checkSystemTyped original && checkSystemTyped joint
#guard !(checkSystemTyped capOnly) && !(checkSystemTyped lineOnly)

private def selectsJointEdit : Bool :=
  match nextSynchronousStep face original with
  | none => false
  | some next => decide (next.val = joint)

#guard selectsJointEdit
#guard decide ((normalizeSynchronous face original originalTyped).result = .atom .base)

private def originalGuardedLine : Expr 2 := .atom (.loop (.join (.literal 0 true) (.literal 1 true)))
private def originalGuarded : Expr 1 := .hcomp (.atom .base) (.cons face originalGuardedLine .empty)
private def replacedGuarded : Expr 1 := .hcomp (.atom .base) (.cons face (.atom .base) .empty)
private def splittingGuard : CubeSub 1 2 := fun _ => .join (.literal 0 true) (.literal 1 true)

-- The pulled edit reaches both copies of the line under the two clauses.
#guard (synchronousCandidates [] (originalGuarded.reindex splittingGuard)).any
  (fun candidate => decide (candidate = replacedGuarded.reindex splittingGuard))

end Examples

end NatCubical.DependentVectors.RecursiveCircle
