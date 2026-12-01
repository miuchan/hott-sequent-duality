import CubicalRecursiveCircleSystemConversion

namespace NatCubical.DependentVectors.RecursiveCircle

open BoundSides (Covers CubeSub Profile coversB coversB_iff liftProfile pullCube signed)
open CCHMGeometry (Consistent consistentB)
open SimpleFunctions (ChartImage ReductionPath)

/-- Only the root is reduced. An atomic observation makes a genuine
    change, and every full side of a typed box is a possible step. -/
inductive HeadStep {d : Nat} (chart : Profile d) : Expr d → Expr d → Prop
  | atomic {value : CircleAtom d} (changes : value.observe chart ≠ value) :
      HeadStep chart (.atom value) (.atom (value.observe chart))
  | full (typed : SystemTyped (.hcomp cap rows)) {wall : Profile d × Expr (d+1)}
      (member : wall ∈ rows.entries) (active : Covers chart wall.1) :
      HeadStep chart (.hcomp cap rows) (wall.2.endpoint true)

abbrev HeadPath (chart : Profile d) := ReductionPath (HeadStep chart)

theorem HeadStep.typed {chart : Profile d} {left right : Expr d} (move : HeadStep chart left right) :
    SystemTyped left ∧ SystemTyped right := by
  cases move with
  | atomic _ => exact ⟨systemTyped_atom _, systemTyped_atom _⟩
  | @full cap rows valid wall member _ =>
    exact ⟨valid, ((systemTyped_hcomp_iff cap rows).mp valid).1.2 wall member |>.1.2.2⟩

private theorem base_observe (chart : Profile d) :
    (CircleAtom.base : CircleAtom d).observe chart = .base := by
  simp [CircleAtom.observe]

private theorem atom_observe_idempotent (chart : Profile d) (value : CircleAtom d) :
    (value.observe chart).observe chart = value.observe chart :=
  (value.observe_sound chart).observe_eq.symm

private theorem changed_atom_base (chart : Profile d) {value : CircleAtom d} (changes : value.observe chart ≠ value) :
    value.observe chart = .base := by
  cases value with
  | base => exact (changes (base_observe chart)).elim
  | loop dimension =>
    cases valid : consistentB (signed chart) with
    | false => simp [CircleAtom.observe, valid]
    | true =>
      cases endpoint : (forcesCircleEndpointB chart dimension false || forcesCircleEndpointB chart dimension true) with
      | false => exact (changes (by simp [CircleAtom.observe, valid, endpoint])).elim
      | true => simp [CircleAtom.observe, valid, endpoint]

private def loopPenalty : Expr d → Nat
  | .atom (.loop _) => 1
  | _ => 0

private theorem loopPenalty_le (term : Expr d) : loopPenalty term ≤ 1 := by
  cases term with
  | atom value => cases value <;> simp [loopPenalty]
  | hcomp cap rows => simp [loopPenalty]

def Expr.headMeasure (term : Expr d) : Nat := 2 * term.height + loopPenalty term

theorem HeadStep.decreases {chart : Profile d} {left right : Expr d} (move : HeadStep chart left right) :
    right.headMeasure < left.headMeasure := by
  cases move with
  | @atomic value changes =>
    rw [changed_atom_base chart changes]
    cases value with
    | base => exact (changes (base_observe chart)).elim
    | loop dimension => simp [Expr.headMeasure, Expr.height, loopPenalty]
  | @full cap rows _ wall member _ =>
    have height := endpoint_lt_box (cap := cap) member true
    have flag := loopPenalty_le (wall.2.endpoint true)
    change 2 * (wall.2.endpoint true).height + loopPenalty (wall.2.endpoint true) <
      2 * (Expr.hcomp cap rows).height + 0
    omega

theorem headStep_wellFounded (chart : Profile d) :
    WellFounded (fun next current : Expr d => HeadStep chart current next) :=
  Subrelation.wf (fun step => step.decreases) (measure Expr.headMeasure).wf

private def pick (chart : Profile d) (rows : Rows d) : Option (Profile d × Expr (d+1)) :=
  rows.entries.find? (fun wall => coversB chart wall.1)

private theorem pick_member {chart : Profile d} {rows : Rows d} {wall : Profile d × Expr (d+1)}
    (found : pick chart rows = some wall) : wall ∈ rows.entries :=
  List.mem_of_find?_eq_some found

private theorem pick_active {chart : Profile d} {rows : Rows d} {wall : Profile d × Expr (d+1)}
    (found : pick chart rows = some wall) : Covers chart wall.1 :=
  (coversB_iff _ _).mp (List.find?_some (p := fun row : Profile d × Expr (d+1) => coversB chart row.1) found)

private theorem pick_isSome_iff (chart : Profile d) (rows : Rows d) :
    (pick chart rows).isSome = true ↔ hasGuard rows chart := by
  simp only [pick, hasGuard, ← coversB_iff, ← List.find?_isSome]

private theorem upper_typed {cap : Expr d} {rows : Rows d} (valid : SystemTyped (.hcomp cap rows))
    {wall : Profile d × Expr (d+1)} (member : wall ∈ rows.entries) : SystemTyped (wall.2.endpoint true) :=
  ((systemTyped_hcomp_iff cap rows).mp valid).1.2 wall member |>.1.2.2

private theorem observe_atom (chart : Profile d) (value : CircleAtom d) (valid : SystemTyped (.atom value)) :
    (observeSystem chart (.atom value) valid).result = .atom (value.observe chart) := by
  rw [observeSystem.eq_def]

private theorem observe_dormant (chart : Profile d) {cap : Expr d} {rows : Rows d}
    (valid : SystemTyped (.hcomp cap rows)) (found : pick chart rows = none) :
    (observeSystem chart (.hcomp cap rows) valid).result = .hcomp cap rows := by
  simp only [pick] at found
  rw [observeSystem.eq_def]
  dsimp only
  split
  · rfl
  · rename_i _ picked
    rw [found] at picked
    cases picked

private theorem observe_active (chart : Profile d) {cap : Expr d} {rows : Rows d}
    (valid : SystemTyped (.hcomp cap rows)) {wall : Profile d × Expr (d+1)} (found : pick chart rows = some wall) :
    (observeSystem chart (.hcomp cap rows) valid).result =
      (observeSystem chart (wall.2.endpoint true) (upper_typed valid (pick_member found))).result := by
  have selected := found
  simp only [pick] at selected
  rw [observeSystem.eq_def]
  dsimp only
  split
  · rename_i missing
    rw [selected] at missing
    cases missing
  · rename_i other foundOther
    have same := Option.some.inj (foundOther.symm.trans selected)
    subst other
    rfl

private theorem unionCoverage {chart first next : Profile d} (left : Covers chart first) (right : Covers chart next) :
    Covers chart (first ++ next) := by
  intro literal member
  rcases List.mem_append.mp member with present | present
  · exact left literal present
  · exact right literal present

/-- When two extensionally equal boxes both have a full side, the two
    actual upper endpoints are extensionally equal, even if their guards
    are written differently. -/
theorem SystemEq.cross_upper_of_active {chart : Profile d} {leftCap rightCap : Expr d} {leftRows rightRows : Rows d}
    (same : SystemEq chart (.hcomp leftCap leftRows) (.hcomp rightCap rightRows))
    {left right : Profile d × Expr (d+1)} (leftMember : left ∈ leftRows.entries) (rightMember : right ∈ rightRows.entries)
    (leftActive : Covers chart left.1) (rightActive : Covers chart right.1) :
    SystemEq chart (left.2.endpoint true) (right.2.endpoint true) := by
  cases same with
  | empty invalid => exact .empty invalid
  | hcomp _ _ cross =>
    have covered : Covers chart ((chart ++ left.1) ++ right.1) :=
      unionCoverage (unionCoverage (fun _ present => present) leftActive) rightActive
    have projected : ChartImage (CubeSub.close true) (liftProfile ((chart ++ left.1) ++ right.1)) chart := by
      change ∃ face ∈ pullCube (CubeSub.close true) (liftProfile ((chart ++ left.1) ++ right.1)), Covers chart face
      rw [← CubeSub.close_fromBasic, BoundSides.pullCube_basic, BoundSides.pull_close_liftProfile]
      exact ⟨_, List.mem_cons_self, covered⟩
    exact (cross left leftMember right rightMember).reindex (CubeSub.close true) projected

theorem observeSystem_congr {chart : Profile d} {left right : Expr d} (same : SystemEq chart left right) :
    ∀ (leftTyped : SystemTyped left) (rightTyped : SystemTyped right),
      SystemEq chart (observeSystem chart left leftTyped).result (observeSystem chart right rightTyped).result :=
  match same with
  | .empty invalid => fun _ _ => .empty invalid
  | .atom atoms => by
    intro leftTyped rightTyped
    rw [observe_atom, observe_atom, atoms.observe_eq]
    exact .atom (.refl _)
  | @SystemEq.hcomp _ _ leftRows rightRows leftCap rightCap caps extent cross => by
    intro leftTyped rightTyped
    by_cases valid : Consistent (signed chart)
    · have available := (sameExtent_iff_profiles chart leftRows rightRows).mp extent chart valid (fun _ item => item)
      cases foundLeft : pick chart leftRows with
      | none =>
        cases foundRight : pick chart rightRows with
        | none =>
          rw [observe_dormant chart leftTyped foundLeft, observe_dormant chart rightTyped foundRight]
          exact .hcomp caps extent cross
        | some right =>
          have ready := (pick_isSome_iff chart leftRows).mpr (available.mpr ⟨right, pick_member foundRight, pick_active foundRight⟩)
          simp [foundLeft] at ready
      | some left =>
        cases foundRight : pick chart rightRows with
        | none =>
          have ready := (pick_isSome_iff chart rightRows).mpr (available.mp ⟨left, pick_member foundLeft, pick_active foundLeft⟩)
          simp [foundRight] at ready
        | some right =>
          rw [observe_active chart leftTyped foundLeft, observe_active chart rightTyped foundRight]
          exact observeSystem_congr (SystemEq.cross_upper_of_active (.hcomp caps extent cross)
            (pick_member foundLeft) (pick_member foundRight) (pick_active foundLeft) (pick_active foundRight))
            (upper_typed leftTyped (pick_member foundLeft)) (upper_typed rightTyped (pick_member foundRight))
    · exact .empty valid
termination_by left.height
decreasing_by exact endpoint_lt_box (pick_member foundLeft) true

private theorem observe_full_congr (chart : Profile d) {cap : Expr d} {rows : Rows d}
    (valid : SystemTyped (.hcomp cap rows)) {row : Profile d × Expr (d+1)}
    (member : row ∈ rows.entries) (active : Covers chart row.1) :
    SystemEq chart (observeSystem chart (.hcomp cap rows) valid).result
      (observeSystem chart (row.2.endpoint true) (upper_typed valid member)).result := by
  cases chosen : pick chart rows with
  | none =>
    have available := (pick_isSome_iff chart rows).mpr ⟨row, member, active⟩
    simp [chosen] at available
  | some picked =>
    rw [observe_active chart valid chosen]
    exact observeSystem_congr
      (systemEq_upper_of_active valid (pick_member chosen) member (pick_active chosen) active)
      (upper_typed valid (pick_member chosen)) (upper_typed valid member)

theorem HeadStep.toEquation {chart : Profile d} {left right : Expr d} (move : HeadStep chart left right) :
    SystemEquation chart left right := by
  cases move with
  | @atomic atom _ =>
    exact .extensional (systemTyped_atom _) (systemTyped_atom _) (.atom (atom.observe_sound chart))
  | full valid member active => exact .full valid member active

/-- One-step peaks join immediately modulo the extensional comparison. -/
theorem HeadStep.local_peak_modulo {chart : Profile d} {source left right : Expr d}
    (first : HeadStep chart source left) (next : HeadStep chart source right) : SystemEq chart left right := by
  cases first with
  | atomic _ =>
    cases next with
    | atomic _ => exact .atom (.refl _)
  | full valid leftMember leftActive =>
    cases next with
    | full _ rightMember rightActive => exact systemEq_upper_of_active valid leftMember rightMember leftActive rightActive

theorem HeadStep.observed_eq {chart : Profile d} {left right : Expr d} (step : HeadStep chart left right)
    (leftTyped : SystemTyped left) (rightTyped : SystemTyped right) :
    SystemEq chart (observeSystem chart left leftTyped).result (observeSystem chart right rightTyped).result := by
  cases step with
  | @atomic atom _ =>
    rw [observe_atom, observe_atom, atom_observe_idempotent]
    exact .atom (.refl _)
  | full valid member active => exact observe_full_congr chart valid member active

def HeadNormal (chart : Profile d) (term : Expr d) : Prop :=
  ∀ next, ¬ HeadStep chart term next

/-- The existing executable observer computes a reachable head normal form. -/
theorem observeSystem_head_normal (chart : Profile d) (term : Expr d) (typed : SystemTyped term) :
    HeadPath chart term (observeSystem chart term typed).result ∧
      HeadNormal chart (observeSystem chart term typed).result :=
  match term with
  | .atom atom => by
    rw [observe_atom]
    constructor
    · by_cases changes : atom.observe chart ≠ atom
      · exact .single (.atomic changes)
      · have same : atom.observe chart = atom := Classical.byContradiction changes
        rw [same]
        exact .refl _
    · intro _ step
      cases step with
      | atomic changes => exact changes (atom_observe_idempotent chart atom)
  | .hcomp cap rows => by
    cases selected : pick chart rows with
    | none =>
      rw [observe_dormant chart typed selected]
      refine ⟨.refl _, ?_⟩
      intro _ step
      cases step with
      | full _ member active =>
        have ready := (pick_isSome_iff chart rows).mpr ⟨_, member, active⟩
        simp [selected] at ready
    | some wall =>
      rw [observe_active chart typed selected]
      obtain ⟨path, normal⟩ := observeSystem_head_normal chart (wall.2.endpoint true) (upper_typed typed (pick_member selected))
      exact ⟨.more (.full typed (pick_member selected) (pick_active selected)) path, normal⟩
termination_by term.height
decreasing_by exact endpoint_lt_box (pick_member selected) true

private theorem headPath_typed {chart : Profile d} {left right : Expr d} (path : HeadPath chart left right) :
    SystemTyped left → SystemTyped right := by
  induction path with
  | refl _ => exact id
  | more step _ ih => exact fun _ => ih step.typed.2

theorem headPath_observed_eq {chart : Profile d} {left right : Expr d} (path : HeadPath chart left right) :
    ∀ (leftTyped : SystemTyped left) (rightTyped : SystemTyped right),
      SystemEq chart (observeSystem chart left leftTyped).result (observeSystem chart right rightTyped).result := by
  induction path with
  | refl term =>
    intro typed _
    exact systemEq_refl chart _ (observeSystem chart term typed).typed
  | more step _ ih =>
    intro leftTyped rightTyped
    exact (step.observed_eq leftTyped step.typed.2).trans (ih step.typed.2 rightTyped)

/-- Every pair of finite root reduction paths can be extended to head
    normal forms related by the executable extensional comparison. -/
theorem headPath_confluent_modulo {chart : Profile d} {source left right : Expr d} (typed : SystemTyped source)
    (first : HeadPath chart source left) (next : HeadPath chart source right) :
    ∃ leftResult rightResult,
      HeadPath chart left leftResult ∧ HeadPath chart right rightResult ∧
      HeadNormal chart leftResult ∧ HeadNormal chart rightResult ∧ SystemEq chart leftResult rightResult := by
  have leftTyped := headPath_typed first typed
  have rightTyped := headPath_typed next typed
  obtain ⟨leftPath, leftStable⟩ := observeSystem_head_normal chart left leftTyped
  obtain ⟨rightPath, rightStable⟩ := observeSystem_head_normal chart right rightTyped
  exact ⟨_, _, leftPath, rightPath, leftStable, rightStable,
    (headPath_observed_eq first typed leftTyped).symm.trans (headPath_observed_eq next typed rightTyped)⟩

theorem SystemEquation.typed {chart : Profile d} {left right : Expr d} (same : SystemEquation chart left right) :
    SystemTyped left ∧ SystemTyped right := by
  induction same with
  | extensional first next _ => exact ⟨first, next⟩
  | full valid member _ => exact ⟨valid, upper_typed valid member⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ firstIH nextIH => exact ⟨firstIH.1, nextIH.2⟩

theorem SystemEquation.observed_eq {chart : Profile d} {left right : Expr d} (same : SystemEquation chart left right) :
    ∀ (leftTyped : SystemTyped left) (rightTyped : SystemTyped right),
      SystemEq chart (observeSystem chart left leftTyped).result (observeSystem chart right rightTyped).result := by
  induction same with
  | extensional _ _ comparison =>
    intro leftTyped rightTyped
    exact observeSystem_congr comparison leftTyped rightTyped
  | full valid member active =>
    intro _ _
    exact observe_full_congr chart valid member active
  | symm _ ih =>
    intro leftTyped rightTyped
    exact (ih rightTyped leftTyped).symm
  | trans first _ firstIH nextIH =>
    intro leftTyped rightTyped
    exact (firstIH leftTyped first.typed.2).trans (nextIH first.typed.2 rightTyped)

/-- A decision procedure for the typed equation generated by root steps
    and the extensional system comparison. -/
def checkHeadConversion (chart : Profile d) (left right : Expr d)
    (leftTyped : SystemTyped left) (rightTyped : SystemTyped right) : Bool :=
  checkSystemEq chart (observeSystem chart left leftTyped).result (observeSystem chart right rightTyped).result

theorem checkHeadConversion_iff (chart : Profile d) (left right : Expr d)
    (leftTyped : SystemTyped left) (rightTyped : SystemTyped right) :
    checkHeadConversion chart left right leftTyped rightTyped = true ↔ SystemEquation chart left right := by
  unfold checkHeadConversion
  rw [checkSystemEq_iff]
  constructor
  · intro compare
    let first := observeSystem chart left leftTyped
    let next := observeSystem chart right rightTyped
    exact first.sound.trans ((SystemEquation.extensional first.typed next.typed compare).trans next.sound.symm)
  · intro same
    exact same.observed_eq leftTyped rightTyped

/-- Extensional conversion matches a root contraction by one root step
    or by leaving the other term in place. -/
theorem HeadStep.match_modulo {chart : Profile d} {source chosen other : Expr d}
    (move : HeadStep chart source chosen) (same : SystemEq chart source other) (otherTyped : SystemTyped other) :
    ∃ result, (other = result ∨ HeadStep chart other result) ∧ SystemEq chart chosen result := by
  cases move with
  | @atomic value _ =>
    cases same with
    | empty impossible => exact ⟨_, .inl rfl, .empty impossible⟩
    | atom eq =>
      rename_i otherAtom
      by_cases changes : otherAtom.observe chart ≠ otherAtom
      · refine ⟨_, .inr (.atomic changes), ?_⟩
        rw [eq.observe_eq]
        exact .atom (.refl _)
      · have fixed : otherAtom.observe chart = otherAtom := Classical.byContradiction changes
        refine ⟨_, .inl rfl, ?_⟩
        rw [eq.observe_eq, fixed]
        exact .atom (.refl _)
  | @full cap rows valid wall member active =>
    cases same with
    | empty impossible => exact ⟨_, .inl rfl, .empty impossible⟩
    | hcomp caps extent lines =>
      rename_i otherRows otherCap
      by_cases consistency : Consistent (signed chart)
      · have enabled := ((sameExtent_iff_profiles chart rows otherRows).mp extent chart consistency (fun _ h => h)).mp
          ⟨wall, member, active⟩
        cases selected : pick chart otherRows with
        | none =>
          have available := (pick_isSome_iff chart otherRows).mpr enabled
          simp [selected] at available
        | some selectedRow =>
          exact ⟨_, .inr (.full otherTyped (pick_member selected) (pick_active selected)),
            SystemEq.cross_upper_of_active (.hcomp caps extent lines)
              member (pick_member selected) active (pick_active selected)⟩
      · exact ⟨_, .inl rfl, .empty consistency⟩

/-- Check both source trees before deciding their typed root equation. -/
def checkHeadConversionRaw (chart : Profile d) (left right : Expr d) : Bool :=
  if leftTyped : checkSystemTyped left = true then
    if rightTyped : checkSystemTyped right = true then
      checkHeadConversion chart left right leftTyped rightTyped
    else false
  else false

theorem checkHeadConversionRaw_iff (chart : Profile d) (left right : Expr d) :
    checkHeadConversionRaw chart left right = true ↔ SystemEquation chart left right := by
  unfold checkHeadConversionRaw
  split
  · rename_i leftTyped
    split
    · rename_i rightTyped
      exact checkHeadConversion_iff chart left right leftTyped rightTyped
    · rename_i rejected
      constructor
      · intro impossible
        cases impossible
      · intro same
        exact (rejected same.typed.2).elim
  · rename_i rejected
    constructor
    · intro impossible
      cases impossible
    · intro same
      exact (rejected same.typed.1).elim

theorem checkHeadConversionRaw_reindex {source : Profile d} {left right : Expr d}
    (accepted : checkHeadConversionRaw source left right = true) (sub : CubeSub d e)
    {target : Profile e} (forced : ChartImage sub source target) :
    checkHeadConversionRaw target (left.reindex sub) (right.reindex sub) = true :=
  (checkHeadConversionRaw_iff _ _ _).mpr (((checkHeadConversionRaw_iff _ _ _).mp accepted).reindex sub forced)

namespace Examples

private def inner : Expr 2 :=
  .hcomp (.atom .base) (.cons [(0, true)] (.atom (.loop (.literal 0 true))) .empty)

private def outer : Expr 1 :=
  .hcomp (inner.endpoint false) (.cons [(0, true)] inner .empty)

#guard checkHeadConversionRaw [(0, true)] outer (.atom .base)
#guard !(checkSystemEq [(0, true)] outer (.atom .base))
#guard !(checkHeadConversionRaw [] outer (.atom .base))

private def moving : Expr 2 := .hcomp (.atom (.loop (.join (.literal 0 true) (.literal 1 true)))) .empty
private def stationary : Expr 2 := .hcomp (.atom .base) .empty
private def twoActive : Expr 1 :=
  .hcomp (.hcomp (.atom .base) .empty) (.cons [(0, true)] moving (.cons [(0, true)] stationary .empty))

#guard checkSystemTyped twoActive
#guard decide (moving.endpoint true ≠ stationary.endpoint true)
#guard checkHeadConversionRaw [(0, true)] (moving.endpoint true) (stationary.endpoint true)
#guard checkHeadConversionRaw [(0, true)] twoActive (stationary.endpoint true)

private def reversal : CubeSub 1 1 := fun _ => .literal 0 false

#guard checkHeadConversionRaw [(0, false)] (outer.reindex reversal) (.atom .base)

end Examples

end NatCubical.DependentVectors.RecursiveCircle
