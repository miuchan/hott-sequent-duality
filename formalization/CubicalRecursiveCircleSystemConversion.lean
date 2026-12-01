import CubicalRecursiveCircleConversion

namespace NatCubical.DependentVectors.RecursiveCircle

open BoundSides (Covers CubeSub Profile coversB coversB_iff liftProfile pullCube signed)
open CCHMGeometry (Consistent consistentB consistentB_iff)
open SimpleFunctions (ChartImage)

def hasGuard (rows : Rows d) (chart : Profile d) : Prop :=
  ∃ row ∈ rows.entries, Covers chart row.1

def hasGuardB (rows : Rows d) (chart : Profile d) : Bool :=
  rows.entries.any (fun row => coversB chart row.1)

theorem hasGuardB_iff (rows : Rows d) (chart : Profile d) :
    hasGuardB rows chart = true ↔ hasGuard rows chart := by
  simp only [hasGuardB, hasGuard, List.any_eq_true, coversB_iff]

def extentIncluded (chart : Profile d) (left right : Rows d) : Prop :=
  ∀ row ∈ left.entries, Consistent (signed (chart ++ row.1)) → hasGuard right (chart ++ row.1)

def SameExtent (chart : Profile d) (left right : Rows d) : Prop :=
  extentIncluded chart left right ∧ extentIncluded chart right left

def checkExtentIncluded (chart : Profile d) (left right : Rows d) : Bool :=
  left.entries.all fun row => !consistentB (signed (chart ++ row.1)) || hasGuardB right (chart ++ row.1)

def checkSameExtent (chart : Profile d) (left right : Rows d) : Bool :=
  checkExtentIncluded chart left right && checkExtentIncluded chart right left

theorem checkExtentIncluded_iff (chart : Profile d) (left right : Rows d) :
    checkExtentIncluded chart left right = true ↔ extentIncluded chart left right := by
  simp only [checkExtentIncluded, extentIncluded, List.all_eq_true]
  constructor
  · intro checked row member valid
    have result := checked row member
    rw [(consistentB_iff _).mpr valid, Bool.not_true, Bool.false_or] at result
    exact (hasGuardB_iff _ _).mp result
  · intro included row member
    cases test : consistentB (signed (chart ++ row.1)) with
    | false => rfl
    | true =>
      rw [Bool.not_true, Bool.false_or]
      exact (hasGuardB_iff _ _).mpr (included row member ((consistentB_iff _).mp test))

theorem checkSameExtent_iff (chart : Profile d) (left right : Rows d) :
    checkSameExtent chart left right = true ↔ SameExtent chart left right := by
  simp only [checkSameExtent, SameExtent, Bool.and_eq_true, checkExtentIncluded_iff]

private theorem coversBoth {target first next : Profile d} (left : Covers target first) (right : Covers target next) :
    Covers target (first ++ next) := by
  intro literal member
  rcases List.mem_append.mp member with belongs | belongs
  · exact left literal belongs
  · exact right literal belongs

/-- Extent equality tests all consistent refining profiles in the free
    signed face geometry, including profiles with unassigned names. -/
theorem sameExtent_iff_profiles (chart : Profile d) (left right : Rows d) :
    SameExtent chart left right ↔ ∀ profile : Profile d, Consistent (signed profile) →
      Covers profile chart → (hasGuard left profile ↔ hasGuard right profile) := by
  have transport {first next : Rows d} (included : extentIncluded chart first next) {profile : Profile d}
      (valid : Consistent (signed profile)) (covers : Covers profile chart)
      (active : hasGuard first profile) : hasGuard next profile := by
    obtain ⟨origin, belongs, forced⟩ := active
    have overlap := coversBoth covers forced
    obtain ⟨chosen, inNext, activeAt⟩ := included origin belongs (overlap.consistent valid)
    exact ⟨chosen, inNext, overlap.trans activeAt⟩
  constructor
  · rintro ⟨forward, backward⟩ profile valid covers
    exact ⟨transport forward valid covers, transport backward valid covers⟩
  · intro agrees
    constructor
    · intro row member valid
      exact (agrees (chart ++ row.1) valid (BoundSides.covers_append_left _ _)).mp
        ⟨row, member, BoundSides.covers_append_right _ _⟩
    · intro row member valid
      exact (agrees (chart ++ row.1) valid (BoundSides.covers_append_left _ _)).mpr
        ⟨row, member, BoundSides.covers_append_right _ _⟩

private theorem pullRow {rows : Rows d} {sub : CubeSub d e} {row : Profile e × Expr (e+1)} :
    row ∈ (rows.reindex sub).entries ↔
      ∃ old ∈ rows.entries, ∃ face ∈ pullCube sub old.1, (face, old.2.reindex sub.lift) = row := by
  simp only [Rows.reindexed_entries, List.mem_flatMap, List.mem_map]

theorem extentIncluded_reindex {source : Profile d} {left right : Rows d}
    (included : extentIncluded source left right) (sub : CubeSub d e) {target : Profile e}
    (forced : ChartImage sub source target) : extentIncluded target (left.reindex sub) (right.reindex sub) := by
  intro row member valid
  obtain ⟨old, inOld, face, pulled, rfl⟩ := pullRow.mp member
  have atSource := BoundSides.pullCube_append_coverage sub forced pulled
  have sourceValid := BoundSides.pullCube_coverage_consistent_origin sub atSource valid
  obtain ⟨image, imageMember, toImage⟩ := included old inOld sourceValid
  obtain ⟨clause, hit, visible⟩ := BoundSides.pullCube_restrict sub toImage atSource
  exact ⟨(clause, image.2.reindex sub.lift), pullRow.mpr ⟨image, imageMember, clause, hit, rfl⟩, visible⟩

theorem SameExtent.reindex {source : Profile d} {left right : Rows d}
    (same : SameExtent source left right) (sub : CubeSub d e) {target : Profile e}
    (forced : ChartImage sub source target) : SameExtent target (left.reindex sub) (right.reindex sub) :=
  ⟨extentIncluded_reindex same.1 sub forced, extentIncluded_reindex same.2 sub forced⟩

/-- Extensional guarded congruence compares caps and whole moving lines
    on cross intersections. The guard presentations need only cover
    the same extent on the ambient chart. -/
inductive SystemEq : {d : Nat} → Profile d → Expr d → Expr d → Prop
  | empty {chart : Profile d} : ¬ Consistent (signed chart) → SystemEq chart left right
  | atom {chart : Profile d} : CircleAtomEq chart left right → SystemEq chart (.atom left) (.atom right)
  | hcomp {chart : Profile d} {leftRows rightRows : Rows d} {leftCap rightCap : Expr d} :
      SystemEq chart leftCap rightCap → SameExtent chart leftRows rightRows →
      (∀ left ∈ leftRows.entries, ∀ right ∈ rightRows.entries,
        SystemEq (liftProfile ((chart ++ left.1) ++ right.1)) left.2 right.2) →
      SystemEq chart (.hcomp leftCap leftRows) (.hcomp rightCap rightRows)

def checkSystemEq (chart : Profile d) (left right : Expr d) : Bool :=
  if consistentB (signed chart) then
    match left, right with
    | .atom first, .atom next => checkCircleAtomEq chart first next
    | .hcomp leftCap leftRows, .hcomp rightCap rightRows =>
      (checkSystemEq chart leftCap rightCap && checkSameExtent chart leftRows rightRows) &&
        leftRows.entries.attach.all (fun leftRow =>
          rightRows.entries.all (fun rightRow =>
            checkSystemEq (liftProfile ((chart ++ leftRow.val.1) ++ rightRow.1)) leftRow.val.2 rightRow.2))
    | _, _ => false
  else true
termination_by left.height
decreasing_by
  · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
  · exact line_lt_box leftRow.property

private theorem systemEq_inconsistent (chart : Profile d) (left right : Expr d)
    (checked : consistentB (signed chart) = false) : checkSystemEq chart left right = true ↔ SystemEq chart left right := by
  rw [checkSystemEq.eq_def, checked]
  simp only [Bool.false_eq_true, ite_false]
  exact ⟨fun _ => .empty (fun valid => by simpa [checked] using (consistentB_iff _).mpr valid), fun _ => True.intro⟩

theorem checkSystemEq_iff (chart : Profile d) (left right : Expr d) :
    checkSystemEq chart left right = true ↔ SystemEq chart left right :=
  match left, right with
  | .atom first, .atom next => by
    cases checked : consistentB (signed chart) with
    | false => exact systemEq_inconsistent chart _ _ checked
    | true =>
      rw [checkSystemEq.eq_def, checked]
      exact (checkCircleAtomEq_iff chart first next).trans
        ⟨SystemEq.atom, fun same => by
          cases same with
          | empty impossible => exact (impossible ((consistentB_iff _).mp checked)).elim
          | atom eq => exact eq⟩
  | .atom _, .hcomp _ _ => by
    cases checked : consistentB (signed chart) with
    | false => exact systemEq_inconsistent chart _ _ checked
    | true =>
      rw [checkSystemEq.eq_def, checked]
      constructor
      · intro impossible
        cases impossible
      · intro same
        cases same with | empty impossible => exact (impossible ((consistentB_iff _).mp checked)).elim
  | .hcomp _ _, .atom _ => by
    cases checked : consistentB (signed chart) with
    | false => exact systemEq_inconsistent chart _ _ checked
    | true =>
      rw [checkSystemEq.eq_def, checked]
      constructor
      · intro impossible
        cases impossible
      · intro same
        cases same with | empty impossible => exact (impossible ((consistentB_iff _).mp checked)).elim
  | .hcomp leftCap leftRows, .hcomp rightCap rightRows => by
    cases checked : consistentB (signed chart) with
    | false => exact systemEq_inconsistent chart _ _ checked
    | true =>
      rw [checkSystemEq.eq_def, checked]
      simp only [ite_true, Bool.and_eq_true, List.all_eq_true, checkSameExtent_iff]
      constructor
      · rintro ⟨⟨cap, extent⟩, compare⟩
        refine .hcomp ((checkSystemEq_iff chart leftCap rightCap).mp cap) extent ?_
        intro leftRow inLeft rightRow inRight
        exact (checkSystemEq_iff (liftProfile ((chart ++ leftRow.1) ++ rightRow.1)) leftRow.2 rightRow.2).mp
          (compare ⟨leftRow, inLeft⟩ (List.mem_attach _ _) rightRow inRight)
      · intro same
        cases same with
        | empty impossible => exact (impossible ((consistentB_iff _).mp checked)).elim
        | hcomp caps extent sides =>
          refine ⟨⟨(checkSystemEq_iff chart leftCap rightCap).mpr caps, extent⟩, ?_⟩
          intro leftRow _ rightRow inRight
          exact (checkSystemEq_iff (liftProfile ((chart ++ leftRow.val.1) ++ rightRow.1))
            leftRow.val.2 rightRow.2).mpr (sides leftRow.val leftRow.property rightRow inRight)
termination_by left.height
decreasing_by
  · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
  · exact line_lt_box inLeft
  · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
  · exact line_lt_box leftRow.property

theorem SystemEq.reindex {source : Profile d} {left right : Expr d} (same : SystemEq source left right)
    (sub : CubeSub d e) {target : Profile e} (forced : ChartImage sub source target) :
    SystemEq target (left.reindex sub) (right.reindex sub) :=
  match same with
  | .empty impossible => .empty (BoundSides.pullCube_inconsistent sub impossible forced)
  | .atom same => .atom (same.reindex sub forced)
  | .hcomp caps extent sides => by
    refine .hcomp (SystemEq.reindex caps sub forced) (extent.reindex sub forced) ?_
    intro leftRow inLeft rightRow inRight
    obtain ⟨oldLeft, inOldLeft, leftFace, hitLeft, rfl⟩ := pullRow.mp inLeft
    obtain ⟨oldRight, inOldRight, rightFace, hitRight, rfl⟩ := pullRow.mp inRight
    have both := BoundSides.pullCube_append_coverage sub
      (BoundSides.pullCube_append_coverage sub forced hitLeft) hitRight
    exact SystemEq.reindex (sides oldLeft inOldLeft oldRight inOldRight) sub.lift (BoundSides.pullCube_lift_coverage sub both)
termination_by left.height
decreasing_by
  · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
  · exact line_lt_box inOldLeft

def extentFormula (rows : Rows d) : CCHMGeometry.Formula :=
  CCHMGeometry.fromClauses (rows.entries.map (fun row => signed row.1))

private theorem guard_eval (guard chart : Profile d) :
    (CCHMGeometry.clauseFormula (signed guard)).eval (signed chart).contains = true ↔ Covers chart guard := by
  rw [CCHMGeometry.eval_clauseFormula]
  constructor
  · intro stored literal member
    have signedMember : (literal.1.val, literal.2) ∈ signed guard := List.mem_map.mpr ⟨literal, member, rfl⟩
    obtain ⟨same, visible, equality⟩ := List.mem_map.mp (List.contains_iff_mem.mp (stored _ signedMember))
    have equal : same = literal := Prod.ext (Fin.ext (congrArg Prod.fst equality)) (congrArg (fun pair : CCHMGeometry.Literal => pair.2) equality)
    exact equal ▸ visible
  · intro covers literal member
    obtain ⟨original, inGuard, rfl⟩ := List.mem_map.mp member
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨original, covers original inGuard, rfl⟩)

theorem extentFormula_holds_iff (rows : Rows d) (chart : Profile d) :
    (extentFormula rows).holds (signed chart) = true ↔ hasGuard rows chart := by
  unfold extentFormula hasGuard CCHMGeometry.Formula.holds
  generalize rows.entries = entries
  induction entries with
  | nil => simp [CCHMGeometry.fromClauses, CCHMGeometry.Formula.eval]
  | cons row tail ih =>
    simp only [List.map_cons, CCHMGeometry.fromClauses, CCHMGeometry.Formula.eval, Bool.or_eq_true, guard_eval, ih]
    constructor
    · rintro (visible | ⟨next, member, visible⟩)
      · exact ⟨row, List.mem_cons_self, visible⟩
      · exact ⟨next, List.mem_cons_of_mem _ member, visible⟩
    · rintro ⟨next, member, visible⟩
      rcases List.mem_cons.mp member with rfl | retained
      · exact .inl visible
      · exact .inr ⟨next, retained, visible⟩

theorem checkSameExtent_iff_formula (chart : Profile d) (left right : Rows d) :
    checkSameExtent chart left right = true ↔ ∀ profile : Profile d, Consistent (signed profile) →
      Covers profile chart →
      ((extentFormula left).holds (signed profile) = true ↔ (extentFormula right).holds (signed profile) = true) := by
  rw [checkSameExtent_iff, sameExtent_iff_profiles]
  simp only [extentFormula_holds_iff]

/-- Check whole recursive sides and endpoint restrictions using the
    cover-extensional source congruence on boundary charts. -/
def checkSystemTyped (term : Expr d) : Bool :=
  match term with
  | .atom _ => true
  | .hcomp cap rows =>
    (checkSystemTyped cap &&
      rows.entries.attach.all (fun row =>
        (checkSystemTyped row.val.2 && (checkSystemTyped (row.val.2.endpoint false) &&
          checkSystemTyped (row.val.2.endpoint true))) &&
            checkSystemEq row.val.1 cap (row.val.2.endpoint false))) &&
      rows.entries.all (fun left => rows.entries.all (fun right =>
        checkSystemEq (liftProfile (left.1 ++ right.1)) left.2 right.2))
termination_by term.height
decreasing_by
  · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
  · exact line_lt_box row.property
  · exact endpoint_lt_box row.property false
  · exact endpoint_lt_box row.property true

def SystemTyped (term : Expr d) : Prop := checkSystemTyped term = true

theorem systemTyped_atom (value : CircleAtom d) : SystemTyped (.atom value) :=
  checkSystemTyped.eq_def _

theorem systemTyped_hcomp_iff (cap : Expr d) (rows : Rows d) :
    SystemTyped (.hcomp cap rows) ↔
      (SystemTyped cap ∧ ∀ row ∈ rows.entries,
        (SystemTyped row.2 ∧ SystemTyped (row.2.endpoint false) ∧ SystemTyped (row.2.endpoint true)) ∧
          SystemEq row.1 cap (row.2.endpoint false)) ∧
      (∀ left ∈ rows.entries, ∀ right ∈ rows.entries, SystemEq (liftProfile (left.1 ++ right.1)) left.2 right.2) := by
  unfold SystemTyped
  rw [checkSystemTyped.eq_def]
  simp only [Bool.and_eq_true, List.all_eq_true, checkSystemEq_iff]
  constructor
  · rintro ⟨⟨typedCap, sides⟩, overlaps⟩
    exact ⟨⟨typedCap, fun row member => sides ⟨row, member⟩ (List.mem_attach _ _)⟩, overlaps⟩
  · rintro ⟨⟨typedCap, sides⟩, overlaps⟩
    exact ⟨⟨typedCap, fun row _ => sides row.val row.property⟩, overlaps⟩

theorem systemTyped_reindex (term : Expr d) (valid : SystemTyped term) (sub : CubeSub d e) :
    SystemTyped (term.reindex sub) :=
  match term with
  | .atom value => systemTyped_atom (value.reindex sub)
  | .hcomp cap rows => by
    obtain ⟨⟨capValid, sides⟩, overlaps⟩ := (systemTyped_hcomp_iff cap rows).mp valid
    apply (systemTyped_hcomp_iff (cap.reindex sub) (rows.reindex sub)).mpr
    constructor
    · refine ⟨systemTyped_reindex cap capValid sub, ?_⟩
      intro row member
      obtain ⟨old, inRows, face, hit, rfl⟩ := pullRow.mp member
      have side := sides old inRows
      simp only [Expr.endpoint_reindex]
      exact ⟨⟨systemTyped_reindex old.2 side.1.1 sub.lift,
        systemTyped_reindex (old.2.endpoint false) side.1.2.1 sub,
        systemTyped_reindex (old.2.endpoint true) side.1.2.2 sub⟩,
        side.2.reindex sub ⟨face, hit, fun _ present => present⟩⟩
    · intro left inLeft right inRight
      obtain ⟨oldLeft, inOldLeft, leftFace, leftHit, rfl⟩ := pullRow.mp inLeft
      obtain ⟨oldRight, inOldRight, rightFace, rightHit, rfl⟩ := pullRow.mp inRight
      exact (overlaps oldLeft inOldLeft oldRight inOldRight).reindex sub.lift
        ⟨liftProfile (leftFace ++ rightFace), BoundSides.pullCube_overlap sub leftHit rightHit,
          fun _ present => present⟩
termination_by term.height
decreasing_by
  · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
  · exact line_lt_box inRows
  · exact endpoint_lt_box inRows false
  · exact endpoint_lt_box inRows true

private theorem atomRefine {source target : Profile d} {left right : CircleAtom d}
    (same : CircleAtomEq source left right) (covers : Covers target source) :
    CircleAtomEq target left right := by
  induction same with
  | refl atom => exact .refl atom
  | endpoint forces =>
    obtain ⟨face, listed, visible⟩ := forces
    exact .endpoint ⟨face, listed, covers.trans visible⟩
  | empty invalid left right => exact .empty (fun valid => invalid (covers.consistent valid)) left right
  | symm _ ih => exact ih.symm
  | trans _ _ firstIH nextIH => exact firstIH.trans nextIH

private theorem extentRefine {source target : Profile d} {left right : Rows d}
    (included : extentIncluded source left right) (covers : Covers target source) :
    extentIncluded target left right := by
  intro row member valid
  have smaller := covers.append (fun _ present => present : Covers row.1 row.1)
  obtain ⟨found, inRight, visible⟩ := included row member (smaller.consistent valid)
  exact ⟨found, inRight, smaller.trans visible⟩

theorem SystemEq.refine {source target : Profile d} {left right : Expr d}
    (same : SystemEq source left right) (covers : Covers target source) : SystemEq target left right :=
  match same with
  | .empty invalid => .empty (fun valid => invalid (covers.consistent valid))
  | .atom proof => .atom (atomRefine proof covers)
  | .hcomp cap ⟨forth, back⟩ cross => by
    refine .hcomp (SystemEq.refine cap covers) ⟨extentRefine forth covers, extentRefine back covers⟩ ?_
    intro leftRow leftMember rightRow rightMember
    have smaller := (covers.append (fun _ present => present : Covers leftRow.1 leftRow.1)).append
      (fun _ present => present : Covers rightRow.1 rightRow.1)
    exact SystemEq.refine (cross leftRow leftMember rightRow rightMember) smaller.lift
termination_by left.height
decreasing_by
  · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
  · exact line_lt_box leftMember

theorem systemEq_refl (chart : Profile d) (term : Expr d) (typed : SystemTyped term) :
    SystemEq chart term term :=
  match term with
  | .atom value => .atom (.refl value)
  | .hcomp cap rows => by
    obtain ⟨⟨capTyped, _⟩, overlaps⟩ := (systemTyped_hcomp_iff cap rows).mp typed
    have extent : extentIncluded chart rows rows := fun row member _ =>
      ⟨row, member, BoundSides.covers_append_right _ _⟩
    refine .hcomp (systemEq_refl chart cap capTyped) ⟨extent, extent⟩ ?_
    intro left leftMember right rightMember
    have covers := (BoundSides.covers_append_right chart left.1).append
      (fun _ present => present : Covers right.1 right.1)
    exact (overlaps left leftMember right rightMember).refine covers.lift
termination_by term.height
decreasing_by exact Nat.lt_succ_of_le (Nat.le_max_left _ _)

private theorem coversSwap (chart first next : Profile d) :
    Covers ((chart ++ first) ++ next) ((chart ++ next) ++ first) := by
  have coveredPrefix := BoundSides.covers_append_left (chart ++ first) next
  exact coversBoth (coversBoth (coveredPrefix.trans (BoundSides.covers_append_left chart first))
    (BoundSides.covers_append_right _ _)) (coveredPrefix.trans (BoundSides.covers_append_right chart first))

theorem SystemEq.symm {chart : Profile d} {left right : Expr d} (same : SystemEq chart left right) :
    SystemEq chart right left :=
  match same with
  | .empty invalid => .empty invalid
  | .atom proof => .atom proof.symm
  | .hcomp caps extent sides => by
    refine .hcomp (SystemEq.symm caps) ⟨extent.2, extent.1⟩ ?_
    intro rightRow rightMember leftRow leftMember
    exact (SystemEq.symm (sides leftRow leftMember rightRow rightMember)).refine
      (coversSwap chart rightRow.1 leftRow.1).lift
termination_by left.height
decreasing_by
  · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
  · exact line_lt_box leftMember

private theorem liftConsistency (profile : Profile d) :
    Consistent (signed (liftProfile profile)) → Consistent (signed profile) := by
  let raise (literal : CCHMGeometry.Literal) : CCHMGeometry.Literal := (literal.1 + 1, literal.2)
  have signedLift : signed (liftProfile profile) = (signed profile).map raise := by
    simp only [signed, liftProfile, List.map_map]
    rfl
  intro valid literal listed oppositeListed
  rw [signedLift] at valid
  exact valid (raise literal) (List.mem_map_of_mem listed) (List.mem_map_of_mem (f := raise) oppositeListed)

theorem SystemEq.trans {chart : Profile d} {left middle right : Expr d}
    (first : SystemEq chart left middle) (next : SystemEq chart middle right) : SystemEq chart left right :=
  match first, next with
  | .empty invalid, _ => .empty invalid
  | _, .empty invalid => .empty invalid
  | .atom first, .atom next => .atom (first.trans next)
  | .hcomp firstCap firstExtent firstSides, .hcomp nextCap nextExtent nextSides => by
    have extent := (sameExtent_iff_profiles chart _ _).mpr (fun profile valid covers =>
      ((sameExtent_iff_profiles chart _ _).mp firstExtent profile valid covers).trans
        ((sameExtent_iff_profiles chart _ _).mp nextExtent profile valid covers))
    refine .hcomp (SystemEq.trans firstCap nextCap) extent ?_
    intro leftRow leftMember rightRow rightMember
    let overlap := (chart ++ leftRow.1) ++ rightRow.1
    by_cases valid : Consistent (signed overlap)
    · have coveredPrefix : Covers overlap (chart ++ leftRow.1) := BoundSides.covers_append_left _ _
      have onChart := coveredPrefix.trans (BoundSides.covers_append_left chart leftRow.1)
      have leftVisible := coveredPrefix.trans (BoundSides.covers_append_right chart leftRow.1)
      obtain ⟨bridge, belongs, visible⟩ :=
        ((sameExtent_iff_profiles chart _ _).mp firstExtent overlap valid onChart).mp
          ⟨leftRow, leftMember, leftVisible⟩
      have firstCovered := coversBoth coveredPrefix visible
      have nextCovered := coversBoth (coversBoth onChart visible) (BoundSides.covers_append_right _ rightRow.1)
      exact SystemEq.trans ((firstSides leftRow leftMember bridge belongs).refine firstCovered.lift)
        ((nextSides bridge belongs rightRow rightMember).refine nextCovered.lift)
    · exact .empty (fun lifted => valid (liftConsistency _ lifted))
termination_by left.height
decreasing_by
  · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
  · exact line_lt_box leftMember

/-- Typed system equations include the executable extensional
    congruence and the genuine full-side computation. -/
inductive SystemEquation {d : Nat} (chart : Profile d) : Expr d → Expr d → Prop
  | extensional : SystemTyped left → SystemTyped right → SystemEq chart left right →
      SystemEquation chart left right
  | full (typed : SystemTyped (.hcomp cap rows)) {wall : Profile d × Expr (d+1)}
      (member : wall ∈ rows.entries) (active : Covers chart wall.1) :
      SystemEquation chart (.hcomp cap rows) (wall.2.endpoint true)
  | symm : SystemEquation chart left right → SystemEquation chart right left
  | trans : SystemEquation chart first middle → SystemEquation chart middle last → SystemEquation chart first last

theorem checkSystemEq_sound (chart : Profile d) {left right : Expr d}
    (leftTyped : SystemTyped left) (rightTyped : SystemTyped right)
    (accepted : checkSystemEq chart left right = true) : SystemEquation chart left right :=
  .extensional leftTyped rightTyped ((checkSystemEq_iff chart left right).mp accepted)

theorem SystemEquation.reindex {source : Profile d} {left right : Expr d}
    (same : SystemEquation source left right) (sub : CubeSub d e) {target : Profile e}
    (forced : ChartImage sub source target) : SystemEquation target (left.reindex sub) (right.reindex sub) := by
  induction same with
  | extensional left right proof =>
    exact .extensional (systemTyped_reindex _ left sub) (systemTyped_reindex _ right sub) (proof.reindex sub forced)
  | @full cap rows typed wall member active =>
    obtain ⟨face, hit, nowActive⟩ := BoundSides.pullCube_restrict sub active forced
    have carried : (face, wall.2.reindex sub.lift) ∈ (rows.reindex sub).entries :=
      pullRow.mpr ⟨wall, member, face, hit, rfl⟩
    rw [← Expr.endpoint_reindex]
    exact .full (systemTyped_reindex _ typed sub) carried nowActive
  | symm _ ih => exact ih.symm
  | trans _ _ firstIH nextIH => exact firstIH.trans nextIH

/-- Two simultaneously forced rows have extensionally equal upper
    endpoints, because their *whole* lines compare on the common chart. -/
theorem systemEq_upper_of_active {chart : Profile d} {cap : Expr d} {rows : Rows d}
    (valid : SystemTyped (.hcomp cap rows)) {left right : Profile d × Expr (d+1)}
    (leftIn : left ∈ rows.entries) (rightIn : right ∈ rows.entries)
    (leftActive : Covers chart left.1) (rightActive : Covers chart right.1) :
    SystemEq chart (left.2.endpoint true) (right.2.endpoint true) := by
  have lines := (systemTyped_hcomp_iff cap rows).mp valid |>.2 left leftIn right rightIn
  let sub : CubeSub (d+1) d := CubeSub.close true
  have projected : ChartImage sub (liftProfile (left.1 ++ right.1)) chart := by
    change ∃ pulled ∈ pullCube (CubeSub.close true) (liftProfile (left.1 ++ right.1)), Covers chart pulled
    rw [← CubeSub.close_fromBasic, BoundSides.pullCube_basic, BoundSides.pull_close_liftProfile]
    exact ⟨left.1 ++ right.1, by simp, fun x member => by
      rcases List.mem_append.mp member with h | h
      · exact leftActive _ h
      · exact rightActive _ h⟩
  exact lines.reindex sub projected

structure SystemObservation (chart : Profile d) (term : Expr d) where
  result : Expr d
  typed : SystemTyped result
  sound : SystemEquation chart term result

def observeSystem (chart : Profile d) (term : Expr d) (valid : SystemTyped term) :
    SystemObservation chart term :=
  match term with
  | .atom atom =>
    ⟨.atom (atom.observe chart), systemTyped_atom _, .extensional valid (systemTyped_atom _)
      (.atom (atom.observe_sound chart))⟩
  | .hcomp cap rows =>
    match picked : rows.entries.find? (fun row => BoundSides.coversB chart row.1) with
    | none => ⟨.hcomp cap rows, valid, .extensional valid valid (systemEq_refl chart _ valid)⟩
    | some row =>
      have member := List.mem_of_find?_eq_some picked
      have active := (BoundSides.coversB_iff _ _).mp
        (List.find?_some (p := fun entry : Profile d × Expr (d+1) => BoundSides.coversB chart entry.1) picked)
      have upperTyped := ((systemTyped_hcomp_iff cap rows).mp valid).1.2 row member |>.1.2.2
      let upper := observeSystem chart (row.2.endpoint true) upperTyped
      ⟨upper.result, upper.typed, (.full valid member active : SystemEquation _ _ _).trans upper.sound⟩
termination_by term.height
decreasing_by exact endpoint_lt_box member true

def checkObserveSystem (chart : Profile d) (term : Expr d) : Option (SystemObservation chart term) :=
  if accepted : checkSystemTyped term = true then some (observeSystem chart term accepted) else none

theorem observeSystem_reindex (term : Expr d) (valid : SystemTyped term) {source : Profile d}
    (sub : CubeSub d e) {target : Profile e} (forced : ChartImage sub source target) :
    SystemEquation target ((observeSystem source term valid).result.reindex sub)
      (observeSystem target (term.reindex sub) (systemTyped_reindex term valid sub)).result :=
  (((observeSystem source term valid).sound).reindex sub forced).symm.trans
    (observeSystem target (term.reindex sub) (systemTyped_reindex term valid sub)).sound

namespace Examples

private def moving : Expr 3 :=
  .hcomp (.atom (.loop (.join (.literal 0 true) (.literal 1 true)))) .empty

private def stationary : Expr 3 := .hcomp (.atom .base) .empty
private def lower : Expr 2 := .hcomp (.atom .base) .empty

private def broad : Expr 2 := .hcomp lower (.cons [(0, true)] moving .empty)
private def withRedundancy : Expr 2 :=
  .hcomp lower (.cons [(0, true), (1, false)] stationary (.cons [(0, true)] stationary .empty))

#guard !(checkStructural [] broad withRedundancy)
#guard checkSystemEq [] broad withRedundancy

private def reordered : Expr 2 :=
  .hcomp lower (.cons [(0, true)] stationary (.cons [(0, true), (1, false)] stationary .empty))

#guard checkSystemEq [] withRedundancy reordered
#guard !(checkStructural [] withRedundancy reordered)

private def endpointRows : Expr 2 :=
  .hcomp lower (.cons [(0, true), (1, false)] stationary (.cons [(0, true), (1, true)] stationary .empty))

-- The unassigned cube does not validate an excluded-middle split.
#guard !(checkSystemEq [] broad endpointRows)
#guard checkSystemEq [(1, true)] broad endpointRows

private def checkedNested : Expr 2 :=
  .hcomp broad (.cons [(1, true)] (endpointRows.reindex CubeSub.weaken) .empty)

#guard !(checkStructuralTyped checkedNested)
#guard checkSystemTyped checkedNested

private def splitSigned : CubeSub 2 3 :=
  Fin.cases (.join (.literal 0 true) (.literal 2 false)) (fun _ => .literal 1 false)

#guard checkSystemTyped (checkedNested.reindex splitSigned)
#guard checkSystemEq [(1, false)] (broad.reindex splitSigned) (endpointRows.reindex splitSigned)

private def observes (chart : Profile d) (term expected : Expr d) : Bool :=
  match checkObserveSystem chart term with
  | none => false
  | some observation => checkSystemEq chart observation.result expected

#guard observes [(1, true)] checkedNested endpointRows
#guard observes [(1, false)] (checkedNested.reindex splitSigned) (endpointRows.reindex splitSigned)

private def loopSide : Expr 2 :=
  .hcomp (.atom .base) (.cons [] (.atom (.loop (.literal 0 true))) .empty)

private def baseSide : Expr 2 :=
  .hcomp (.atom .base) (.cons [] (.atom .base) .empty)

-- Equal endpoints do not justify dropping the actual open side.
#guard checkSystemTyped loopSide && checkSystemTyped baseSide
#guard !(checkSystemEq [] loopSide baseSide)

end Examples

end NatCubical.DependentVectors.RecursiveCircle
