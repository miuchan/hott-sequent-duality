import CubicalRecursiveCircleHereditarySystemComparison

namespace NatCubical.DependentVectors.RecursiveCircle

open BoundSides (Covers CubeSub Profile liftProfile signed)
open CCHMGeometry (Consistent consistentB consistentB_iff)
open SimpleFunctions (ReductionPath)

theorem HereditaryPath.weight_le {chart : Profile d} {left right : Expr d} (path : HereditaryPath chart left right) :
    right.contextWeight ≤ left.contextWeight := by
  induction path with
  | refl => exact Nat.le_refl _
  | more step _ tail => exact Nat.le_trans tail (Nat.le_of_lt step.decreases)

private theorem normalWeight_le (chart : Profile d) (value : Expr d) :
    (hereditaryNormalForm chart value).contextWeight ≤ value.contextWeight :=
  (hereditaryNormalForm_spec chart value).1.weight_le

private theorem capWeight_lt (cap : Expr d) (rows : Rows d) :
    cap.contextWeight < (Expr.hcomp cap rows).contextWeight :=
  Nat.lt_succ_of_le (Nat.le_add_right _ _)

private theorem sideWeight_lt {cap : Expr d} {rows : Rows d} (row : Profile d × Expr (d+1))
    (member : row ∈ rows.entries) : row.2.contextWeight < (Expr.hcomp cap rows).contextWeight :=
  Nat.lt_succ_of_le (Nat.le_trans (rows.line_weight row member) (Nat.le_add_left _ _))

private theorem leftScope (chart left right : Profile d) :
    Covers ((chart ++ left) ++ right) (chart ++ left) :=
  BoundSides.covers_append_left _ _

private theorem rightScope (chart left right : Profile d) :
    Covers ((chart ++ left) ++ right) (chart ++ right) := by
  intro literal member
  rcases List.mem_append.mp member with old | edge
  · exact ((BoundSides.covers_append_left (chart ++ left) right).trans
      (BoundSides.covers_append_left chart left)) literal old
  · exact BoundSides.covers_append_right (chart ++ left) right literal edge

/-- Normalize again at every comparison scope, in particular at the
    cross intersections of actual moving sides. -/
def checkScopedNormalEq (chart : Profile d) (left right : Expr d) : Bool :=
  if consistentB (signed chart) then
    match _leftHead : hereditaryNormalForm chart left, hereditaryNormalForm chart right with
    | .atom a, .atom b => checkCircleAtomEq chart a b
    | .hcomp a aRows, .hcomp b bRows =>
      (checkScopedNormalEq chart a b && checkSameExtent chart aRows bRows) &&
        aRows.entries.attach.all (fun one => bRows.entries.all (fun two =>
          checkScopedNormalEq (liftProfile ((chart ++ one.val.1) ++ two.1)) one.val.2 two.2))
    | _, _ => false
  else true
termination_by left.contextWeight
decreasing_by
  · exact Nat.lt_of_lt_of_le (capWeight_lt a aRows) (_leftHead ▸ normalWeight_le chart left)
  · exact Nat.lt_of_lt_of_le (sideWeight_lt (cap := a) one.val one.property) (_leftHead ▸ normalWeight_le chart left)

private theorem atomHereditary {chart : Profile d} {left right : CircleAtom d} (same : CircleAtomEq chart left right) :
    HereditaryEquation chart (.atom left) (.atom right) :=
  .original (.root (.extensional (systemTyped_atom _) (systemTyped_atom _) (.atom same)))

/-- Successful recursive comparison gives an actual equation of the
    hereditary calculus, including when normalization activates an overlap. -/
theorem checkScopedNormalEq_sound {chart : Profile d} {left right : Expr d}
    (leftTyped : HereditaryTyped chart left) (rightTyped : HereditaryTyped chart right)
    (checked : checkScopedNormalEq chart left right = true) : HereditaryEquation chart left right := by
  rw [checkScopedNormalEq.eq_def] at checked
  cases consistent : consistentB (signed chart) with
  | false =>
    exact .empty (fun valid => Bool.noConfusion (consistent.symm.trans ((consistentB_iff _).mpr valid))) leftTyped rightTyped
  | true =>
    rw [ite_eq_left (by exact consistent)] at checked
    have a := hereditaryNormalForm_typed leftTyped
    have b := hereditaryNormalForm_typed rightTyped
    refine a.2.trans (?_ : HereditaryEquation chart (hereditaryNormalForm chart left) right)
    refine HereditaryEquation.trans ?_ b.2.symm
    split at checked
    · rename_i atomA atomB aResult bResult
      rw [aResult, bResult]
      exact atomHereditary ((checkCircleAtomEq_iff _ _ _).mp checked)
    · rename_i capA rowsA capB rowsB aResult bResult
      have aTyped := aResult ▸ a.1
      have bTyped := bResult ▸ b.1
      rw [aResult, bResult]
      simp only [Bool.and_eq_true, checkSameExtent_iff, List.all_eq_true, List.mem_attach, true_implies] at checked
      have aCapTyped : HereditaryTyped chart capA := by cases aTyped with | hcomp typed _ _ _ => exact typed
      have bCapTyped : HereditaryTyped chart capB := by cases bTyped with | hcomp typed _ _ _ => exact typed
      have aLines : HereditaryLines chart rowsA := by cases aTyped with | hcomp _ lines _ _ => exact lines
      have bLines : HereditaryLines chart rowsB := by cases bTyped with | hcomp _ lines _ _ => exact lines
      have _dropCap : capA.contextWeight < left.contextWeight :=
        Nat.lt_of_lt_of_le (capWeight_lt capA rowsA) (aResult ▸ normalWeight_le chart left)
      refine .extensional aTyped bTyped (checkScopedNormalEq_sound aCapTyped bCapTyped checked.1.1) checked.1.2 ?_
      intro one aMember two bMember
      have _dropSide : one.2.contextWeight < left.contextWeight :=
        Nat.lt_of_lt_of_le (sideWeight_lt (cap := capA) one aMember) (aResult ▸ normalWeight_le chart left)
      exact checkScopedNormalEq_sound
        ((aLines one aMember).refine (leftScope chart one.1 two.1).lift)
        ((bLines two bMember).refine (rightScope chart one.1 two.1).lift)
        (checked.2 ⟨one, aMember⟩ two bMember)
    · contradiction
termination_by left.contextWeight
decreasing_by
  · exact _dropCap
  · exact _dropSide

theorem normalized_of_normal {chart : Profile d} {term : Expr d} (done : HereditaryNormal chart term) :
    hereditaryNormalForm chart term = term :=
  ((hereditaryNormalForm_spec chart term).1.eq_of_normal done).symm

theorem checkScopedNormalEq_normalize (chart : Profile d) (left right : Expr d) :
    checkScopedNormalEq chart (hereditaryNormalForm chart left) (hereditaryNormalForm chart right) =
      checkScopedNormalEq chart left right := by
  rw [checkScopedNormalEq.eq_def chart (hereditaryNormalForm chart left) (hereditaryNormalForm chart right),
    checkScopedNormalEq.eq_def chart left right]
  rw [normalized_of_normal (hereditaryNormalForm_spec chart left).2,
    normalized_of_normal (hereditaryNormalForm_spec chart right).2]

private theorem checkScopedNormalEq_inconsistent {chart : Profile d} (bad : ¬ Consistent (signed chart))
    (left right : Expr d) : checkScopedNormalEq chart left right = true := by
  rw [checkScopedNormalEq.eq_def]
  cases test : consistentB (signed chart) with
  | false => rfl
  | true => exact (bad ((consistentB_iff _).mp test)).elim

private theorem normalHasNoFull {chart : Profile d} {cap : Expr d} {rows : Rows d}
    (normal : HereditaryNormal chart (.hcomp cap rows)) : ¬ hasGuard rows chart := by
  rintro ⟨row, member, active⟩
  exact normal _ (.full member active)

private theorem rowTraces_faces {chart : Profile d} {left right : Rows d} (path : RowTraces chart left right) :
    left.entries.map Prod.fst = right.entries.map Prod.fst :=
  match path with
  | .empty => rfl
  | .cons face _ rest => by simp only [Rows.entries, List.map_cons, rowTraces_faces rest]
termination_by structural path

private theorem hasGuard_by_faces {chart : Profile d} {left right : Rows d}
    (same : left.entries.map Prod.fst = right.entries.map Prod.fst) :
    hasGuard left chart ↔ hasGuard right chart := by
  have nameGuard (rows : Rows d) : hasGuard rows chart ↔
      ∃ face ∈ rows.entries.map Prod.fst, Covers chart face := by
    constructor
    · rintro ⟨row, member, visible⟩
      exact ⟨row.1, List.mem_map_of_mem member, visible⟩
    · rintro ⟨face, belongs, visible⟩
      obtain ⟨row, member, rfl⟩ := List.mem_map.mp belongs
      exact ⟨row, member, visible⟩
  rw [nameGuard left, nameGuard right, same]

private theorem rowTraces_sameExtent {chart : Profile d} {left right : Rows d}
    (path : RowTraces chart left right) : SameExtent chart left right :=
  (sameExtent_iff_profiles chart _ _).mpr (fun _ _ _ => hasGuard_by_faces (rowTraces_faces path))

private theorem extentTrans {chart : Profile d} {a b c : Rows d}
    (one : SameExtent chart a b) (two : SameExtent chart b c) : SameExtent chart a c :=
  (sameExtent_iff_profiles chart _ _).mpr (fun test valid covered =>
    ((sameExtent_iff_profiles chart _ _).mp one test valid covered).trans
      ((sameExtent_iff_profiles chart _ _).mp two test valid covered))

private theorem traceEnabled {chart : Profile d} {cap result : Expr d} {rows : Rows d}
    (path : RawSyncPath chart (.hcomp cap rows) result) (normal : HereditaryNormal chart result)
    (active : hasGuard rows chart) :
    ∃ row ∈ rows.entries, Covers chart row.1 ∧ RawSyncPath chart (row.2.endpoint true) result := by
  rcases rawSyncPath_box_cases path with found | ⟨nextCap, nextRows, rfl, _, sides⟩
  · exact found
  · exact (normalHasNoFull normal ((hasGuard_by_faces (rowTraces_faces sides)).mp active)).elim

private theorem traceDormant {chart : Profile d} {cap result : Expr d} {rows : Rows d}
    (path : RawSyncPath chart (.hcomp cap rows) result) (dormant : ¬ hasGuard rows chart) :
    ∃ nextCap nextRows, result = .hcomp nextCap nextRows ∧
      RawSyncPath chart cap nextCap ∧ RowTraces chart rows nextRows := by
  rcases rawSyncPath_box_cases path with ⟨row, member, active, _⟩ | found
  · exact (dormant ⟨row, member, active⟩).elim
  · exact found

theorem atomTrace_compare {chart : Profile d} {first result : Expr d}
    (path : RawSyncPath chart first result) (value : CircleAtom d) (starts : first = .atom value) :
    ∃ atom, result = .atom atom ∧ CircleAtomEq chart value atom := by
  induction path generalizing value with
  | refl => exact ⟨value, starts, .refl _⟩
  | more move tail ih =>
    subst starts
    cases move with
    | keep => exact ih value rfl
    | contract step =>
      cases step with
      | atomic changed =>
        obtain ⟨atom, equal, rest⟩ := ih _ rfl
        exact ⟨atom, equal, (value.observe_sound chart).trans rest⟩

private theorem rawSyncPath_refine {chart scope : Profile d} {left right : Expr d}
    (path : RawSyncPath chart left right) (covered : Covers scope chart) :
    RawSyncPath scope left right := by
  simpa only [Expr.reindex_identity] using rawSyncPath_reindex path CubeSub.identity (imageIdentity covered)

/-- All branches from structurally equal strict sources agree under
    recursively scoped normalization. The descendants may be relative. -/
theorem checkScopedNormalEq_of_strict_traces {chart : Profile d}
    {first next left right : Expr d} (typedFirst : SystemTyped first) (typedNext : SystemTyped next)
    (same : SystemEq chart first next)
    (firstTrace : RawSyncPath chart first left) (nextTrace : RawSyncPath chart next right) :
    checkScopedNormalEq chart left right = true := by
  by_cases valid : Consistent (signed chart)
  · let leftRead := hereditaryNormalForm_spec chart left
    let rightRead := hereditaryNormalForm_spec chart right
    have leftPath := firstTrace.trans leftRead.1.toRawSync
    have rightPath := nextTrace.trans rightRead.1.toRawSync
    have leftNormal := leftRead.2
    have rightNormal := rightRead.2
    rw [← checkScopedNormalEq_normalize]
    cases same with
    | empty bad => exact (bad valid).elim
    | atom atomEq =>
      rename_i a b
      obtain ⟨aResult, aShape, aEq⟩ := atomTrace_compare leftPath a rfl
      obtain ⟨bResult, bShape, bEq⟩ := atomTrace_compare rightPath b rfl
      rw [aShape, bShape, checkScopedNormalEq.eq_def, ite_eq_left ((consistentB_iff _).mpr valid),
        normalized_of_normal (aShape ▸ leftNormal), normalized_of_normal (bShape ▸ rightNormal)]
      exact (checkCircleAtomEq_iff _ _ _).mpr (aEq.symm.trans (atomEq.trans bEq))
    | hcomp capEq extent sideEq =>
      rename_i aRows bRows a b
      let aData := (systemTyped_hcomp_iff a aRows).mp typedFirst
      let bData := (systemTyped_hcomp_iff b bRows).mp typedNext
      have domains := (sameExtent_iff_profiles chart _ _).mp extent chart valid (fun _ member => member)
      by_cases active : hasGuard aRows chart
      · obtain ⟨leftWall, leftIn, leftFull, leftTail⟩ := traceEnabled leftPath leftNormal active
        obtain ⟨rightWall, rightIn, rightFull, rightTail⟩ := traceEnabled rightPath rightNormal (domains.mp active)
        have upperEq := (SystemEq.hcomp capEq extent sideEq).cross_upper_of_active leftIn rightIn leftFull rightFull
        have _leftSmaller := endpoint_lt_box (cap := a) leftIn true
        have _rightSmaller := endpoint_lt_box (cap := b) rightIn true
        exact checkScopedNormalEq_of_strict_traces (aData.1.2 leftWall leftIn).1.2.2
          (bData.1.2 rightWall rightIn).1.2.2 upperEq leftTail rightTail
      · obtain ⟨leftCap, leftRows, leftShape, leftCapPath, leftLinePaths⟩ := traceDormant leftPath active
        obtain ⟨rightCap, rightRows, rightShape, rightCapPath, rightLinePaths⟩ :=
          traceDormant rightPath (fun enabled => active (domains.mpr enabled))
        rw [leftShape, rightShape, checkScopedNormalEq.eq_def, ite_eq_left ((consistentB_iff _).mpr valid),
          normalized_of_normal (leftShape ▸ leftNormal), normalized_of_normal (rightShape ▸ rightNormal)]
        simp only [Bool.and_eq_true, checkSameExtent_iff, List.all_eq_true, List.mem_attach, true_implies]
        have _leftSmaller : a.height < (.hcomp a aRows : Expr d).height :=
          Nat.lt_succ_of_le (Nat.le_max_left _ _)
        have _rightSmaller : b.height < (.hcomp b bRows : Expr d).height :=
          Nat.lt_succ_of_le (Nat.le_max_left _ _)
        refine ⟨⟨checkScopedNormalEq_of_strict_traces aData.1.1 bData.1.1 capEq leftCapPath rightCapPath,
          extentTrans (rowTraces_sameExtent leftLinePaths).symm
            (extentTrans extent (rowTraces_sameExtent rightLinePaths))⟩, ?_⟩
        intro one two visible
        obtain ⟨oldLeft, oldLeftIn, oldLeftPath⟩ := leftLinePaths.originalLine one.val one.property
        obtain ⟨oldRight, oldRightIn, oldRightPath⟩ := rightLinePaths.originalLine two visible
        have _leftSmaller := line_lt_box (cap := a) oldLeftIn
        have _rightSmaller := line_lt_box (cap := b) oldRightIn
        exact checkScopedNormalEq_of_strict_traces (aData.1.2 _ oldLeftIn).1.1 (bData.1.2 _ oldRightIn).1.1
          (sideEq _ oldLeftIn _ oldRightIn)
          (rawSyncPath_refine oldLeftPath (leftScope chart one.val.1 two.1).lift)
          (rawSyncPath_refine oldRightPath (rightScope chart one.val.1 two.1).lift)
  · exact checkScopedNormalEq_inconsistent valid left right
termination_by first.height + next.height
decreasing_by
  all_goals
    subst_vars
    exact Nat.add_lt_add_of_lt_of_le _leftSmaller (Nat.le_of_lt _rightSmaller)

/-- Every two directed branches of a strictly typed recursive circle
    source pass the same recursive common-scope comparison. -/
theorem hereditary_branches_checkScoped {chart : Profile d} {source left right : Expr d}
    (typed : SystemTyped source) (first : HereditaryPath chart source left) (next : HereditaryPath chart source right) :
    checkScopedNormalEq chart left right = true :=
  checkScopedNormalEq_of_strict_traces typed typed (systemEq_refl chart source typed) first.toRawSync next.toRawSync

/-- The same comparison holds on the actual named pullbacks of both
    branches, even if further steps become available there. -/
theorem checkScopedNormalEq_of_strict_traces_reindex {chart : Profile d} {scope : Profile e}
    {first next left right : Expr d} (typedFirst : SystemTyped first) (typedNext : SystemTyped next)
    (same : SystemEq chart first next)
    (firstTrace : RawSyncPath chart first left) (nextTrace : RawSyncPath chart next right)
    (sub : CubeSub d e) (forced : SimpleFunctions.ChartImage sub chart scope) :
    checkScopedNormalEq scope (left.reindex sub) (right.reindex sub) = true :=
  checkScopedNormalEq_of_strict_traces (systemTyped_reindex _ typedFirst sub) (systemTyped_reindex _ typedNext sub)
    (same.reindex sub forced) (rawSyncPath_reindex firstTrace sub forced) (rawSyncPath_reindex nextTrace sub forced)

/-- The observation of a normal residual box records the cap and one
    side value at each consistent refining partial assignment. The
    coordinate indexing is independent of the written row order. -/
inductive ScopedCircleCode where
  | inconsistent
  | atom (d : Nat) (value : CircleAtom d)
  | box (cap : ScopedCircleCode) (sides : List (Option ScopedCircleCode))

def partialProfiles : (d : Nat) → List (Profile d)
  | 0 => [[]]
  | d+1 =>
    let rest := (partialProfiles d).map liftProfile
    rest ++ rest.map ((0, false) :: ·) ++ rest.map ((0, true) :: ·)

def firstActive (scope : Profile d) (rows : Rows d) :
    Option { row : Profile d × Expr (d+1) // row ∈ rows.entries } :=
  rows.entries.attach.find? (fun row => BoundSides.coversB scope row.val.1)

theorem firstActive_covers {scope : Profile d} {rows : Rows d}
    {row : { entry : Profile d × Expr (d+1) // entry ∈ rows.entries }}
    (got : firstActive scope rows = some row) : Covers scope row.val.1 :=
  (BoundSides.coversB_iff _ _).mp (List.find?_some
    (p := fun (entry : { row : Profile d × Expr (d+1) // row ∈ rows.entries }) =>
      BoundSides.coversB scope entry.val.1) got)

theorem firstActive_none {scope : Profile d} {rows : Rows d} (none : firstActive scope rows = Option.none) :
    ¬ hasGuard rows scope := by
  rintro ⟨row, member, active⟩
  have found := (List.find?_eq_none.mp none) ⟨row, member⟩ (List.mem_attach _ _)
  have visible := (BoundSides.coversB_iff _ _).mpr active
  rw [visible] at found
  contradiction

/-- A canonical finite observation code. Finer charts can enable
    computation in a normalized side line, so each coordinate recurses
    by normalizing at its own lifted scope. -/
def scopedCircleCode (chart : Profile d) (term : Expr d) : ScopedCircleCode :=
  if consistentB (signed chart) then
    match _head : hereditaryNormalForm chart term with
    | .atom value => .atom d (value.observe chart)
    | .hcomp cap rows =>
      .box (scopedCircleCode chart cap) ((partialProfiles d).map (fun extension =>
        let scope := chart ++ extension
        if consistentB (signed scope) then
          match firstActive scope rows with
          | none => none
          | some entry => some (scopedCircleCode (liftProfile scope) entry.val.2)
        else none))
  else .inconsistent
termination_by term.contextWeight
decreasing_by
  · exact Nat.lt_of_lt_of_le (capWeight_lt cap rows) (_head ▸ normalWeight_le chart term)
  · exact Nat.lt_of_lt_of_le (sideWeight_lt (cap := cap) entry.val entry.property) (_head ▸ normalWeight_le chart term)

theorem scopedCircleCode_normalize (chart : Profile d) (term : Expr d) :
    scopedCircleCode chart (hereditaryNormalForm chart term) = scopedCircleCode chart term := by
  rw [scopedCircleCode.eq_def chart (hereditaryNormalForm chart term), scopedCircleCode.eq_def chart term,
    normalized_of_normal (hereditaryNormalForm_spec chart term).2]

theorem scopedCircleCode_inconsistent {chart : Profile d} (bad : ¬ Consistent (signed chart))
    (term : Expr d) : scopedCircleCode chart term = .inconsistent := by
  rw [scopedCircleCode.eq_def]
  cases test : consistentB (signed chart) with
  | false => rfl
  | true => exact (bad ((consistentB_iff _).mp test)).elim

private theorem coversUnion {scope a b : Profile d} (first : Covers scope a) (next : Covers scope b) :
    Covers scope (a ++ b) := by
  intro literal member
  exact (List.mem_append.mp member).elim (first literal) (next literal)

/-- The finite observation code is literally independent of all
    reduction choices from the original strict presentations. -/
theorem scopedCircleCode_of_strict_traces {chart : Profile d} {first next left right : Expr d}
    (typedFirst : SystemTyped first) (typedNext : SystemTyped next) (same : SystemEq chart first next)
    (firstTrace : RawSyncPath chart first left) (nextTrace : RawSyncPath chart next right) :
    scopedCircleCode chart left = scopedCircleCode chart right := by
  by_cases valid : Consistent (signed chart)
  · let leftRead := hereditaryNormalForm_spec chart left
    let rightRead := hereditaryNormalForm_spec chart right
    have leftPath := firstTrace.trans leftRead.1.toRawSync
    have rightPath := nextTrace.trans rightRead.1.toRawSync
    have leftNormal := leftRead.2
    have rightNormal := rightRead.2
    rw [← scopedCircleCode_normalize chart left, ← scopedCircleCode_normalize chart right]
    cases same with
    | empty bad => exact (bad valid).elim
    | atom atomEq =>
      rename_i a b
      obtain ⟨aResult, aShape, aEq⟩ := atomTrace_compare leftPath a rfl
      obtain ⟨bResult, bShape, bEq⟩ := atomTrace_compare rightPath b rfl
      rw [aShape, bShape, scopedCircleCode.eq_def chart (.atom aResult), scopedCircleCode.eq_def chart (.atom bResult),
        ite_eq_left ((consistentB_iff _).mpr valid), ite_eq_left ((consistentB_iff _).mpr valid),
        normalized_of_normal (aShape ▸ leftNormal), normalized_of_normal (bShape ▸ rightNormal)]
      exact congrArg (ScopedCircleCode.atom d) (aEq.symm.trans (atomEq.trans bEq)).observe_eq
    | hcomp capEq extent sideEq =>
      rename_i aRows bRows a b
      let aData := (systemTyped_hcomp_iff a aRows).mp typedFirst
      let bData := (systemTyped_hcomp_iff b bRows).mp typedNext
      have domains := (sameExtent_iff_profiles chart _ _).mp extent chart valid (fun _ member => member)
      by_cases active : hasGuard aRows chart
      · obtain ⟨leftWall, leftIn, leftFull, leftTail⟩ := traceEnabled leftPath leftNormal active
        obtain ⟨rightWall, rightIn, rightFull, rightTail⟩ := traceEnabled rightPath rightNormal (domains.mp active)
        have _leftSmaller := endpoint_lt_box (cap := a) leftIn true
        have _rightSmaller := endpoint_lt_box (cap := b) rightIn true
        exact scopedCircleCode_of_strict_traces (aData.1.2 leftWall leftIn).1.2.2
          (bData.1.2 rightWall rightIn).1.2.2
          ((SystemEq.hcomp capEq extent sideEq).cross_upper_of_active leftIn rightIn leftFull rightFull) leftTail rightTail
      · obtain ⟨leftCap, leftRows, leftShape, leftCapPath, leftLinePaths⟩ := traceDormant leftPath active
        obtain ⟨rightCap, rightRows, rightShape, rightCapPath, rightLinePaths⟩ :=
          traceDormant rightPath (fun enabled => active (domains.mpr enabled))
        have _leftSmaller : a.height < (.hcomp a aRows : Expr d).height := Nat.lt_succ_of_le (Nat.le_max_left _ _)
        have _rightSmaller : b.height < (.hcomp b bRows : Expr d).height := Nat.lt_succ_of_le (Nat.le_max_left _ _)
        have capComparison := scopedCircleCode_of_strict_traces aData.1.1 bData.1.1 capEq leftCapPath rightCapPath
        have sameExtent := extentTrans (rowTraces_sameExtent leftLinePaths).symm
          (extentTrans extent (rowTraces_sameExtent rightLinePaths))
        rw [leftShape, rightShape, scopedCircleCode.eq_def chart (.hcomp leftCap leftRows),
          scopedCircleCode.eq_def chart (.hcomp rightCap rightRows),
          ite_eq_left ((consistentB_iff _).mpr valid), ite_eq_left ((consistentB_iff _).mpr valid),
          normalized_of_normal (leftShape ▸ leftNormal), normalized_of_normal (rightShape ▸ rightNormal)]
        change ScopedCircleCode.box (scopedCircleCode chart leftCap) _ =
          ScopedCircleCode.box (scopedCircleCode chart rightCap) _
        rw [capComparison]
        apply congrArg (ScopedCircleCode.box (scopedCircleCode chart rightCap))
        apply congrArg (fun encode : Profile d → Option ScopedCircleCode => (partialProfiles d).map encode)
        funext bounds
        let scope := chart ++ bounds
        by_cases visible : consistentB (signed scope) = true
        · change (if consistentB (signed scope) then _ else none) = (if consistentB (signed scope) then _ else none)
          rw [ite_eq_left visible, ite_eq_left visible]
          have onChart := BoundSides.covers_append_left chart bounds
          have commonDomain := (sameExtent_iff_profiles chart _ _).mp sameExtent scope
            ((consistentB_iff _).mp visible) onChart
          cases lo : firstActive scope leftRows <;> cases hi : firstActive scope rightRows
          · rfl
          · rename_i second
            exact (firstActive_none lo (commonDomain.mpr ⟨second.val, second.property, firstActive_covers hi⟩)).elim
          · rename_i first
            exact (firstActive_none hi (commonDomain.mp ⟨first.val, first.property, firstActive_covers lo⟩)).elim
          · rename_i first second
            apply congrArg some
            obtain ⟨oldLeft, inLeft, firstSide⟩ := leftLinePaths.originalLine first.val first.property
            obtain ⟨oldRight, inRight, nextSide⟩ := rightLinePaths.originalLine second.val second.property
            have withLeft := coversUnion onChart (firstActive_covers lo)
            have withRight := coversUnion onChart (firstActive_covers hi)
            have overlap := coversUnion withLeft (firstActive_covers hi)
            have _leftSmaller := line_lt_box (cap := a) inLeft
            have _rightSmaller := line_lt_box (cap := b) inRight
            exact scopedCircleCode_of_strict_traces (aData.1.2 _ inLeft).1.1 (bData.1.2 _ inRight).1.1
              ((sideEq _ inLeft _ inRight).refine overlap.lift)
              (rawSyncPath_refine firstSide withLeft.lift) (rawSyncPath_refine nextSide withRight.lift)
        · change (if consistentB (signed scope) then _ else none) = (if consistentB (signed scope) then _ else none)
          rw [ite_eq_right visible, ite_eq_right visible]
  · exact (scopedCircleCode_inconsistent valid left).trans (scopedCircleCode_inconsistent valid right).symm
termination_by first.height + next.height
decreasing_by
  all_goals
    subst_vars
    exact Nat.add_lt_add_of_lt_of_le _leftSmaller (Nat.le_of_lt _rightSmaller)

theorem hereditary_branches_same_code {chart : Profile d} {source left right : Expr d}
    (typed : SystemTyped source) (first : HereditaryPath chart source left) (next : HereditaryPath chart source right) :
    scopedCircleCode chart left = scopedCircleCode chart right :=
  scopedCircleCode_of_strict_traces typed typed (systemEq_refl chart source typed) first.toRawSync next.toRawSync

private def olderProfile (profile : Profile (d+1)) : Profile d :=
  profile.filterMap (fun entry => Fin.cases none (fun old => some (old, entry.2)) entry.1)

private theorem inOlderProfile (profile : Profile (d+1)) (name : Fin d) (side : Bool) :
    (name, side) ∈ olderProfile profile ↔ (name.succ, side) ∈ profile := by
  unfold olderProfile
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨old, sign⟩, member, found⟩
    cases old using Fin.cases with
    | zero => cases found
    | succ previous =>
      change some (previous, sign) = some (name, side) at found
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj found)
      exact member
  · exact fun member => ⟨(name.succ, side), member, rfl⟩

private theorem olderConsistent {profile : Profile (d+1)} (valid : Consistent (signed profile)) :
    Consistent (signed (olderProfile profile)) := by
  intro literal has opposite
  obtain ⟨before, here, atLiteral⟩ := List.mem_map.mp has
  obtain ⟨after, there, atOpposite⟩ := List.mem_map.mp opposite
  apply valid (literal.1 + 1, literal.2)
  · exact List.mem_map.mpr ⟨(before.1.succ, before.2), (inOlderProfile _ _ _).mp here,
      congrArg (fun pair : CCHMGeometry.Literal => (pair.1 + 1, pair.2)) atLiteral⟩
  · exact List.mem_map.mpr ⟨(after.1.succ, after.2), (inOlderProfile _ _ _).mp there,
      congrArg (fun pair : CCHMGeometry.Literal => (pair.1 + 1, pair.2)) atOpposite⟩

private theorem inLiftedProfile (profile : Profile d) (name : Fin d) (side : Bool) :
    (name.succ, side) ∈ liftProfile profile ↔ (name, side) ∈ profile := by
  unfold liftProfile
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨old, sign⟩, member, equal⟩
    obtain ⟨names, rfl⟩ := Prod.mk.inj equal
    have nameEq : old = name := Fin.succ_inj.mp names
    subst old
    exact member
  · exact fun member => ⟨(name, side), member, rfl⟩

/-- The finite coordinate list represents every consistent partial
    chart up to the order and multiplicity of its literals. -/
theorem partialProfiles_complete (d : Nat) (profile : Profile d) (valid : Consistent (signed profile)) :
    ∃ canonical ∈ partialProfiles d, Covers profile canonical ∧ Covers canonical profile := by
  induction d with
  | zero =>
    have empty : profile = [] := by
      cases profile with
      | nil => rfl
      | cons head _ => exact Fin.elim0 head.1
    subst profile
    exact ⟨[], List.mem_cons_self, BoundSides.covers_empty _, BoundSides.covers_empty _⟩
  | succ d ih =>
    obtain ⟨older, olderMem, forward, backward⟩ := ih (olderProfile profile) (olderConsistent valid)
    let head : Profile (d+1) := if (0,false) ∈ profile then [(0,false)]
      else if (0,true) ∈ profile then [(0,true)] else []
    let canonical := head ++ liftProfile older
    have lifted : liftProfile older ∈ (partialProfiles d).map liftProfile :=
      List.mem_map.mpr ⟨older, olderMem, rfl⟩
    have canonicalMem : canonical ∈ partialProfiles (d+1) := by
      unfold canonical head partialProfiles
      by_cases low : (0,false) ∈ profile
      · rw [ite_eq_left low]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, lifted, rfl⟩))
      · rw [ite_eq_right low]
        by_cases high : (0,true) ∈ profile
        · rw [ite_eq_left high]
          exact List.mem_append_right _ (List.mem_map.mpr ⟨_, lifted, rfl⟩)
        · rw [ite_eq_right high]
          exact List.mem_append_left _ (List.mem_append_left _ lifted)
    have newest (side : Bool) : (0,side) ∈ head ↔ (0,side) ∈ profile := by
      unfold head
      by_cases low : (0,false) ∈ profile
      · have noHigh : (0,true) ∉ profile := by
          intro high
          exact valid (0,false) (List.mem_map_of_mem low) (List.mem_map_of_mem high)
        cases side <;> simp [low, noHigh]
      · by_cases high : (0,true) ∈ profile <;> cases side <;> simp [low, high]
    have oldNotHead (name : Fin d) (side : Bool) : (name.succ,side) ∉ head := by
      unfold head
      split <;> simp [Fin.succ_ne_zero]
    have newestNotLift (side : Bool) : (0,side) ∉ liftProfile older := by
      unfold liftProfile
      rintro found
      obtain ⟨item, _, equal⟩ := List.mem_map.mp found
      exact Fin.succ_ne_zero _ (congrArg Prod.fst equal)
    have allMembers (entry : Fin (d+1) × Bool) :
        entry ∈ canonical ↔ entry ∈ profile := by
      rcases entry with ⟨name, side⟩
      cases name using Fin.cases with
      | zero =>
        change (0,side) ∈ head ++ liftProfile older ↔ (0,side) ∈ profile
        rw [List.mem_append, or_iff_left (newestNotLift side)]
        exact newest side
      | succ name =>
        change (name.succ,side) ∈ head ++ liftProfile older ↔ _
        rw [List.mem_append, or_iff_right (oldNotHead name side), inLiftedProfile, ← inOlderProfile]
        exact ⟨forward _, backward _⟩
    exact ⟨canonical, canonicalMem, fun entry => (allMembers entry).mp, fun entry => (allMembers entry).mpr⟩

theorem scopedCircleCode_of_strict_traces_reindex {chart : Profile d} {scope : Profile e}
    {first next left right : Expr d} (typedFirst : SystemTyped first) (typedNext : SystemTyped next)
    (same : SystemEq chart first next) (firstTrace : RawSyncPath chart first left) (nextTrace : RawSyncPath chart next right)
    (sub : CubeSub d e) (forced : SimpleFunctions.ChartImage sub chart scope) :
    scopedCircleCode scope (left.reindex sub) = scopedCircleCode scope (right.reindex sub) :=
  scopedCircleCode_of_strict_traces (systemTyped_reindex _ typedFirst sub) (systemTyped_reindex _ typedNext sub)
    (same.reindex sub forced) (rawSyncPath_reindex firstTrace sub forced) (rawSyncPath_reindex nextTrace sub forced)

/-- The canonical code is invariant under the original system
    equations, including full-side computation and their transitive
    closure, on every actual restriction. -/
theorem SystemEquation.scopedCircleCode_reindex {chart : Profile d} {left right : Expr d}
    (equation : SystemEquation chart left right) (sub : CubeSub d e) {scope : Profile e}
    (forced : SimpleFunctions.ChartImage sub chart scope) :
    scopedCircleCode scope (left.reindex sub) = scopedCircleCode scope (right.reindex sub) := by
  induction equation with
  | extensional typedLeft typedRight rawEq =>
    exact scopedCircleCode_of_strict_traces_reindex typedLeft typedRight rawEq
      (.refl _) (.refl _) sub forced
  | @full cap rows typed wall member active =>
    let step : RawContextStep chart (.hcomp cap rows) (wall.2.endpoint true) := .full member active
    have along := rawSyncPath_reindex (.single (RawSync.contract step)) sub forced
    have checked := systemTyped_reindex _ typed sub
    exact scopedCircleCode_of_strict_traces checked checked (systemEq_refl scope _ checked) (.refl _) along
  | symm _ covered => exact covered.symm
  | trans _ _ covered next => exact covered.trans next

theorem SystemEquation.scopedCircleCode_eq {chart : Profile d} {left right : Expr d}
    (equation : SystemEquation chart left right) : scopedCircleCode chart left = scopedCircleCode chart right := by
  simpa only [Expr.reindex_identity] using equation.scopedCircleCode_reindex CubeSub.identity
    (imageIdentity (source := chart) (target := chart) (fun _ known => known))

/-- The side of the finite observation table at one actual chart. -/
def scopedSideCode (scope : Profile d) (rows : Rows d) : Option ScopedCircleCode :=
  if consistentB (signed scope) then
    match firstActive scope rows with
    | none => none
    | some row => some (scopedCircleCode (liftProfile scope) row.val.2)
  else .none

/-- The finite table of sides at the refining charts of the ambient chart. -/
def scopedSideTable (chart : Profile d) (rows : Rows d) : List (Option ScopedCircleCode) :=
  (partialProfiles d).map (fun bounds => scopedSideCode (chart ++ bounds) rows)

theorem scopedSideCode_of_inconsistent {scope : Profile d} {rows : Rows d}
    (invalid : ¬ Consistent (signed scope)) : scopedSideCode scope rows = none := by
  unfold scopedSideCode
  cases ready : consistentB (signed scope) with
  | false => rfl
  | true => exact (invalid ((consistentB_iff _).mp ready)).elim

theorem scopedSideCode_of_dormant {scope : Profile d} {rows : Rows d}
    (dormant : ¬ hasGuard rows scope) : scopedSideCode scope rows = none := by
  unfold scopedSideCode
  split
  · cases selected : firstActive scope rows with
    | none => rfl
    | some row => exact (dormant ⟨row.val, row.property, firstActive_covers selected⟩).elim
  · rfl

/-- On a strictly typed box, any actually active row gives the side
    coordinate, independently of which presentation row is selected. -/
theorem scopedSideCode_of_active {scope : Profile d} {cap : Expr d} {rows : Rows d}
    (valid : Consistent (signed scope)) (typed : SystemTyped (.hcomp cap rows))
    (row : Profile d × Expr (d+1)) (member : row ∈ rows.entries) (active : Covers scope row.1) :
    scopedSideCode scope rows = some (scopedCircleCode (liftProfile scope) row.2) := by
  unfold scopedSideCode
  rw [ite_eq_left ((consistentB_iff _).mpr valid)]
  cases selected : firstActive scope rows with
  | none => exact (firstActive_none selected ⟨row, member, active⟩).elim
  | some chosen =>
    apply congrArg some
    have old := (systemTyped_hcomp_iff cap rows).mp typed
    exact scopedCircleCode_of_strict_traces (old.1.2 chosen.val chosen.property).1.1 (old.1.2 row member).1.1
      ((old.2 chosen.val chosen.property row member).refine (coversUnion (firstActive_covers selected) active).lift)
      (.refl _) (.refl _)

theorem scopedCircleCode_full {chart : Profile d} {cap : Expr d} {rows : Rows d}
    (typed : SystemTyped (.hcomp cap rows)) {row : Profile d × Expr (d+1)}
    (member : row ∈ rows.entries) (active : Covers chart row.1) :
    scopedCircleCode chart (.hcomp cap rows) = scopedCircleCode chart (row.2.endpoint true) :=
  hereditary_branches_same_code typed (.refl _) (.single (.full member active))

/-- For a strictly typed dormant box, the canonical code can be read
    directly from the original cap and walls at their actual scopes. -/
theorem scopedCircleCode_dormant {chart : Profile d} {cap : Expr d} {rows : Rows d}
    (valid : Consistent (signed chart)) (typed : SystemTyped (.hcomp cap rows)) (inactive : ¬ hasGuard rows chart) :
    scopedCircleCode chart (.hcomp cap rows) =
      .box (scopedCircleCode chart cap) (scopedSideTable chart rows) := by
  let input := Expr.hcomp cap rows
  have normalized := hereditaryNormalForm_spec chart input
  obtain ⟨normalCap, normalRows, shape, capPath, sidePaths⟩ := traceDormant normalized.1.toRawSync inactive
  have isNormal := shape ▸ normalized.2
  have fields := (systemTyped_hcomp_iff cap rows).mp typed
  rw [← scopedCircleCode_normalize chart input, shape, scopedCircleCode.eq_def chart (.hcomp normalCap normalRows),
    ite_eq_left ((consistentB_iff _).mpr valid), normalized_of_normal isNormal]
  change ScopedCircleCode.box (scopedCircleCode chart normalCap) (scopedSideTable chart normalRows) =
    ScopedCircleCode.box (scopedCircleCode chart cap) (scopedSideTable chart rows)
  have capEq := scopedCircleCode_of_strict_traces fields.1.1 fields.1.1
    (systemEq_refl chart cap fields.1.1) capPath (.refl _)
  rw [capEq]
  apply congrArg (ScopedCircleCode.box (scopedCircleCode chart cap))
  unfold scopedSideTable
  apply congrArg (fun encode : Profile d → Option ScopedCircleCode => (partialProfiles d).map encode)
  funext bounds
  let scope := chart ++ bounds
  change scopedSideCode scope normalRows = scopedSideCode scope rows
  by_cases consistent : Consistent (signed scope)
  · have same := hasGuard_by_faces (chart := scope) (rowTraces_faces sidePaths)
    unfold scopedSideCode
    rw [ite_eq_left ((consistentB_iff _).mpr consistent), ite_eq_left ((consistentB_iff _).mpr consistent)]
    cases found : firstActive scope normalRows with
    | none =>
      have inactive : ¬ hasGuard rows scope := fun active => firstActive_none found (same.mp active)
      cases oldFound : firstActive scope rows with
      | none => rfl
      | some row => exact (inactive ⟨row.val, row.property, firstActive_covers oldFound⟩).elim
    | some row =>
      obtain ⟨before, beforeMem, path⟩ := sidePaths.originalLine row.val row.property
      have active := firstActive_covers found
      have onChart := BoundSides.covers_append_left chart bounds
      have inScope := coversUnion onChart active
      have original := scopedSideCode_of_active consistent typed (row.val.1, before) beforeMem active
      unfold scopedSideCode at original
      rw [ite_eq_left ((consistentB_iff _).mpr consistent)] at original
      rw [original]
      apply congrArg some
      have strict := (fields.1.2 _ beforeMem).1.1
      exact scopedCircleCode_of_strict_traces strict strict (systemEq_refl _ _ strict)
        (rawSyncPath_refine path inScope.lift) (.refl _)
  · exact (scopedSideCode_of_inconsistent consistent).trans (scopedSideCode_of_inconsistent consistent).symm

end NatCubical.DependentVectors.RecursiveCircle
