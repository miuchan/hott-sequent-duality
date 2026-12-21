import CubicalRecursiveCircleScopedConversion

namespace NatCubical.DependentVectors.RecursiveCircle

open BoundSides (Covers Profile liftProfile signed)
open CCHMGeometry (Consistent consistentB consistentB_iff)

private theorem coverUnion {scope first next : Profile d} (a : Covers scope first) (b : Covers scope next) :
    Covers scope (first ++ next) :=
  fun literal found => (List.mem_append.mp found).elim (a literal) (b literal)

/-- Write a box using the common finite list of scope coordinates.
    Each retained side is an actual unchanged source line. -/
def scopedRows (chart : Profile d) (rows : Rows d) : List (Profile d) → Rows d
  | [] => .empty
  | head :: tail =>
    let later := scopedRows chart rows tail
    let scope := chart ++ head
    if consistentB (signed scope) then
      match firstActive scope rows with
      | none => later
      | some chosen => .cons scope chosen.val.2 later
    else later

private theorem scopedRows_origin {chart : Profile d} {rows : Rows d} {bounds : List (Profile d)}
    {row : Profile d × Expr (d+1)} (present : row ∈ (scopedRows chart rows bounds).entries) :
    ∃ old ∈ rows.entries, Covers row.1 old.1 ∧ row.2 = old.2 := by
  induction bounds with
  | nil => exact nomatch present
  | cons head tail ih =>
    rw [scopedRows] at present
    split at present
    · split at present
      · exact ih present
      · rename_i selected found
        simp only [Rows.entries, List.mem_cons] at present
        rcases present with rfl | member
        · exact ⟨selected.val, selected.property, firstActive_covers found, rfl⟩
        · exact ih member
    · exact ih present

private theorem scopedRows_hasGuard {chart : Profile d} {rows : Rows d} {bounds : List (Profile d)}
    {profile : Profile d} (member : profile ∈ bounds)
    (valid : Consistent (signed (chart ++ profile))) (active : hasGuard rows (chart ++ profile)) :
    hasGuard (scopedRows chart rows bounds) (chart ++ profile) := by
  induction bounds with
  | nil => exact nomatch member
  | cons head tail ih =>
    simp only [List.mem_cons] at member
    rcases member with rfl | later
    · unfold scopedRows
      dsimp only
      rw [ite_eq_left ((consistentB_iff _).mpr valid)]
      cases pick : firstActive (chart ++ profile) rows with
      | none => exact (firstActive_none pick active).elim
      | some row => exact ⟨(chart ++ profile, row.val.2), List.mem_cons_self, fun _ known => known⟩
    · obtain ⟨old, known, covers⟩ := ih later
      unfold scopedRows
      dsimp only
      split
      · split
        · exact ⟨old, known, covers⟩
        · exact ⟨old, List.mem_cons_of_mem _ known, covers⟩
      · exact ⟨old, known, covers⟩

private theorem scopedRows_covered (chart : Profile d) (rows : Rows d) :
    SameExtent chart rows (scopedRows chart rows (partialProfiles d)) := by
  constructor
  · intro row member valid
    obtain ⟨bounds, included, fromOld, fromNew⟩ := partialProfiles_complete d (chart ++ row.1) valid
    have same : Covers (chart ++ row.1) (chart ++ bounds) :=
      coverUnion (BoundSides.covers_append_left chart row.1) fromOld
    have enlarged : Covers (chart ++ bounds) (chart ++ row.1) :=
      (BoundSides.covers_append_right chart bounds).trans fromNew
    obtain ⟨chosen, present, faces⟩ := scopedRows_hasGuard included (same.consistent valid)
      ⟨row, member, enlarged.trans (BoundSides.covers_append_right chart row.1)⟩
    exact ⟨chosen, present, same.trans faces⟩
  · intro row member _
    obtain ⟨old, present, covered, _⟩ := scopedRows_origin member
    exact ⟨old, present, (BoundSides.covers_append_right chart row.1).trans covered⟩

/-- Re-presenting the rows at the common finite scopes preserves strict
    well-formedness and is an original structural system equation. -/
theorem scopedRows_strict {chart : Profile d} {cap : Expr d} {rows : Rows d}
    (typed : SystemTyped (.hcomp cap rows)) :
    let rebuilt := scopedRows chart rows (partialProfiles d)
    SystemTyped (.hcomp cap rebuilt) ∧ SystemEq chart (.hcomp cap rows) (.hcomp cap rebuilt) := by
  let fields := (systemTyped_hcomp_iff cap rows).mp typed
  let rebuilt := scopedRows chart rows (partialProfiles d)
  constructor
  · apply (systemTyped_hcomp_iff cap rebuilt).mpr
    refine ⟨⟨fields.1.1, ?_⟩, ?_⟩
    · intro row member
      obtain ⟨old, before, coverage, same⟩ := scopedRows_origin member
      have typedSide := fields.1.2 old before
      exact ⟨same.symm ▸ typedSide.1, same.symm ▸ typedSide.2.refine coverage⟩
    · intro left inLeft right inRight
      obtain ⟨oldLeft, beforeLeft, coversLeft, leftEq⟩ := scopedRows_origin inLeft
      obtain ⟨oldRight, beforeRight, coversRight, rightEq⟩ := scopedRows_origin inRight
      exact leftEq.symm ▸ rightEq.symm ▸
        (fields.2 oldLeft beforeLeft oldRight beforeRight).refine (coversLeft.append coversRight).lift
  · refine .hcomp (systemEq_refl chart cap fields.1.1) (scopedRows_covered chart rows) ?_
    intro old inOld new inNew
    obtain ⟨before, present, oldGuard, same⟩ := scopedRows_origin inNew
    have increased := (BoundSides.covers_append_right chart old.1).append oldGuard
    exact same.symm ▸ (fields.2 old inOld before present).refine increased.lift

private theorem scopedRows_match (chart : Profile d) (first next : Rows d) (bounds : List (Profile d))
    (codes : bounds.map (fun point => scopedSideCode (chart ++ point) first) =
      bounds.map (fun point => scopedSideCode (chart ++ point) next))
    (compare : ∀ (scope : Profile d) (left : Profile d × Expr (d+1)) (right : Profile d × Expr (d+1)),
      left ∈ first.entries → right ∈ next.entries →
      scopedCircleCode (liftProfile scope) left.2 = scopedCircleCode (liftProfile scope) right.2 →
      ContextualEquation (liftProfile scope) left.2 right.2) :
    ContextualRowsEquation chart (scopedRows chart first bounds) (scopedRows chart next bounds) := by
  induction bounds with
  | nil => exact .empty
  | cons head tail ih =>
    obtain ⟨same, later⟩ := List.cons.inj codes
    let scope := chart ++ head
    simp only [scopedRows]
    change ContextualRowsEquation chart
      (if consistentB (signed scope) then match firstActive scope first with
        | none => scopedRows chart first tail
        | some row => .cons scope row.val.2 (scopedRows chart first tail)
      else scopedRows chart first tail)
      (if consistentB (signed scope) then match firstActive scope next with
        | none => scopedRows chart next tail
        | some row => .cons scope row.val.2 (scopedRows chart next tail)
      else scopedRows chart next tail)
    by_cases valid : consistentB (signed scope) = true
    · rw [ite_eq_left valid, ite_eq_left valid]
      change scopedSideCode scope first = scopedSideCode scope next at same
      unfold scopedSideCode at same
      rw [ite_eq_left valid, ite_eq_left valid] at same
      cases firstPick : firstActive scope first <;> cases nextPick : firstActive scope next
      · exact ih later
      · rw [firstPick, nextPick] at same
        cases same
      · rw [firstPick, nextPick] at same
        cases same
      · rename_i one two
        rw [firstPick, nextPick] at same
        have agree := compare scope one.val two.val one.property two.property (Option.some.inj same)
        exact .cons scope (agree.refineChart (BoundSides.covers_append_right chart scope).lift) (ih later)
    · rw [ite_eq_right valid, ite_eq_right valid]
      exact ih later

private theorem scopedCircleCode_atom {chart : Profile d} (valid : Consistent (signed chart)) (atom : CircleAtom d) :
    scopedCircleCode chart (.atom atom) = .atom d (atom.observe chart) := by
  let normal := hereditaryNormalForm_spec chart (.atom atom)
  obtain ⟨output, shape, atomEq⟩ := atomTrace_compare normal.1.toRawSync atom rfl
  rw [← scopedCircleCode_normalize chart (.atom atom), shape, scopedCircleCode.eq_def chart (.atom output),
    ite_eq_left ((consistentB_iff _).mpr valid), normalized_of_normal (shape ▸ normal.2)]
  exact congrArg (ScopedCircleCode.atom d) atomEq.observe_eq.symm

/-- The canonical finite observation code reflects the original
    contextual equality of arbitrary strictly typed circle expressions. -/
theorem scopedCircleCode_reflect {chart : Profile d} {left right : Expr d}
    (leftTyped : SystemTyped left) (rightTyped : SystemTyped right)
    (same : scopedCircleCode chart left = scopedCircleCode chart right) :
    ContextualEquation chart left right := by
  by_cases valid : Consistent (signed chart)
  · match left, right with
    | .atom a, .atom b =>
      rw [scopedCircleCode_atom valid a, scopedCircleCode_atom valid b] at same
      have reflected : a.observe chart = b.observe chart :=
        eq_of_heq (ScopedCircleCode.atom.inj same).2
      exact .root (.extensional leftTyped rightTyped (.atom
        ((a.observe_sound chart).trans (reflected.symm ▸ (b.observe_sound chart).symm))))
    | .atom a, .hcomp b bRows =>
      by_cases active : hasGuard bRows chart
      · obtain ⟨wall, visible, atChart⟩ := active
        have strictUpper := (((systemTyped_hcomp_iff b bRows).mp rightTyped).1.2 wall visible).1.2.2
        have _drop := endpoint_lt_box (cap := b) visible true
        rw [scopedCircleCode_full rightTyped visible atChart] at same
        exact (scopedCircleCode_reflect leftTyped strictUpper same).trans
          (ContextualEquation.root (.full rightTyped visible atChart)).symm
      · rw [scopedCircleCode_atom valid a, scopedCircleCode_dormant valid rightTyped active] at same
        cases same
    | .hcomp a aRows, .atom b =>
      by_cases active : hasGuard aRows chart
      · obtain ⟨wall, visible, atChart⟩ := active
        have strictUpper := (((systemTyped_hcomp_iff a aRows).mp leftTyped).1.2 wall visible).1.2.2
        have _drop := endpoint_lt_box (cap := a) visible true
        rw [scopedCircleCode_full leftTyped visible atChart] at same
        exact (ContextualEquation.root (.full leftTyped visible atChart)).trans
          (scopedCircleCode_reflect strictUpper rightTyped same)
      · rw [scopedCircleCode_dormant valid leftTyped active, scopedCircleCode_atom valid b] at same
        cases same
    | .hcomp a aRows, .hcomp b bRows =>
      by_cases active : hasGuard aRows chart
      · obtain ⟨wall, visible, atChart⟩ := active
        have strictUpper := (((systemTyped_hcomp_iff a aRows).mp leftTyped).1.2 wall visible).1.2.2
        have _drop := endpoint_lt_box (cap := a) visible true
        rw [scopedCircleCode_full leftTyped visible atChart] at same
        exact (ContextualEquation.root (.full leftTyped visible atChart)).trans
          (scopedCircleCode_reflect strictUpper rightTyped same)
      · by_cases other : hasGuard bRows chart
        · obtain ⟨wall, visible, atChart⟩ := other
          have strictUpper := (((systemTyped_hcomp_iff b bRows).mp rightTyped).1.2 wall visible).1.2.2
          have _drop := endpoint_lt_box (cap := b) visible true
          rw [scopedCircleCode_full rightTyped visible atChart] at same
          exact (scopedCircleCode_reflect leftTyped strictUpper same).trans
            (ContextualEquation.root (.full rightTyped visible atChart)).symm
        · rw [scopedCircleCode_dormant valid leftTyped active, scopedCircleCode_dormant valid rightTyped other] at same
          obtain ⟨capEq, tableEq⟩ := ScopedCircleCode.box.inj same
          let aData := (systemTyped_hcomp_iff a aRows).mp leftTyped
          let bData := (systemTyped_hcomp_iff b bRows).mp rightTyped
          have aRebuilt := scopedRows_strict (chart := chart) leftTyped
          have bRebuilt := scopedRows_strict (chart := chart) rightTyped
          have _dropA : a.height < (a.hcomp aRows).height := Nat.lt_succ_of_le (Nat.le_max_left _ _)
          have _dropB : b.height < (b.hcomp bRows).height := Nat.lt_succ_of_le (Nat.le_max_left _ _)
          have caps := scopedCircleCode_reflect aData.1.1 bData.1.1 capEq
          have sides := scopedRows_match chart aRows bRows (partialProfiles d) tableEq
            (fun scope one two oneMember twoMember sameCode => by
              have _dropA := line_lt_box (cap := a) oneMember
              have _dropB := line_lt_box (cap := b) twoMember
              exact scopedCircleCode_reflect (aData.1.2 one oneMember).1.1 (bData.1.2 two twoMember).1.1 sameCode)
          exact (ContextualEquation.root (.extensional leftTyped aRebuilt.1 aRebuilt.2)).trans
            ((ContextualEquation.hcomp aRebuilt.1 bRebuilt.1 caps sides).trans
              (ContextualEquation.root (.extensional rightTyped bRebuilt.1 bRebuilt.2)).symm)
  · exact .root (.extensional leftTyped rightTyped (.empty valid))
termination_by left.height + right.height
decreasing_by
  all_goals
    first
    | exact Nat.add_lt_add_left _drop _
    | exact Nat.add_lt_add_right _drop _
    | exact Nat.add_lt_add_of_lt_of_le _dropA (Nat.le_of_lt _dropB)

theorem scopedCircleCode_eq_iff {chart : Profile d} {left right : Expr d}
    (leftTyped : SystemTyped left) (rightTyped : SystemTyped right) :
    scopedCircleCode chart left = scopedCircleCode chart right ↔ ContextualEquation chart left right :=
  ⟨scopedCircleCode_reflect leftTyped rightTyped, ContextualEquation.scopedCircleCode_eq⟩

private def decideListEq {α : Type} (left right : List α)
    (decideEntry : ∀ x ∈ left, ∀ y : α, Decidable (x = y)) : Decidable (left = right) :=
  match left, right with
  | [], [] => .isTrue rfl
  | [], _ :: _ => .isFalse (by intro impossible; cases impossible)
  | _ :: _, [] => .isFalse (by intro impossible; cases impossible)
  | x :: xs, y :: ys =>
    match decideEntry x List.mem_cons_self y with
    | .isFalse differs => .isFalse (fun equal => differs (List.cons.inj equal).1)
    | .isTrue same =>
      match decideListEq xs ys (fun entry inTail => decideEntry entry (List.mem_cons_of_mem _ inTail)) with
      | .isFalse differs => .isFalse (fun equal => differs (List.cons.inj equal).2)
      | .isTrue last => .isTrue (by rw [same, last])

/-- Compare the literal canonical code, including its finite lists
    of nested optional side codes. -/
def decideScopedCircleCodeEq (left right : ScopedCircleCode) : Decidable (left = right) :=
  match left, right with
  | .inconsistent, .inconsistent => .isTrue rfl
  | .atom d x, .atom e y =>
    if index : d = e then by
      subst e
      exact if same : x = y then .isTrue (congrArg (ScopedCircleCode.atom d) same)
        else .isFalse (fun equal => same (eq_of_heq (ScopedCircleCode.atom.inj equal).2))
    else .isFalse (fun equal => index (ScopedCircleCode.atom.inj equal).1)
  | .box capA rowsA, .box capB rowsB =>
    have _smallCap : sizeOf capA < sizeOf (ScopedCircleCode.box capA rowsA) := by simp; omega
    match decideScopedCircleCodeEq capA capB with
    | .isFalse differs => .isFalse (fun equal => differs (ScopedCircleCode.box.inj equal).1)
    | .isTrue same =>
      let entries : ∀ part ∈ rowsA, ∀ other : Option ScopedCircleCode, Decidable (part = other) := by
        intro part included other
        cases part with
        | none =>
          cases other with
          | none => exact .isTrue rfl
          | some _ => exact .isFalse (by intro impossible; cases impossible)
        | some child =>
          cases other with
          | none => exact .isFalse (by intro impossible; cases impossible)
          | some remote =>
            have stored := List.sizeOf_lt_of_mem included
            have _smallChild : sizeOf child < sizeOf (ScopedCircleCode.box capA rowsA) := by
              simp at stored ⊢
              omega
            cases decideScopedCircleCodeEq child remote with
            | isTrue eq => exact .isTrue (congrArg some eq)
            | isFalse neq => exact .isFalse (fun eq => neq (Option.some.inj eq))
      match decideListEq rowsA rowsB entries with
      | .isFalse differs => .isFalse (fun equal => differs (ScopedCircleCode.box.inj equal).2)
      | .isTrue last => .isTrue (by rw [same, last])
  | .inconsistent, .atom _ _ | .inconsistent, .box _ _
  | .atom _ _, .inconsistent | .atom _ _, .box _ _
  | .box _ _, .inconsistent | .box _ _, .atom _ _ => .isFalse (by intro impossible; cases impossible)
termination_by sizeOf left
decreasing_by
  · exact _smallCap
  · exact _smallChild

/-- The decision algorithm for the original contextual circle
    equation on strictly typed inputs. -/
def checkScopedContextualEq (chart : Profile d) (left right : Expr d) : Bool :=
  @decide (scopedCircleCode chart left = scopedCircleCode chart right) (decideScopedCircleCodeEq _ _)

theorem checkScopedContextualEq_iff {chart : Profile d} {left right : Expr d}
    (leftTyped : SystemTyped left) (rightTyped : SystemTyped right) :
    checkScopedContextualEq chart left right = true ↔ ContextualEquation chart left right := by
  letI : Decidable (scopedCircleCode chart left = scopedCircleCode chart right) :=
    decideScopedCircleCodeEq _ _
  change decide (scopedCircleCode chart left = scopedCircleCode chart right) = true ↔ _
  rw [decide_eq_true_eq]
  exact scopedCircleCode_eq_iff leftTyped rightTyped

theorem scopedCodeEq_iff {chart : Profile d} {left right : Expr d}
    (leftTyped : SystemTyped left) (rightTyped : SystemTyped right) :
    ScopedCodeEq chart left right ↔ ContextualEquation chart left right := by
  constructor
  · intro equal
    have ordinary := equal BoundSides.CubeSub.identity
      (imageIdentity (source := chart) (target := chart) (fun _ known => known))
    have same : scopedCircleCode chart left = scopedCircleCode chart right := by
      simpa only [Expr.reindex_identity] using ordinary
    exact scopedCircleCode_reflect leftTyped rightTyped same
  · exact ContextualEquation.scopedCodeEq

end NatCubical.DependentVectors.RecursiveCircle
