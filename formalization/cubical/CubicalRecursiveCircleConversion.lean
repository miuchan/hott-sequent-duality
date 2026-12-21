import CubicalRecursiveCircle

namespace NatCubical.DependentVectors.RecursiveCircle

open BoundSides (CubeSub Covers Dimension Profile Sub liftProfile pullCube signed)
open CCHMGeometry (Consistent consistentB consistentB_iff)
open SimpleFunctions (ChartImage)

mutual
  /-- Guarded structural congruence. The boxes use the same guard
      presentation. Every matched whole side is compared in its own chart. -/
  inductive StructuralEq : {d : Nat} → Profile d → Expr d → Expr d → Prop
    | empty {chart : Profile d} : ¬ Consistent (signed chart) → StructuralEq chart left right
    | atom {chart : Profile d} : CircleAtomEq chart left right → StructuralEq chart (.atom left) (.atom right)
    | hcomp {chart : Profile d} :
        StructuralEq chart leftCap rightCap → RowEq chart leftRows rightRows →
          StructuralEq chart (.hcomp leftCap leftRows) (.hcomp rightCap rightRows)
  inductive RowEq : {d : Nat} → Profile d → Rows d → Rows d → Prop
    | empty {chart : Profile d} : RowEq chart .empty .empty
    | cons {chart : Profile d} (face : Profile d) :
        StructuralEq (liftProfile (chart ++ face)) left right → RowEq chart leftTail rightTail →
          RowEq chart (.cons face left leftTail) (.cons face right rightTail)
end

mutual
  def decideStructural (chart : Profile d) (left right : Expr d) : Decidable (StructuralEq chart left right) :=
    if consistent : consistentB (signed chart) = true then
      let valid := (consistentB_iff _).mp consistent
      match left, right with
      | .atom first, .atom next =>
        if equal : checkCircleAtomEq chart first next = true then
          .isTrue (.atom ((checkCircleAtomEq_iff _ _ _).mp equal))
        else .isFalse (fun proof => by
          cases proof with
          | empty impossible => exact impossible valid
          | atom same => exact equal ((checkCircleAtomEq_iff _ _ _).mpr same))
      | .hcomp leftCap leftRows, .hcomp rightCap rightRows =>
        match decideStructural chart leftCap rightCap with
        | .isFalse rejects => .isFalse (fun proof => by
          cases proof with
          | empty impossible => exact impossible valid
          | hcomp caps _ => exact rejects caps)
        | .isTrue caps =>
          match decideRows chart leftRows rightRows with
          | .isTrue rows => .isTrue (.hcomp caps rows)
          | .isFalse rejects => .isFalse (fun proof => by
            cases proof with
            | empty impossible => exact impossible valid
            | hcomp _ rows => exact rejects rows)
      | .atom _, .hcomp _ _ => .isFalse (fun proof => by cases proof with | empty impossible => exact impossible valid)
      | .hcomp _ _, .atom _ => .isFalse (fun proof => by cases proof with | empty impossible => exact impossible valid)
    else .isTrue (.empty (fun valid => consistent ((consistentB_iff _).mpr valid)))
  termination_by structural left

  def decideRows (chart : Profile d) (left right : Rows d) : Decidable (RowEq chart left right) :=
    match left, right with
    | .empty, .empty => .isTrue .empty
    | .cons first leftLine leftTail, .cons next rightLine rightTail =>
      if same : first = next then
        match decideStructural (liftProfile (chart ++ first)) leftLine rightLine with
        | .isFalse rejects => .isFalse (fun proof => by
          cases proof with | cons _ line _ => exact rejects line)
        | .isTrue lines =>
          match decideRows chart leftTail rightTail with
          | .isFalse rejects => .isFalse (fun proof => by
            cases proof with | cons _ _ tail => exact rejects tail)
          | .isTrue rest => .isTrue (by cases same; exact .cons first lines rest)
      else .isFalse (fun proof => by cases proof with | cons _ _ _ => exact same rfl)
    | .empty, .cons _ _ _ => .isFalse (fun proof => nomatch proof)
    | .cons _ _ _, .empty => .isFalse (fun proof => nomatch proof)
  termination_by structural left
end

def checkStructural (chart : Profile d) (left right : Expr d) : Bool :=
  @decide _ (decideStructural chart left right)

theorem checkStructural_iff (chart : Profile d) (left right : Expr d) :
    checkStructural chart left right = true ↔ StructuralEq chart left right := by
  simp only [checkStructural, decide_eq_true_eq]

private theorem RowEq.withFaces {chart : Profile d} {left right : Expr (d+1)} {leftTail rightTail : Rows d}
    (faces : List (Profile d)) (lines : ∀ face ∈ faces, StructuralEq (liftProfile (chart ++ face)) left right)
    (rest : RowEq chart leftTail rightTail) :
    RowEq chart (Rows.withFaces left leftTail faces) (Rows.withFaces right rightTail faces) := by
  induction faces with
  | nil => exact rest
  | cons first tail ih =>
    exact .cons first (lines first List.mem_cons_self)
      (ih (fun face member => lines face (List.mem_cons_of_mem _ member)))

mutual
  theorem StructuralEq.reindex {source : Profile d} {left right : Expr d}
      (same : StructuralEq source left right) (sub : CubeSub d e) {target : Profile e}
      (forced : ChartImage sub source target) : StructuralEq target (left.reindex sub) (right.reindex sub) :=
    match same with
    | .empty impossible => .empty (BoundSides.pullCube_inconsistent sub impossible forced)
    | .atom atom => .atom (atom.reindex sub forced)
    | .hcomp caps rows => .hcomp (caps.reindex sub forced) (rows.reindex sub forced)
  termination_by structural same

  theorem RowEq.reindex {source : Profile d} {left right : Rows d}
      (same : RowEq source left right) (sub : CubeSub d e) {target : Profile e}
      (forced : ChartImage sub source target) : RowEq target (left.reindex sub) (right.reindex sub) :=
    match same with
    | .empty => .empty
    | .cons face line rest =>
      RowEq.withFaces (pullCube sub face)
        (fun _pulled seen => line.reindex sub.lift (BoundSides.pullCube_lift_coverage sub
          (BoundSides.pullCube_append_coverage sub forced seen))) (rest.reindex sub forced)
  termination_by structural same
end

mutual
  private def Expr.basic (sub : Sub d e) (term : Expr d) : Expr e :=
    match term with
    | .atom atom => .atom (atom.reindex (CubeSub.fromBasic sub))
    | .hcomp cap rows => .hcomp (cap.basic sub) (rows.basic sub)

  private def Rows.basic (sub : Sub d e) (rows : Rows d) : Rows e :=
    match rows with
    | .empty => .empty
    | .cons face line tail =>
      match BoundSides.pull sub face with
      | none => tail.basic sub
      | some pulled => .cons pulled (line.basic sub.lift) (tail.basic sub)
end

mutual
  private theorem Expr.reindex_basic (term : Expr d) (sub : Sub d e) :
      term.reindex (CubeSub.fromBasic sub) = term.basic sub :=
    match term with
    | .atom _ => rfl
    | .hcomp cap rows => by
      simp only [Expr.reindex, Expr.basic, cap.reindex_basic sub, rows.reindex_basic sub]
  termination_by structural term

  private theorem Rows.reindex_basic (rows : Rows d) (sub : Sub d e) :
      rows.reindex (CubeSub.fromBasic sub) = rows.basic sub :=
    match rows with
    | .empty => rfl
    | .cons face line tail => by
      simp only [Rows.reindex, Rows.basic, BoundSides.pullCube_basic, ← CubeSub.fromBasic_lift,
        line.reindex_basic sub.lift, tail.reindex_basic sub]
      cases BoundSides.pull sub face <;> rfl
  termination_by structural rows
end

private theorem Rows.basic_withFaces {line : Expr (d+1)} {tail : Rows d} (faces : List (Profile d))
    (sub : Sub d e) :
    (Rows.withFaces line tail faces).basic sub =
      Rows.withFaces (line.basic sub.lift) (tail.basic sub) (faces.filterMap (BoundSides.pull sub)) := by
  induction faces with
  | nil => rfl
  | cons first rest ih =>
    simp only [Rows.withFaces, Rows.basic, List.filterMap_cons]
    cases hit : BoundSides.pull sub first <;> simp [Rows.withFaces, ih]

mutual
  private theorem Expr.basicAfterCube (term : Expr d) (first : CubeSub d e) (next : Sub e f) :
      (term.reindex first).basic next = term.reindex (first.thenDo (CubeSub.fromBasic next)) :=
    match term with
    | .atom .base => rfl
    | .atom (.loop argument) => by
      simp only [Expr.reindex, Expr.basic, CircleAtom.reindex, Dimension.subst_compose]
    | .hcomp cap rows => by
      simp only [Expr.reindex, Expr.basic, cap.basicAfterCube first next, rows.basicAfterCube first next]
  termination_by structural term

  private theorem Rows.basicAfterCube (rows : Rows d) (first : CubeSub d e) (next : Sub e f) :
      (rows.reindex first).basic next = rows.reindex (first.thenDo (CubeSub.fromBasic next)) :=
    match rows with
    | .empty => rfl
    | .cons face line tail => by
      simp only [Rows.reindex, Rows.basic_withFaces, line.basicAfterCube first.lift next.lift,
        tail.basicAfterCube first next, BoundSides.pullCube_then_basic, CubeSub.fromBasic_lift, CubeSub.lift_compose]
  termination_by structural rows
end

mutual
  private theorem Expr.cubeAfterBasic (term : Expr d) (first : Sub d e) (next : CubeSub e f) :
      (term.basic first).reindex next = term.reindex ((CubeSub.fromBasic first).thenDo next) :=
    match term with
    | .atom .base => rfl
    | .atom (.loop argument) => by
      simp only [Expr.reindex, Expr.basic, CircleAtom.reindex, Dimension.subst_compose]
    | .hcomp cap rows => by
      simp only [Expr.reindex, Expr.basic, cap.cubeAfterBasic first next, rows.cubeAfterBasic first next]
  termination_by structural term

  private theorem Rows.cubeAfterBasic (rows : Rows d) (first : Sub d e) (next : CubeSub e f) :
      (rows.basic first).reindex next = rows.reindex ((CubeSub.fromBasic first).thenDo next) :=
    match rows with
    | .empty => rfl
    | .cons face line tail => by
      simp only [Rows.basic, Rows.reindex, ← BoundSides.pullCube_after_basic,
        ← CubeSub.fromBasic_lift, ← CubeSub.lift_compose]
      cases hit : BoundSides.pull first face with
      | none => exact tail.cubeAfterBasic first next
      | some pulled =>
        simp only [Option.toList, List.flatMap_cons, List.flatMap_nil, List.append_nil, Rows.reindex,
          line.cubeAfterBasic first.lift next.lift, tail.cubeAfterBasic first next]
  termination_by structural rows
end

/-- Closing the newest dimension commutes literally with exterior
    De Morgan pullback, including every recursively bound box side. -/
theorem Expr.endpoint_reindex (term : Expr (d+1)) (sub : CubeSub d e) (side : Bool) :
    (term.reindex sub.lift).endpoint side = (term.endpoint side).reindex sub := by
  unfold Expr.endpoint
  rw [← CubeSub.close_fromBasic (d := e) side, ← CubeSub.close_fromBasic (d := d) side,
    Expr.reindex_basic, Expr.basicAfterCube, Expr.reindex_basic, Expr.cubeAfterBasic,
    CubeSub.close_fromBasic, CubeSub.close_fromBasic, CubeSub.lift_close]

theorem Expr.endpoint_reindex_comp (term : Expr (d+1)) (sub : CubeSub d e) (side : Bool) :
    (term.reindex sub.lift).endpoint side = term.reindex (sub.lift.thenDo (CubeSub.close side)) := by
  rw [Expr.endpoint_reindex]
  unfold Expr.endpoint
  rw [← CubeSub.close_fromBasic (d := d) side, Expr.reindex_basic, Expr.cubeAfterBasic,
    CubeSub.close_fromBasic, CubeSub.lift_close]

private theorem Rows.withFaces_entries (line : Expr (d+1)) (tail : Rows d) (faces : List (Profile d)) :
    (Rows.withFaces line tail faces).entries = (faces.map (fun face => (face, line))) ++ tail.entries := by
  induction faces with
  | nil => rfl
  | cons face rest ih => simp only [Rows.withFaces, Rows.entries, List.map_cons, List.cons_append, ih]

theorem Rows.reindexed_entries (rows : Rows d) (sub : CubeSub d e) :
    (rows.reindex sub).entries =
      rows.entries.flatMap (fun entry => (pullCube sub entry.1).map (fun face => (face, entry.2.reindex sub.lift))) :=
  match rows with
  | .empty => rfl
  | .cons face line tail => by
    simp only [Rows.reindex, Rows.withFaces_entries, Rows.entries, List.flatMap_cons, tail.reindexed_entries sub]
termination_by structural rows

private theorem row_origin {rows : Rows d} {sub : CubeSub d e} {row : Profile e × Expr (e+1)} :
    row ∈ (rows.reindex sub).entries ↔
      ∃ old ∈ rows.entries, ∃ face ∈ pullCube sub old.1, (face, old.2.reindex sub.lift) = row := by
  simp only [Rows.reindexed_entries, List.mem_flatMap, List.mem_map]

/-- Check the original recursive fields and both literal endpoints,
    now using guarded structural congruence at the boundaries. -/
def checkStructuralTyped (term : Expr d) : Bool :=
  match term with
  | .atom _ => true
  | .hcomp cap rows =>
    (checkStructuralTyped cap &&
      rows.entries.attach.all (fun row =>
        (checkStructuralTyped row.val.2 && (checkStructuralTyped (row.val.2.endpoint false) &&
          checkStructuralTyped (row.val.2.endpoint true))) &&
            checkStructural row.val.1 cap (row.val.2.endpoint false))) &&
      rows.entries.all (fun left => rows.entries.all (fun right =>
        checkStructural (liftProfile (left.1 ++ right.1)) left.2 right.2))
termination_by term.height
decreasing_by
  · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
  · exact line_lt_box row.property
  · exact endpoint_lt_box row.property false
  · exact endpoint_lt_box row.property true

def StructuralTyped (term : Expr d) : Prop := checkStructuralTyped term = true

theorem structuralTyped_atom (value : CircleAtom d) : StructuralTyped (.atom value) :=
  checkStructuralTyped.eq_def _

theorem structuralTyped_hcomp_iff (cap : Expr d) (rows : Rows d) :
    StructuralTyped (.hcomp cap rows) ↔
      (StructuralTyped cap ∧ ∀ row ∈ rows.entries,
        (StructuralTyped row.2 ∧ StructuralTyped (row.2.endpoint false) ∧ StructuralTyped (row.2.endpoint true)) ∧
          StructuralEq row.1 cap (row.2.endpoint false)) ∧
      (∀ left ∈ rows.entries, ∀ right ∈ rows.entries, StructuralEq (liftProfile (left.1 ++ right.1)) left.2 right.2) := by
  unfold StructuralTyped
  rw [checkStructuralTyped.eq_def]
  simp only [Bool.and_eq_true, List.all_eq_true, checkStructural_iff]
  constructor
  · rintro ⟨⟨typedCap, sides⟩, overlaps⟩
    exact ⟨⟨typedCap, fun row member => sides ⟨row, member⟩ (List.mem_attach _ _)⟩, overlaps⟩
  · rintro ⟨⟨typedCap, sides⟩, overlaps⟩
    exact ⟨⟨typedCap, fun row _ => sides row.val row.property⟩, overlaps⟩

/-- Every typed field, including both actual endpoint specializations,
    stays typed after arbitrary De Morgan substitution. -/
theorem structuralTyped_reindex (term : Expr d) (valid : StructuralTyped term) (sub : CubeSub d e) :
    StructuralTyped (term.reindex sub) :=
  match term with
  | .atom atom => structuralTyped_atom (atom.reindex sub)
  | .hcomp cap rows => by
    obtain ⟨⟨capValid, sides⟩, overlaps⟩ := (structuralTyped_hcomp_iff cap rows).mp valid
    apply (structuralTyped_hcomp_iff (cap.reindex sub) (rows.reindex sub)).mpr
    constructor
    · refine ⟨structuralTyped_reindex cap capValid sub, ?_⟩
      intro row member
      obtain ⟨old, inRows, face, hit, rfl⟩ := row_origin.mp member
      have side := sides old inRows
      simp only [Expr.endpoint_reindex]
      exact ⟨⟨structuralTyped_reindex old.2 side.1.1 sub.lift,
        structuralTyped_reindex (old.2.endpoint false) side.1.2.1 sub,
        structuralTyped_reindex (old.2.endpoint true) side.1.2.2 sub⟩,
        side.2.reindex sub ⟨face, hit, fun _ covered => covered⟩⟩
    · intro left inLeft right inRight
      obtain ⟨oldLeft, inOldLeft, leftFace, leftHit, rfl⟩ := row_origin.mp inLeft
      obtain ⟨oldRight, inOldRight, rightFace, rightHit, rfl⟩ := row_origin.mp inRight
      exact (overlaps oldLeft inOldLeft oldRight inOldRight).reindex sub.lift
        ⟨liftProfile (leftFace ++ rightFace), BoundSides.pullCube_overlap sub leftHit rightHit, fun _ covered => covered⟩
termination_by term.height
decreasing_by
  · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
  · exact line_lt_box inRows
  · exact endpoint_lt_box inRows false
  · exact endpoint_lt_box inRows true

mutual
  theorem StructuralEq.reflexive (chart : Profile d) (term : Expr d) : StructuralEq chart term term :=
    match term with
    | .atom value => .atom (.refl value)
    | .hcomp cap rows => .hcomp (StructuralEq.reflexive chart cap) (RowEq.reflexive chart rows)
  termination_by structural term

  theorem RowEq.reflexive (chart : Profile d) (rows : Rows d) : RowEq chart rows rows :=
    match rows with
    | .empty => .empty
    | .cons face line tail =>
      .cons face (StructuralEq.reflexive (liftProfile (chart ++ face)) line) (RowEq.reflexive chart tail)
  termination_by structural rows
end

theorem BoundaryEq.toStructural {chart : Profile d} {left right : Expr d} (previous : BoundaryEq chart left right) :
    StructuralEq chart left right := by
  unfold BoundaryEq boundaryCode at previous
  by_cases valid : consistentB (signed chart) = true
  · simp only [valid, ite_true] at previous
    cases left <;> cases right <;> simp at previous
    · exact .atom ((checkCircleAtomEq_iff _ _ _).mp (decide_eq_true_eq.mpr previous))
    · obtain ⟨rfl, rfl⟩ := previous
      exact StructuralEq.reflexive _ _
  · exact .empty (fun proof => valid ((consistentB_iff _).mpr proof))

theorem structuralTyped_of_typed (term : Expr d) (valid : Typed term) : StructuralTyped term :=
  match term with
  | .atom value => structuralTyped_atom value
  | .hcomp cap rows => by
    obtain ⟨⟨capValid, sides⟩, overlaps⟩ := (typed_hcomp_iff cap rows).mp valid
    refine (structuralTyped_hcomp_iff cap rows).mpr ⟨⟨structuralTyped_of_typed cap capValid, ?_⟩, ?_⟩
    · intro row member
      have side := sides row member
      exact ⟨⟨structuralTyped_of_typed row.2 side.1.1,
        structuralTyped_of_typed (row.2.endpoint false) side.1.2.1,
        structuralTyped_of_typed (row.2.endpoint true) side.1.2.2⟩, side.2.toStructural⟩
    · intro left inLeft right inRight
      exact (overlaps left inLeft right inRight).toStructural
termination_by term.height
decreasing_by
  · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
  · exact line_lt_box member
  · exact endpoint_lt_box member false
  · exact endpoint_lt_box member true

/-- Add the actual full-side computation to the checked structural
    equations. These derivations have typed sides and are reindexable. -/
inductive StructuralEquation {d : Nat} (chart : Profile d) : Expr d → Expr d → Prop
  | structural : StructuralTyped left → StructuralTyped right → StructuralEq chart left right →
      StructuralEquation chart left right
  | full (typed : StructuralTyped (.hcomp cap rows)) {wall : Profile d × Expr (d+1)}
      (member : wall ∈ rows.entries) (active : Covers chart wall.1) :
      StructuralEquation chart (.hcomp cap rows) (wall.2.endpoint true)
  | symm : StructuralEquation chart left right → StructuralEquation chart right left
  | trans : StructuralEquation chart first middle → StructuralEquation chart middle last → StructuralEquation chart first last

theorem StructuralEquation.reindex {source : Profile d} {left right : Expr d}
    (same : StructuralEquation source left right) (sub : CubeSub d e) {target : Profile e}
    (forced : ChartImage sub source target) :
    StructuralEquation target (left.reindex sub) (right.reindex sub) := by
  induction same with
  | structural left right proof =>
    exact .structural (structuralTyped_reindex _ left sub) (structuralTyped_reindex _ right sub) (proof.reindex sub forced)
  | @full cap rows typed wall member active =>
    obtain ⟨face, hit, nowActive⟩ := BoundSides.pullCube_restrict sub active forced
    have carried : (face, wall.2.reindex sub.lift) ∈ (rows.reindex sub).entries :=
      row_origin.mpr ⟨wall, member, face, hit, rfl⟩
    rw [← Expr.endpoint_reindex]
    exact .full (structuralTyped_reindex _ typed sub) carried nowActive
  | symm _ ih => exact ih.symm
  | trans _ _ firstIH nextIH => exact firstIH.trans nextIH

structure StructuralObservation (chart : Profile d) (term : Expr d) where
  result : Expr d
  typed : StructuralTyped result
  sound : StructuralEquation chart term result

/-- The strengthened checked observer follows actual full sides, with
    dormant boxes retained and typed in the stronger checker. -/
def observeStructural (chart : Profile d) (term : Expr d)
    (valid : StructuralTyped term) : StructuralObservation chart term :=
  match term with
  | .atom value =>
    ⟨.atom (value.observe chart), structuralTyped_atom _, .structural valid (structuralTyped_atom _)
      (.atom (value.observe_sound chart))⟩
  | .hcomp cap rows =>
    match chosen : rows.entries.find? (fun row => BoundSides.coversB chart row.1) with
    | none => ⟨.hcomp cap rows, valid, .structural valid valid (StructuralEq.reflexive _ _)⟩
    | some wall =>
      have member := List.mem_of_find?_eq_some chosen
      have retained := (structuralTyped_hcomp_iff cap rows).mp valid
      have active := (BoundSides.coversB_iff _ _).mp
        (List.find?_some (p := fun entry : Profile d × Expr (d+1) => BoundSides.coversB chart entry.1) chosen)
      let upper := observeStructural chart (wall.2.endpoint true) (retained.1.2 wall member).1.2.2
      ⟨upper.result, upper.typed, (StructuralEquation.full valid member active).trans upper.sound⟩
termination_by term.height
decreasing_by exact endpoint_lt_box member true

theorem observeStructural_reindex (term : Expr d) (valid : StructuralTyped term) {source : Profile d}
    (sub : CubeSub d e) {target : Profile e} (forced : ChartImage sub source target) :
    StructuralEquation target ((observeStructural source term valid).result.reindex sub)
      (observeStructural target (term.reindex sub) (structuralTyped_reindex term valid sub)).result :=
  (((observeStructural source term valid).sound).reindex sub forced).symm.trans
    (observeStructural target (term.reindex sub) (structuralTyped_reindex term valid sub)).sound

def checkObserveStructural (chart : Profile d) (term : Expr d) : Option (StructuralObservation chart term) :=
  if accepted : checkStructuralTyped term = true then
    some (observeStructural chart term accepted)
  else none

namespace Examples

private def moving : Expr 2 :=
  .hcomp (.atom (.loop (.join (.literal 0 true) (.literal 1 true)))) .empty

private def stationary : Expr 2 := .hcomp (.atom .base) .empty
private def cap : Expr 1 := .hcomp (.atom .base) .empty

private def comparedBox : Expr 1 :=
  .hcomp cap (.cons [(0, true)] moving (.cons [(0, true)] stationary .empty))

-- The generic side still depends on the fresh dimension. In its
-- exterior guard, the nested cap is known to be at an endpoint.
#guard checkStructural (liftProfile ([(0, true)] : Profile 1)) moving stationary
#guard !(checkStructural [] moving stationary)
#guard !(checkTyped comparedBox)
#guard checkStructuralTyped comparedBox

private def readsFullSide : Bool :=
  match checkObserveStructural [(0, true)] comparedBox with
  | none => false
  | some result => checkStructural [(0, true)] result.result cap

#guard readsFullSide

private def splitFace : CubeSub 1 2 := fun _ => .join (.literal 0 true) (.literal 1 false)

#guard checkStructuralTyped (comparedBox.reindex splitFace)
#guard (checkObserveStructural [(1, false)] (comparedBox.reindex splitFace)).isSome

end Examples

end NatCubical.DependentVectors.RecursiveCircle
