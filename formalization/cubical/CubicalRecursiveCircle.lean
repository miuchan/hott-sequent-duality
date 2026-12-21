import CubicalCircle

namespace NatCubical.DependentVectors

open BoundSides (CubeSub Covers Profile coversB coversB_iff liftProfile signed pullCube)
open CCHMGeometry (Consistent consistentB consistentB_iff)
open SimpleFunctions (SimpleEq)

namespace RecursiveCircle

mutual
  /-- Circles with arbitrary finite nesting of homogeneous compositions. -/
  inductive Expr : Nat → Type
    | atom (value : CircleAtom d) : Expr d
    | hcomp (cap : Expr d) (rows : Rows d) : Expr d
  inductive Rows : Nat → Type
    | empty : Rows d
    | cons (face : Profile d) (line : Expr (d+1)) (tail : Rows d) : Rows d
end

deriving instance DecidableEq for Expr, Rows

def Rows.entries : Rows d → List (Profile d × Expr (d+1))
  | .empty => []
  | .cons face line tail => (face, line) :: tail.entries

mutual
  def Expr.height : Expr d → Nat
    | .atom _ => 1
    | .hcomp cap rows => max cap.height rows.height + 1
  def Rows.height : Rows d → Nat
    | .empty => 0
    | .cons _ line tail => max line.height tail.height
end

def Rows.withFaces (line : Expr (d+1)) (tail : Rows d) : List (Profile d) → Rows d
  | [] => tail
  | face :: rest => .cons face line (withFaces line tail rest)

mutual
  def Expr.reindex (sub : CubeSub d e) : Expr d → Expr e
    | .atom value => .atom (value.reindex sub)
    | .hcomp cap rows => .hcomp (cap.reindex sub) (rows.reindex sub)
  def Rows.reindex (sub : CubeSub d e) : Rows d → Rows e
    | .empty => .empty
    | .cons face line tail =>
      Rows.withFaces (line.reindex sub.lift) (tail.reindex sub) (pullCube sub face)
end

def Expr.endpoint (term : Expr (d+1)) (side : Bool) : Expr d :=
  term.reindex (CubeSub.close side)

private theorem Rows.withFaces_height (line : Expr (d+1)) (tail : Rows d) (faces : List (Profile d)) :
    (withFaces line tail faces).height ≤ max line.height tail.height := by
  induction faces with
  | nil => exact Nat.le_max_right _ _
  | cons _ rest ih =>
    exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, ih⟩

mutual
  theorem Expr.reindex_height (term : Expr d) (sub : CubeSub d e) : (term.reindex sub).height ≤ term.height :=
    match term with
    | .atom _ => Nat.le_refl _
    | .hcomp cap rows =>
      Nat.succ_le_succ (Nat.max_le.mpr
        ⟨Nat.le_trans (cap.reindex_height sub) (Nat.le_max_left _ _),
          Nat.le_trans (rows.reindex_height sub) (Nat.le_max_right _ _)⟩)
  termination_by structural term

  theorem Rows.reindex_height (rows : Rows d) (sub : CubeSub d e) : (rows.reindex sub).height ≤ rows.height :=
    match rows with
    | .empty => Nat.le_refl _
    | .cons face line tail =>
      Nat.le_trans (Rows.withFaces_height (line.reindex sub.lift) (tail.reindex sub) (pullCube sub face))
        (Nat.max_le.mpr ⟨Nat.le_trans (line.reindex_height sub.lift) (Nat.le_max_left _ _),
          Nat.le_trans (tail.reindex_height sub) (Nat.le_max_right _ _)⟩)
  termination_by structural rows
end

private theorem Rows.line_height (rows : Rows d) (branch : Profile d × Expr (d+1))
    (member : branch ∈ rows.entries) : branch.2.height ≤ rows.height :=
  match rows with
  | .empty => nomatch member
  | .cons face line tail => by
    simp only [entries, List.mem_cons] at member
    rcases member with rfl | rest
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (tail.line_height branch rest) (Nat.le_max_right _ _)
termination_by structural rows

theorem line_lt_box {cap : Expr d} {rows : Rows d} {branch : Profile d × Expr (d+1)}
    (member : branch ∈ rows.entries) : branch.2.height < (Expr.hcomp cap rows).height :=
  Nat.lt_succ_of_le (Nat.le_trans (rows.line_height branch member) (Nat.le_max_right _ _))

theorem endpoint_lt_box {cap : Expr d} {rows : Rows d} {branch : Profile d × Expr (d+1)}
    (member : branch ∈ rows.entries) (side : Bool) : (branch.2.endpoint side).height < (Expr.hcomp cap rows).height :=
  Nat.lt_of_le_of_lt (branch.2.reindex_height (CubeSub.close side)) (line_lt_box member)

/-- The conservative boundary comparison observes atomic endpoints but
    compares non-atomic recursive boxes by their written syntax. -/
def boundaryCode (chart : Profile d) (term : Expr d) : Expr d :=
  if consistentB (signed chart) then
    match term with
    | .atom value => .atom (value.observe chart)
    | .hcomp cap rows => .hcomp cap rows
  else .atom .base

def BoundaryEq (chart : Profile d) (left right : Expr d) : Prop :=
  boundaryCode chart left = boundaryCode chart right

def checkBoundary (chart : Profile d) (left right : Expr d) : Bool :=
  decide (boundaryCode chart left = boundaryCode chart right)

theorem checkBoundary_iff (chart : Profile d) (left right : Expr d) :
    checkBoundary chart left right = true ↔ BoundaryEq chart left right := by
  simp only [checkBoundary, BoundaryEq, decide_eq_true_eq]

/-- Check every recursive line and both of its actual endpoint
    specializations before checking lower and whole-overlap equations. -/
def checkTyped (term : Expr d) : Bool :=
  match term with
  | .atom _ => true
  | .hcomp cap rows =>
    (checkTyped cap &&
      rows.entries.attach.all (fun row =>
        (checkTyped row.val.2 && (checkTyped (row.val.2.endpoint false) && checkTyped (row.val.2.endpoint true))) &&
          checkBoundary row.val.1 cap (row.val.2.endpoint false))) &&
      rows.entries.all (fun left => rows.entries.all (fun right =>
        checkBoundary (liftProfile (left.1 ++ right.1)) left.2 right.2))
termination_by term.height
decreasing_by
  · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
  · exact line_lt_box row.property
  · exact endpoint_lt_box row.property false
  · exact endpoint_lt_box row.property true

def Typed (term : Expr d) : Prop := checkTyped term = true

theorem typed_atom (value : CircleAtom d) : Typed (Expr.atom value) := by
  exact checkTyped.eq_def _

theorem typed_hcomp_iff (cap : Expr d) (rows : Rows d) :
    Typed (.hcomp cap rows) ↔
      (Typed cap ∧ ∀ row ∈ rows.entries,
        (Typed row.2 ∧ Typed (row.2.endpoint false) ∧ Typed (row.2.endpoint true)) ∧
          BoundaryEq row.1 cap (row.2.endpoint false)) ∧
      (∀ left ∈ rows.entries, ∀ right ∈ rows.entries, BoundaryEq (liftProfile (left.1 ++ right.1)) left.2 right.2) := by
  unfold Typed
  rw [checkTyped.eq_def]
  simp only [Bool.and_eq_true, List.all_eq_true, checkBoundary_iff]
  constructor
  · rintro ⟨⟨typedCap, sides⟩, overlaps⟩
    exact ⟨⟨typedCap, fun row member => sides ⟨row, member⟩ (List.mem_attach _ _)⟩, overlaps⟩
  · rintro ⟨⟨typedCap, sides⟩, overlaps⟩
    exact ⟨⟨typedCap, fun row _ => sides row.val row.property⟩, overlaps⟩

inductive Equation {d : Nat} (chart : Profile d) : Expr d → Expr d → Prop
  | refl {term} : Typed term → Equation chart term term
  | atom : CircleAtomEq chart left right → Equation chart (.atom left) (.atom right)
  | empty : ¬ Consistent (signed chart) → Typed left → Typed right → Equation chart left right
  | full (valid : Typed (.hcomp cap rows)) {wall : Profile d × Expr (d+1)}
      (member : wall ∈ rows.entries) (active : Covers chart wall.1) :
      Equation chart (.hcomp cap rows) (wall.2.endpoint true)
  | symm : Equation chart left right → Equation chart right left
  | trans : Equation chart first middle → Equation chart middle last → Equation chart first last

private theorem boundaryCode_sound (chart : Profile d) (term : Expr d) (valid : Typed term) :
    Equation chart term (boundaryCode chart term) := by
  cases consistency : consistentB (signed chart) with
  | false =>
    simp only [boundaryCode, consistency, Bool.false_eq_true, ite_false]
    exact .empty (fun consistent => by simpa [consistency] using (consistentB_iff _).mpr consistent)
      valid (typed_atom .base)
  | true =>
    cases term with
    | atom value =>
      simp only [boundaryCode, consistency, ite_true]
      exact .atom (value.observe_sound chart)
    | hcomp cap rows =>
      simp only [boundaryCode, consistency, ite_true]
      exact .refl valid

theorem BoundaryEq.sound {chart : Profile d} {left right : Expr d} (same : BoundaryEq chart left right)
    (leftTyped : Typed left) (rightTyped : Typed right) : Equation chart left right :=
  (boundaryCode_sound chart left leftTyped).trans (same.symm ▸ (boundaryCode_sound chart right rightTyped).symm)

structure Observation (chart : Profile d) (term : Expr d) where
  result : Expr d
  typed : Typed result
  sound : Equation chart term result

/-- Follow a full side recursively, with each specialization lowering
    the height. Preserve the checked recursive box in the dormant case. -/
def observe (chart : Profile d) (term : Expr d) (valid : Typed term) : Observation chart term :=
  match term with
  | .atom value => ⟨.atom (value.observe chart), typed_atom _, .atom (value.observe_sound chart)⟩
  | .hcomp cap rows =>
    match chosen : rows.entries.find? (fun row => coversB chart row.1) with
    | none => ⟨.hcomp cap rows, valid, .refl valid⟩
    | some wall =>
      have member := List.mem_of_find?_eq_some chosen
      have retained := (typed_hcomp_iff cap rows).mp valid
      have active := (coversB_iff _ _).mp
        (List.find?_some (p := fun entry : Profile d × Expr (d+1) => coversB chart entry.1) chosen)
      let upper := observe chart (wall.2.endpoint true) (retained.1.2 wall member).1.2.2
      ⟨upper.result, upper.typed, (Equation.full valid member active).trans upper.sound⟩
termination_by term.height
decreasing_by exact endpoint_lt_box member true

def checkObserve (chart : Profile d) (term : Expr d) : Option (Observation chart term) :=
  if valid : checkTyped term = true then some (observe chart term valid) else none

theorem observe_full_side (chart : Profile d) {cap : Expr d} {rows : Rows d} (valid : Typed (.hcomp cap rows))
    {wall : Profile d × Expr (d+1)} (member : wall ∈ rows.entries) (active : Covers chart wall.1) :
    Equation chart (observe chart (.hcomp cap rows) valid).result (wall.2.endpoint true) :=
  (observe chart (.hcomp cap rows) valid).sound.symm.trans (.full valid member active)

mutual
  /-- Translate every constructor. Each target hcomp is independently
      checked in the native Nat calculus. -/
  def foldNat (methods : CircleNatMethods v d) (term : Expr d) : Option (NatCodeTerm v d) :=
    match term with
    | .atom value => some (methods.foldAtom value)
    | .hcomp cap rows => do
      let targetCap ← foldNat methods cap
      let targetRows ← foldNatRows (methods.reindex CubeSub.weaken) rows
      let checked ← checkNatKan ⟨targetCap, targetRows⟩
      return checked.term
  termination_by structural term

  def foldNatRows (methods : CircleNatMethods v (d+1)) (rows : Rows d) : Option (List (NatKanRow v d)) :=
    match rows with
    | .empty => some []
    | .cons face line tail => do
      let current ← foldNat methods line
      let remaining ← foldNatRows methods tail
      return ⟨face, current⟩ :: remaining
  termination_by structural rows
end

/-- Validate the source tree, then compile the recursive elimination and
    normalize its checked Nat result in the requested chart. -/
def eliminateNat (methods : CircleNatMethods v d) (chart : Profile d) (term : Expr d) : Option (NatCodeTerm v d) :=
  if checkTyped term then
    (foldNat methods term).map fun target =>
      let reified := SimpleFunctions.reifyOpenNat target
      (⟨BoundSides.chartValue chart reified.code,
        (BoundSides.chartValue_sound chart reified.typed).typed.right⟩ : SimpleFunctions.OpenNativeCode v d).term
  else none

theorem foldNat_hcomp (methods : CircleNatMethods v d) (cap : Expr d) (rows : Rows d)
    {targetCap : NatCodeTerm v d} {targetRows : List (NatKanRow v d)}
    (foldedCap : foldNat methods cap = some targetCap)
    (foldedRows : foldNatRows (methods.reindex CubeSub.weaken) rows = some targetRows)
    (checked : CheckedNatKan ⟨targetCap, targetRows⟩) :
    foldNat methods (.hcomp cap rows) = some checked.term := by
  have accepted := (BoundSides.checkTyped_iff _).mpr checked.typed
  rw [foldNat, foldedCap, foldedRows]
  change (checkNatKan ⟨targetCap, targetRows⟩).bind (fun compiled => some compiled.term) = some checked.term
  simp only [checkNatKan, accepted, dite_true]
  rfl

theorem foldNatRows_wholeLine (methods : CircleNatMethods v (d+1)) (rows : Rows d)
    {targetRows : List (NatKanRow v d)} (folded : foldNatRows methods rows = some targetRows)
    {wall : Profile d × Expr (d+1)} (member : wall ∈ rows.entries) :
    ∃ line : NatCodeTerm v (d+1), foldNat methods wall.2 = some line ∧
      (⟨wall.1, line⟩ : NatKanRow v d) ∈ targetRows :=
  match rows with
  | .empty => nomatch member
  | .cons face line tail => by
    rw [foldNatRows] at folded
    cases first : foldNat methods line with
    | none => simp [first, Option.bind] at folded
    | some result =>
      cases rest : foldNatRows methods tail with
      | none => simp [first, rest, Option.bind] at folded
      | some results =>
        simp only [first, rest] at folded
        cases folded
        simp only [Rows.entries, List.mem_cons] at member
        rcases member with rfl | later
        · exact ⟨result, first, List.mem_cons_self⟩
        · obtain ⟨compiled, accepted, inTail⟩ := foldNatRows_wholeLine methods tail rest later
          exact ⟨compiled, accepted, List.mem_cons_of_mem _ inTail⟩
termination_by structural rows

/-- If the target box passes its checks, the full-side result is the
    closed upper endpoint of the recursively compiled whole source line. -/
theorem foldNat_full_side (methods : CircleNatMethods v d) (rows : Rows d)
    {targetCap : NatCodeTerm v d} {targetRows : List (NatKanRow v d)}
    (foldedRows : foldNatRows (methods.reindex CubeSub.weaken) rows = some targetRows)
    (checked : CheckedNatKan ⟨targetCap, targetRows⟩)
    {wall : Profile d × Expr (d+1)} (member : wall ∈ rows.entries) {chart : Profile d}
    (visible : Covers chart wall.1) :
    ∃ line : NatCodeTerm v (d+1),
      foldNat (methods.reindex CubeSub.weaken) wall.2 = some line ∧
        SimpleEq chart (checked.normalized chart).term (line.reindex (CubeSub.close true)) := by
  obtain ⟨line, folded, retained⟩ := foldNatRows_wholeLine _ rows foldedRows member
  exact ⟨line, folded, checked.normalize_full_side retained visible⟩

theorem eliminateNat_sound (methods : CircleNatMethods v d) (chart : Profile d)
    {term : Expr d} (valid : Typed term) {compiled : NatCodeTerm v d}
    (folded : foldNat methods term = some compiled) :
    ∃ value, eliminateNat methods chart term = some value ∧ SimpleEq chart compiled value := by
  let reified := SimpleFunctions.reifyOpenNat compiled
  have normalized := BoundSides.chartValue_sound chart reified.typed
  let result : SimpleFunctions.OpenNativeCode v d := ⟨_, normalized.typed.right⟩
  refine ⟨result.term, ?_, (SimpleFunctions.reifyOpenNat_simpleEq chart compiled).trans
    (SimpleEq.payload normalized (fun index => .var (SimpleFunctions.natVar index)))⟩
  have accepted : checkTyped term = true := valid
  simp only [eliminateNat, accepted, ite_true, folded, Option.map_some]
  rfl

theorem eliminateNat_full_side (methods : CircleNatMethods v d) {cap : Expr d} {rows : Rows d}
    (valid : Typed (.hcomp cap rows)) {targetCap : NatCodeTerm v d} {targetRows : List (NatKanRow v d)}
    (foldedCap : foldNat methods cap = some targetCap)
    (foldedRows : foldNatRows (methods.reindex CubeSub.weaken) rows = some targetRows)
    (checked : CheckedNatKan ⟨targetCap, targetRows⟩)
    {wall : Profile d × Expr (d+1)} (member : wall ∈ rows.entries) {chart : Profile d}
    (visible : Covers chart wall.1) :
    ∃ value line, eliminateNat methods chart (.hcomp cap rows) = some value ∧
      foldNat (methods.reindex CubeSub.weaken) wall.2 = some line ∧
      SimpleEq chart value (line.reindex (CubeSub.close true)) := by
  obtain ⟨value, returned, comparison⟩ := eliminateNat_sound methods chart valid
    (foldNat_hcomp methods cap rows foldedCap foldedRows checked)
  obtain ⟨line, folded, boundary⟩ := foldNat_full_side methods rows foldedRows checked member visible
  exact ⟨value, line, returned, folded,
    comparison.symm.trans ((checked.normalize_sound chart).trans boundary)⟩

namespace Examples

private def inner : Expr 2 :=
  .hcomp (.atom (.loop (.literal 0 true)))
    (.cons [(0, true)] (.atom (.loop (.literal 0 true))) .empty)

private def outer : Expr 1 :=
  .hcomp (inner.endpoint false) (.cons [(0, true)] inner .empty)

private def computesBase (term : Expr d) (chart : Profile d) : Bool :=
  match checkObserve chart term with
  | some result =>
    match result.result with
    | .atom .base => true
    | _ => false
  | none => false

private def remainsBox (term : Expr d) (chart : Profile d) : Bool :=
  match checkObserve chart term with
  | some result =>
    match result.result with
    | .hcomp _ _ => true
    | _ => false
  | none => false

#guard checkTyped outer
#guard computesBase outer [(0, true)]
#guard remainsBox outer []
#guard !(checkTyped (.hcomp (.atom .base) (.cons [(0, true)] inner .empty)))

private def signFlip : CubeSub 1 1 := fun _ => .literal 0 false

#guard computesBase (outer.reindex signFlip) [(0, false)]

private def point : NatCodeTerm 1 1 := .var .here
private def loop : NatCodeTerm 1 2 := .var .here

private def nestedEliminates : Bool :=
  match checkCircleNatMethods point loop with
  | none => false
  | some methods =>
    match eliminateNat methods [(0, true)] outer with
    | none => false
    | some result => SimpleFunctions.checkOpenNativeEqn [(0, true)] result point

#guard nestedEliminates

end Examples

end RecursiveCircle

end NatCubical.DependentVectors
