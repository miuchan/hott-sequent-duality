import CubicalNatKan

namespace NatCubical.BoundSides

-- The new composition dimension is 0 and the varying fill parameter is 1.
private def fillConnection (d : Nat) : CubeSub (d+1) ((d+1)+1) :=
  Fin.cases (.meet (.literal 0 true) (.literal 1 true)) (fun old => .literal old.succ.succ true)

private def fillSide : System v d → System v (d+1)
  | .empty => .empty
  | .cons face line rest =>
    .cons (liftProfile face) (substituteCube (fillConnection d) line) (fillSide rest)

/-- The CCHM connection formula for a forward Nat fill. -/
def natForwardFillCode (cap : Expr v d) (side : System v d) : Expr v (d+1) :=
  let lifted := substituteCube CubeSub.weaken cap
  .box lifted (.cons [(0, false)] (substituteCube CubeSub.weaken lifted) (fillSide side))

structure CheckedNatFill (cap : Expr v d) (side : System v d) where
  line : Expr v (d+1)
  typed : Typed line
  represents : Eqn [] (natForwardFillCode cap side) line
  lower : Eqn [] (closeAt false line) cap
  upper : Eqn [] (closeAt true line) (.box cap side)
  walls : ∀ row ∈ side.entries, Eqn (liftProfile row.1) line row.2

private def checksEquation (chart : Profile d) (left right : Expr v d) : Bool :=
  checkTyped left && checkTyped right && checkEqn chart left right

private theorem checksEquation_iff (chart : Profile d) (left right : Expr v d) :
    checksEquation chart left right = true ↔ Eqn chart left right :=
  checkEqn_raw_iff chart left right

/-- Check the generated formula and return its prepared line with all
    lower, upper and open wall equations. -/
def checkNatForwardFill (cap : Expr v d) (side : System v d) :
    Option (CheckedNatFill cap side) :=
  let raw := natForwardFillCode cap side
  let ready := prepareUniform raw
  if valid : checkTyped raw = true ∧ checksEquation [] (closeAt false ready) cap = true ∧
      checksEquation [] (closeAt true ready) (.box cap side) = true ∧
      side.entries.all (fun row => checksEquation (liftProfile row.1) ready row.2) = true then
    let equation := prepareUniform_sound raw ((checkTyped_iff raw).mp valid.1) []
    some ⟨ready, equation.typed.right, equation, (checksEquation_iff _ _ _).mp valid.2.1,
      (checksEquation_iff _ _ _).mp valid.2.2.1,
      fun row member => (checksEquation_iff _ _ _).mp (List.all_eq_true.mp valid.2.2.2 row member)⟩
  else none

theorem checkNatForwardFill_isSome_iff (cap : Expr v d) (side : System v d) :
    (checkNatForwardFill cap side).isSome = true ↔
      let raw := natForwardFillCode cap side
      let ready := prepareUniform raw
      Typed raw ∧ Eqn [] (closeAt false ready) cap ∧ Eqn [] (closeAt true ready) (.box cap side) ∧
        ∀ row ∈ side.entries, Eqn (liftProfile row.1) ready row.2 := by
  simp only [checkNatForwardFill, checkTyped_iff, checksEquation_iff, List.all_eq_true]
  split
  · rename_i valid
    exact ⟨fun _ => by simpa only [checkTyped_iff, checksEquation_iff, List.all_eq_true] using valid, fun _ => rfl⟩
  · rename_i rejected
    constructor
    · intro impossible
      cases impossible
    · intro valid
      exact (rejected (by simpa only [checkTyped_iff, checksEquation_iff, List.all_eq_true] using valid)).elim

end NatCubical.BoundSides

namespace NatCubical.DependentVectors

open BoundSides (Covers CubeSub Eqn Expr Profile System Typed liftProfile)
open SimpleFunctions (OpenNativeCode RelatedValuationsWith SimpleEq SymbolicValuation Ty reifyOpenNat singleChart)

structure NatFirstFill {box : NatKanBox v d} (checked : CheckedNatKan box) where
  line : NatCodeTerm v (d+1)
  lower : SimpleEq [] (line.reindex (CubeSub.close false)) box.cap
  upper : SimpleEq [] (line.reindex (CubeSub.close true)) checked.term
  walls : ∀ row ∈ box.rows, SimpleEq (liftProfile row.face) line row.line

private theorem nativeEndpoint {code : OpenNativeCode v (d+1)} {other : OpenNativeCode v d}
    (side : Bool) (related : Eqn [] (BoundSides.closeAt side code.code) other.code) :
    SimpleEq [] (code.term.reindex (CubeSub.close side)) other.term := by
  have compared : Eqn [] (BoundSides.substituteCube (CubeSub.close side) code.code) other.code := by
    rw [← CubeSub.close_fromBasic, BoundSides.substituteCube_fromBasic]
    exact related
  exact SimpleEq.payload compared _

def CheckedNatKan.forwardFill {box : NatKanBox v d} (checked : CheckedNatKan box) :
    Option (NatFirstFill checked) := do
  let fill ← BoundSides.checkNatForwardFill (reifyOpenNat box.cap).code box.nativeSide
  let line : OpenNativeCode v (d+1) := ⟨fill.line, fill.typed⟩
  return ⟨line.term,
    (nativeEndpoint (code := line) (other := reifyOpenNat box.cap) false fill.lower).trans
      (SimpleFunctions.reifyOpenNat_simpleEq [] box.cap).symm,
    nativeEndpoint (code := line) (other := checked.native) true fill.upper,
    fun row member => (SimpleEq.payload (fill.walls _ (NatKanBox.nativeSide_member member)) _).trans
      (SimpleFunctions.reifyOpenNat_simpleEq _ row.line).symm⟩

structure NatSigmaKanInput {v d : Nat} (first : NatKanBox v d)
    (context : LocalContext (List.replicate v .nat) (d+1)) (body : Family (.nat :: List.replicate v .nat) (d+1)) where
  cap : LocalTerm (List.replicate v .nat) d (context.reindex (CubeSub.close false))
    ((body.reindex (CubeSub.close false)).instantiate first.cap)
  sides : (row : NatKanRow v d) → row ∈ first.rows →
    LocalTerm (List.replicate v .nat) (d+1) context (body.instantiate row.line)

structure NatSigmaKanBoundaries {first : NatKanBox v d} (input : NatSigmaKanInput first context body) : Type where
  lower : ∀ row (member : row ∈ first.rows), LocalChartComparison row.face input.cap
    ((input.sides row member).reindex (CubeSub.close false))
  overlaps : ∀ left (inLeft : left ∈ first.rows) right (inRight : right ∈ first.rows),
    LocalChartComparison (liftProfile (left.face ++ right.face)) (input.sides left inLeft) (input.sides right inRight)

def checkNatSigmaBoundaries {first : NatKanBox v d} (input : NatSigmaKanInput first context body)
    (ordinary : NatContext (List.replicate v .nat)) : Option (NatSigmaKanBoundaries input) :=
  let lower (row : { row // row ∈ first.rows }) :=
    checkLocalChartConversion ordinary row.val.face input.cap
      ((input.sides row.val row.property).reindex (CubeSub.close false))
  let overlap (left right : { row // row ∈ first.rows }) :=
    checkLocalChartConversion ordinary (liftProfile (left.val.face ++ right.val.face))
      (input.sides left.val left.property) (input.sides right.val right.property)
  if checkedLower : first.rows.attach.all (fun row => (lower row).isSome) = true then
    if checkedSides : first.rows.attach.all (fun left =>
        first.rows.attach.all (fun right => (overlap left right).isSome)) = true then
      some ⟨fun row member =>
          ((lower ⟨row, member⟩).get (List.all_eq_true.mp checkedLower _ (by simp))).down,
        fun left inLeft right inRight =>
          ((overlap ⟨left, inLeft⟩ ⟨right, inRight⟩).get
            (List.all_eq_true.mp (List.all_eq_true.mp checkedSides _ (by simp)) _ (by simp))).down⟩
    else none
  else none

/-- A true dependent pair whose second field is typed at the first index. -/
structure NatSigmaElement (context : LocalContext (List.replicate v .nat) d)
    (body : Family (.nat :: List.replicate v .nat) d) where
  first : NatCodeTerm v d
  second : ConvertedLocalTerm [] context (body.instantiate first)

def NatSigmaKanInput.capAlongFill {first : NatKanBox v d} {checked : CheckedNatKan first}
    (input : NatSigmaKanInput first context body) (fill : NatFirstFill checked) :
    ConvertedLocalTerm [] (context.reindex (CubeSub.close false))
      ((body.instantiate fill.line).reindex (CubeSub.close false)) :=
  ⟨_, input.cap, by
    rw [Family.instantiate_reindex]
    exact (FamilyEq.refl [] _).instantiate fill.lower.symm⟩

def NatSigmaKanInput.wallAlongFill {first : NatKanBox v d} {checked : CheckedNatKan first}
    (input : NatSigmaKanInput first context body) (fill : NatFirstFill checked)
    (row : NatKanRow v d) (member : row ∈ first.rows) :
    ConvertedLocalTerm (liftProfile row.face) context (body.instantiate fill.line) :=
  ⟨_, input.sides row member, (FamilyEq.refl _ _).instantiate (fill.walls row member).symm⟩

def NatSigmaKanInput.pairAtTop {first : NatKanBox v d} {checked : CheckedNatKan first}
    (_input : NatSigmaKanInput first context body) (fill : NatFirstFill checked)
    (computed : ConvertedLocalTerm [] (context.reindex (CubeSub.close true))
      ((body.instantiate fill.line).reindex (CubeSub.close true))) :
    NatSigmaElement (context.reindex (CubeSub.close true)) (body.reindex (CubeSub.close true)) where
  first := checked.term
  second :=
    ⟨computed.inferred, computed.term, computed.conversion.trans (by
      rw [Family.instantiate_reindex]
      exact (FamilyEq.refl [] _).instantiate fill.upper)⟩

theorem NatSigmaKanInput.pairAtTop_second_value {first : NatKanBox v d} {checked : CheckedNatKan first}
    (input : NatSigmaKanInput first context body) (fill : NatFirstFill checked)
    (computed : ConvertedLocalTerm [] (context.reindex (CubeSub.close true))
      ((body.instantiate fill.line).reindex (CubeSub.close true)))
    (valid : CCHMGeometry.Consistent (BoundSides.signed ([] : Profile d)))
    (numbers : Fin w → Nat) (ordinary : SymbolicValuation w d (List.replicate v .nat))
    (locals : LocalValuation numbers ordinary (context.reindex (CubeSub.close true)))
    (stable : RelatedValuationsWith (singleChart d) [] ordinary ordinary) :
    HEq ((input.pairAtTop fill computed).second.eval valid numbers ordinary locals stable)
      (computed.eval valid numbers ordinary locals stable) := by
  unfold ConvertedLocalTerm.eval NatSigmaKanInput.pairAtTop
  exact (cast_heq _ _).trans (cast_heq _ _).symm

/-- The second component handler receives the actual converted cap and
    all converted walls over the filled first-component line. -/
def NatSigmaKanInput.compose {first : NatKanBox v d} {checked : CheckedNatKan first}
    (input : NatSigmaKanInput first context body) (boundaries : NatSigmaKanBoundaries input)
    (fill : NatFirstFill checked)
    (secondKan : NatSigmaKanBoundaries input → ConvertedLocalTerm [] (context.reindex (CubeSub.close false))
        ((body.instantiate fill.line).reindex (CubeSub.close false)) →
      ((row : NatKanRow v d) → row ∈ first.rows → ConvertedLocalTerm (liftProfile row.face) context
        (body.instantiate fill.line)) →
      Option (ConvertedLocalTerm [] (context.reindex (CubeSub.close true))
        ((body.instantiate fill.line).reindex (CubeSub.close true)))) :
    Option (NatSigmaElement (context.reindex (CubeSub.close true)) (body.reindex (CubeSub.close true))) :=
  (secondKan boundaries (input.capAlongFill fill) (input.wallAlongFill fill)).map (input.pairAtTop fill)

def NatSigmaKanInput.fullWallAtTop {first : NatKanBox v d} {checked : CheckedNatKan first}
    (input : NatSigmaKanInput first context body) (fill : NatFirstFill checked)
    (row : NatKanRow v d) (member : row ∈ first.rows) (full : Covers [] row.face) :
    ConvertedLocalTerm [] (context.reindex (CubeSub.close true))
      ((body.instantiate fill.line).reindex (CubeSub.close true)) := by
  let moved := input.wallAlongFill fill row member
  have empty : row.face = [] := List.eq_nil_iff_forall_not_mem.mpr fun literal member => by
    exact List.not_mem_nil (full literal member)
  refine ⟨moved.inferred.reindex (CubeSub.close true), moved.term.reindex (CubeSub.close true), ?_⟩
  apply moved.conversion.reindex
  rw [empty]
  exact ⟨[], List.mem_cons_self, BoundSides.covers_empty []⟩

/-- At full exterior extent both projections use the same selected wall. -/
def NatSigmaKanInput.composeFullWall {first : NatKanBox v d} {checked : CheckedNatKan first}
    (input : NatSigmaKanInput first context body) (_boundaries : NatSigmaKanBoundaries input)
    (fill : NatFirstFill checked) :
    Option (NatSigmaElement (context.reindex (CubeSub.close true)) (body.reindex (CubeSub.close true))) :=
  match selected : first.chooseSide [] with
  | none => none
  | some row =>
    have covers : BoundSides.coversB [] row.face = true :=
      List.find?_some (p := fun entry : NatKanRow v d => BoundSides.coversB [] entry.face) (a := row) selected
    some (input.pairAtTop fill (input.fullWallAtTop fill row
      (List.mem_of_find?_eq_some selected) ((BoundSides.coversB_iff _ _).mp covers)))

namespace Examples

private def movingWalls : System 1 2 :=
  .cons [(0, false)] (.var 0) (.cons [(0, true)] (.var 0) .empty)

private def movingLine : Expr 1 2 := .box (.var 0) movingWalls

private theorem movingLine_typed : Typed movingLine := by
  have values (row : Profile 2 × Expr 1 3) (member : row ∈ movingWalls.entries) : row.2 = .var 0 := by
    simp only [movingWalls, System.entries, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> rfl
  refine .box (.var 0) ?_ ?_ ?_ ?_ ?_
  · intro row member
    rw [values row member]
    exact .var 0
  · intro row member
    rw [values row member]
    exact .var 0
  · intro row member
    rw [values row member]
    exact .var 0
  · intro row member
    rw [values row member]
    exact .refl (.var 0)
  · intro left inLeft right inRight
    rw [values left inLeft, values right inRight]
    exact .refl (.var 0)

private def openBox : NatKanBox 1 1 :=
  ⟨.var .here, [⟨[(0, true)], .natOp movingLine movingLine_typed (fun _ => .var .here)⟩]⟩
private def fullBox : NatKanBox 1 0 := ⟨.var .here, [⟨[], .var .here⟩]⟩

private def vectorBody : Family [.nat, .nat] 1 := .vec (.var .here)
private def paired : NatSigmaKanInput fullBox [] vectorBody where
  cap := .replicate fullBox.cap (.inherited (.base (natSucc natZero)))
  sides row _ := .replicate row.line (.inherited (.base (natSucc natZero)))

private def badPair : NatSigmaKanInput fullBox [] vectorBody :=
  { paired with cap := .replicate fullBox.cap (.inherited (.base natZero)) }

private def filledOpenBox : Bool :=
  match checkNatKan openBox with
  | none => false
  | some checked => checked.forwardFill.isSome

private def computesPair : Bool :=
  match checkNatKan fullBox with
  | none => false
  | some checked => match checked.forwardFill with
    | none => false
    | some fill => match checkNatSigmaBoundaries paired (.extend .empty) with
      | none => false
      | some boundaries => match paired.composeFullWall boundaries fill with
        | none => false
        | some result =>
          checkFamily (.extend .empty) [] result.second.inferred
            ((vectorBody.reindex (CubeSub.close true)).instantiate result.first)

#guard filledOpenBox
#guard computesPair
#guard !(checkNatSigmaBoundaries badPair (.extend .empty)).isSome

end Examples

end NatCubical.DependentVectors
