import CubicalSignatureNativeDisplayedTableSupport
import CubicalSignatureNativePrefixDirectedRecursiveObjects
import CubicalSignatureNativeGuardedCellCorners

namespace NatCubical.Glue.Sections.SignatureNativeTableContinuityObstruction

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open SignatureNativePrefixRecursiveCellTower.Directed (Diagram)
open SignatureNativeDisplayedTableSupport (typeNames universalSlots body coordinate)
open SignatureNativePrefixRawArityMonos (table)
open SignatureNativeArityMotionTables (Tables)
open DependentProduct (Section evaluate)
open PrincipalMatching (OrdinalShape)

universe u

noncomputable section

variable (O : OrdinalShape.{u})

private abbrev Base : Context.{u} := onePoint.{u+1}
private abbrev query := universalSlots.{u}.projection
private abbrev arity := table query (body Base) (coordinate Base)

private def discrete (T : Type u) : Context.{u} where
  At _ := ULift.{u+1,u} T
  restrict point _ := point
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

private def over (T : Type u) : Object Base :=
  ⟨discrete T, ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩⟩

private def mapValues {S T : Type u} (send : S → T) : Move (over S) (over T) :=
  ⟨⟨fun point => ⟨send point.down⟩, fun _ _ => rfl⟩, rfl⟩

private def stages (start : O.Index) : Diagram Base (O.directed start) where
  objects cut := over (O.Closed cut)
  move step := mapValues fun point => ⟨point.val, O.before_trans point.property step⟩
  move_id _ := rfl
  move_comp _ _ := rfl

private def intoAll (start : O.Index) : (stages O start).Cone (over O.Index) where
  leg _ := mapValues Subtype.val
  law _ := rfl

private theorem isColimit (start : O.Index) : (intoAll O start).Pointwise where
  represented point := ⟨point.down, ⟨⟨point.down, O.before_refl point.down⟩⟩, rfl⟩
  equalized {a b _} first next same := by
    obtain ⟨c, fromA, fromB⟩ := (O.directed start).upper a b
    refine ⟨c, fromA, fromB, congrArg ULift.up (Subtype.ext ?_)⟩
    exact congrArg ULift.down same

private abbrev coordinateType : typeNames.{u}.At 0 := O.Index

private def diagonalTable : (Tables query ((coordinate Base).map (over O.Index))).At 0 :=
  ⟨coordinateType O, {
    apply _ slot fits := (⟨cast fits slot.2⟩, slot)
    atArgument _ _ _ := rfl
    natural _ _ _ _ _ := rfl
    congruent _ _ _ _ := rfl }⟩

/-- The full colimit has the table returning every ordinal label at
its matching original external argument. -/
private def diagonal : (arity.obj (over O.Index)).total.At 0 := by
  refine ⟨((PUnit.unit, coordinateType O), diagonalTable O), ?_⟩
  apply Sigma.ext rfl
  apply heq_of_eq
  apply Section.ext
  intro e sub slot fits
  rfl

private theorem evaluate_equal {X : Object Base} {left right : (Tables query ((coordinate Base).map X)).At 0}
    (same : left = right) (slot : universalSlots.{u}.total.At 0)
    (atLeft : query.apply slot = left.1) (atRight : query.apply slot = right.1) :
    evaluate left slot atLeft = evaluate right slot atRight := by
  cases same
  rfl

/-- The actual native recursive table fails to preserve an actual
directed colimit. Its diagonal table has no representative in any
stage of the chain of bounded initial segments. -/
theorem fails_continuity (start : O.Index) (noLast : ∀ cut, ∃ later, O.before cut later) :
    (intoAll O start).Pointwise ∧ ¬ ((intoAll O start).map arity).Pointwise := by
  refine ⟨isColimit O start, ?_⟩
  intro continuous
  obtain ⟨cut, point, found⟩ := continuous.represented (diagonal O)
  obtain ⟨later, strict⟩ := noLast cut
  let slot : universalSlots.{u}.total.At 0 := ⟨coordinateType O, later⟩
  let moved := (((intoAll O start).map arity).leg cut).val.apply point
  have tables : moved.val.2 = diagonalTable O := congrArg (fun value => value.val.2) found
  have named : query.apply slot = point.val.2.1 := (congrArg Sigma.fst tables).symm
  have reads := evaluate_equal tables slot named rfl
  let old := evaluate point.val.2 slot named
  have keep : old.1.down.val = later := congrArg (fun value => value.1.down) reads
  have bound : O.atOrBefore later cut := keep ▸ old.1.down.property
  rcases bound with same | reverse
  · exact O.no_self cut (same ▸ strict)
  · exact O.no_self cut (O.trans strict reverse)

end
end NatCubical.Glue.Sections.SignatureNativeTableContinuityObstruction
