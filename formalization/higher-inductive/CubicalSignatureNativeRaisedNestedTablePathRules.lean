import CubicalSignatureNativeRaisedStructuralPathRules
import CubicalSignatureNativeRaisedStructuralTableRules

namespace NatCubical.Glue.Sections.SignatureNativeRaisedNestedTablePathRules

open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanSmallness (raised raisedMap)
open SignatureNativeRaisedTableSupport (raiseObject)
open SignatureNativeRaisedStructuralCharts (carrier)
open SignatureNativeRaisedStructuralComparisons
  (thenComparison composition_reads forgetParameter forgetParameter_reads endpoint endpoint_reads)
open SignatureNativeRaisedStructuralGuards (ComparisonMatch faceUp parameter_product_matches)
open SignatureNativeRaisedGeneratedSupport (Promotion)
open SignatureNativeRaisedStructuralRule (Rule)
open SignatureNativeRaisedStructuralTableRules
  (selectBody selectUp selectUp_typed selected_body_reads selectedExternalRule)
open SignatureNativeRaisedStructuralPathRules (signedPath)
open SignatureNativeRaisedStructuralRecursiveKan (selected selectedKan selectedOutgoing)
open SignatureNativePrefixRecursiveCellTower (Object Endofunctor)
open SignatureNativePrefixRawArityMonos (Comparison variableArity vertical parameterArity parameter table tableParameter)
open SignatureNativePrefixRecursiveFixedGuards (Parameter guard)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativeGeneratedRawArities (Generated)
open SignatureNativePathInputExactness (verticalEndpoint)

universe u

noncomputable section

section GlobalSelection

variable {A K Q : Context.{u}} {F : Endofunctor A} (q : Map Q K) (slots : Parameter F Q)
  (select : Map K Q) (typed : select.thenMap q = Map.identityMap K)

private def fullFace (K : Context.{u}) : CofibrantParameterFace Cofibrations.original K where
  extent _ := Extent.formula .top
  pull _ sub := Extent.formula_pull .top sub
  allows _ := ⟨.top, rfl⟩
  test _ _ := isTrue rfl

private def intoFull (face : CofibrantParameterFace Cofibrations.original K)
    (holds : ∀ {d} (point : K.At d), face.Holds point) :
    Comparison (table q F slots) (guard (table q F slots) (tableParameter q F slots) face) where
  value X := ⟨⟨fun point => ⟨point, holds ((tableParameter q F slots).map X |>.apply point)⟩,
    fun _ _ => rfl⟩, rfl⟩
  natural _ := rfl

include typed in
private theorem typedOnFull :
    ((inclusion (fullFace K)).thenMap select).thenMap q = inclusion (fullFace K) :=
  congrArg (inclusion (fullFace K)).thenMap typed

/-- A global section of the original external slot map evaluates a
recursive table at that actual slot without imposing a face restriction. -/
def globalBody : Comparison (table q F slots) F :=
  thenComparison (intoFull q slots (fullFace K) (fun _ => rfl))
    (selectBody q slots (fullFace K) ((inclusion (fullFace K)).thenMap select) (typedOnFull q select typed))

end GlobalSelection

section PromoteGlobal

variable {A K Q : Context.{u}} {F : Endofunctor A} {original : Generated F} (body : Promotion original)
  (q : Map Q K) (select : Map K Q) (typed : select.thenMap q = Map.identityMap K)

include typed in
private theorem global_up_typed : (raisedMap select).thenMap (raisedMap q) = Map.identityMap (raised K) :=
  Map.equal_of_apply_eq fun point => congrArg ULift.up (congrArg (fun map => map.apply point.down) typed)

/-- The selected external table slot still evaluates the recursively
generated body after promotion along the literal original section. -/
theorem globalBody_reads :
    ComparisonMatch (body.externalTable q).chart (body.external Q).chart
      (globalBody q (parameter F Q) select typed)
      (globalBody (raisedMap q) (parameter body.upper (raised Q)) (raisedMap select) (global_up_typed q select typed)) := by
  let original := body.external Q
  let upper := parameter body.upper (raised Q)
  let agreement := parameter_product_matches body.chart Q
  have faceReads := selected_body_reads original q (parameter F Q) upper agreement
    (fullFace K) ((inclusion (fullFace K)).thenMap select) (typedOnFull q select typed)
  exact composition_reads (fun _ => rfl) faceReads

end PromoteGlobal

section Nested

variable {A K Q L R : Context.{u}} (inner : Map Q K) (innerSlot : Map K Q)
  (innerTyped : innerSlot.thenMap inner = Map.identityMap K) (outer : Map R L)
  (face : CofibrantParameterFace Cofibrations.original L) (outerSlot : Map (faceContext face) R)
  (outerTyped : outerSlot.thenMap outer = inclusion face) (side : Bool)

private abbrev pathBody := Promotion.path A
private abbrev innerPromotion := (pathBody (A := A)).externalTable inner
private abbrev innerInput := table inner (parameterArity (vertical (A := A)) Q) (parameter vertical Q)

private def oldPath : Comparison (innerInput (A := A) inner) (variableArity A) :=
  thenComparison (globalBody inner (parameter vertical Q) innerSlot innerTyped)
    (thenComparison (forgetParameter vertical Q) (endpoint A side))

private def nextPath : Comparison (innerPromotion (A := A) inner).upper (variableArity (raised A)) :=
  thenComparison (globalBody (raisedMap inner) (parameter (pathBody (A := A)).upper (raised Q))
    (raisedMap innerSlot) (global_up_typed inner innerSlot innerTyped))
    (thenComparison (forgetParameter (pathBody (A := A)).upper (raised Q)) (endpoint (raised A) side))

include innerTyped in
private theorem projected_path_reads :
    ComparisonMatch (innerPromotion (A := A) inner).chart (carrier A)
      (oldPath (A := A) inner innerSlot innerTyped side) (nextPath (A := A) inner innerSlot innerTyped side) :=
  composition_reads (globalBody_reads (pathBody (A := A)) inner innerSlot innerTyped)
    (composition_reads (forgetParameter_reads (pathBody (A := A)).chart Q) (endpoint_reads A side))

/-- The original boundary of this nested recursive table selects a
whole inner table, selects the actual path at its inner slot, and
reads the chosen signed endpoint. All these readings promote. -/
def nestedPath : Rule A := by
  let body := innerPromotion (A := A) inner
  exact selectedExternalRule body outer face outerSlot outerTyped
    (thenComparison (forgetParameter _ R) (oldPath inner innerSlot innerTyped side))
    (thenComparison (forgetParameter _ (raised R)) (nextPath inner innerSlot innerTyped side))
    (composition_reads (forgetParameter_reads body.chart R) (projected_path_reads inner innerSlot innerTyped side))

/-- The original written boundary computes on the actual outer and
inner generalized slots, then specializes the retained whole path. -/
theorem nestedPath_reads (X : Object A) {d : Nat}
    (point : ((nestedPath (A := A) inner innerSlot innerTyped outer face outerSlot outerTyped side).original.guard.obj X).total.At d) :
    let outerRead := ((selectBody outer (parameter (innerInput (A := A) inner) R) face outerSlot outerTyped).value X).val.apply point
    let innerRead := ((globalBody inner (parameter vertical Q) innerSlot innerTyped).value X).val.apply outerRead.1
    ((nestedPath (A := A) inner innerSlot innerTyped outer face outerSlot outerTyped side).original.boundary X).val.apply point =
      (verticalEndpoint X.project side).apply innerRead.1 := rfl

/-- A single joint model includes both the whole signed recursive
path rule and the nested-table rule that evaluates signed endpoints. -/
def rules (label : ULift.{u+1,0} Bool) : Rule A :=
  if label.down then nestedPath inner innerSlot innerTyped outer face outerSlot outerTyped side else signedPath A

theorem path_label :
    rules inner innerSlot innerTyped outer face outerSlot outerTyped side ⟨false⟩ = signedPath A := rfl

theorem nested_label :
    rules inner innerSlot innerTyped outer face outerSlot outerTyped side ⟨true⟩ =
      nestedPath (A := A) inner innerSlot innerTyped outer face outerSlot outerTyped side := rfl

variable (seed : Object A)

abbrev completed := selected (rules inner innerSlot innerTyped outer face outerSlot outerTyped side) seed

def kan := selectedKan (rules inner innerSlot innerTyped outer face outerSlot outerTyped side) seed

def markedRoofs := selectedOutgoing (rules inner innerSlot innerTyped outer face outerSlot outerTyped side) seed

end Nested

end
end NatCubical.Glue.Sections.SignatureNativeRaisedNestedTablePathRules
