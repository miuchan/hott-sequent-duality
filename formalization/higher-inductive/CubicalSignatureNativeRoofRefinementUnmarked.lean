import CubicalSignatureNativeNonSingletonEndpointUniformExample
import CubicalSignatureMarkedComma
import CubicalSignatureNativeMarkedTransportRowLifts
import CubicalSignatureNativeVaryingReedySpans
import CubicalSignatureNativePrefixCodeLineUnitPullbacks
import SyntacticCwFHammockColumns

namespace NatCubical.Glue.Sections.SignatureNativeRoofRefinementUnmarked

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (external)
open SignatureNativeVaryingReedySpans (JointSpan includeFixed)
open SignatureNativeVaryingSpanFixedComparison (includeReedy_marked)
open SignatureNativePrefixCodeLineUnitPullbacks (unitEnds)
open SignatureNativeNonSingletonEndpointUniformExample (labels labelContraction)
open SignatureNativePointedRoofs (unitFamily)
open SignatureNativeUniverseRoofs (Model Arrow)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan)
open SignatureNativeEndpointSpanReedyReplacement (endpointProjection endpointPair joint joint_coordinate endpointPair_ext)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofNerves GuardedCarrierReflection
open BrownDenominators (UniformFillers)
open SyntacticCwF.Hammock (Column Marking)

noncomputable section

private def A : Context.{0} where
  At _ := PUnit.{2}
  restrict x _ := x
  identity _ := rfl
  compose _ _ _ := rfl
  congruent _ _ _ _ := rfl
private abbrev U := unitFamily A
private abbrev E := labels A
private abbrev endpoints : Bool → Model A := fun _ => U

private def toUnit : Arrow E U :=
  ⟨⟨fun x => ⟨x.1, PUnit.unit⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def unitPoint : Map A U.family.total :=
  ⟨fun a => ⟨a, PUnit.unit⟩, fun _ _ => rfl⟩

private def toUnitUniform : UniformFillers (over := toUnit.value) Cofibrations.original :=
  UniformFillers.retract (larger := E.family.projection) {
    intoDomain := Map.identityMap _
    backDomain := Map.identityMap _
    intoBase := U.family.projection
    backBase := unitPoint
    intoSquare _ := rfl
    backSquare _ := rfl
    domainCancel _ := rfl
    baseCancel x := by cases x; rfl } ((labelContraction A).toUniformFillers E.kan)

private def spanOf {D : Model A} (f : Arrow D U)
    (fills : UniformFillers (over := f.value) Cofibrations.original) :
    SignatureNativeFixedCodeLineTransport.EndpointSpan endpoints :=
  ⟨D, fun _ => f, fun _ => ⟨fills⟩⟩

private def intoPair : Map U.family.total (endpointPair endpoints).family.total :=
  ⟨fun x => ⟨x.1, ⟨PUnit.unit, PUnit.unit⟩⟩, fun _ _ => rfl⟩

private theorem purePair (x : (endpointPair endpoints).family.total.At d) :
    intoPair.apply ((endpointProjection false).value.apply x) = x := by
  obtain ⟨index, left, right⟩ := x
  cases left
  cases right
  rfl

private def fixedSpan {D : Model A} (f : Arrow D U)
    (fills : UniformFillers (over := f.value) Cofibrations.original) : ReedySpan endpoints where
  span := spanOf f fills
  kan := (UniformFillers.retract (larger := f.value) {
    intoDomain := Map.identityMap _
    backDomain := Map.identityMap _
    intoBase := (endpointProjection false).value
    backBase := intoPair
    intoSquare x := (congrArg (fun m => m.value.apply x) (joint_coordinate (spanOf f fills) false)).symm
    backSquare x := (purePair ((joint (spanOf f fills)).value.apply x)).symm.trans
      (congrArg intoPair.apply (congrArg (fun m => m.value.apply x) (joint_coordinate (spanOf f fills) false)))
    domainCancel _ := rfl
    baseCancel := purePair } fills).kan

private abbrev unitSpan := fixedSpan (FamilyMap.identityFamily U.family.projection) (UniformFillers.identity _ _)
private abbrev labelSpan := fixedSpan toUnit toUnitUniform

private def selectFalse : Arrow U E :=
  ⟨⟨fun x => ⟨x.1, fun _ => false⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private theorem selectFalse_not_marked :
    ¬ Nonempty (UniformFillers (over := selectFalse.value) Cofibrations.original) := by
  rintro ⟨uniform⟩
  let request : E.family.total.At 0 := ⟨PUnit.unit, fun _ => true⟩
  let wall : Partial U.family.total (Extent.empty 0) :=
    ⟨fun _ active => (Extent.empty_elim active).elim, fun _ _ active _ => (Extent.empty_elim active).elim,
      fun _ active _ => (Extent.empty_elim active).elim⟩
  have x := uniform.lifts (Extent.empty 0) (Extent.empty_allowed 0) request wall
    (fun _ active => (Extent.empty_elim active).elim)
  exact Bool.noConfusion (congrArg (fun item : E.family.total.At 0 => item.2 Fin.elim0) x.over)

private def fixedRefinement :
    (SignatureNativeEndpointSpanReedyFunctor.category endpoints).Hom unitSpan labelSpan :=
  ⟨selectFalse, fun _ => FamilyMap.equal_of_value_eq fun _ => rfl⟩

private def fixedCover :
    (SignatureNativeEndpointSpanReedyFunctor.category endpoints).Hom labelSpan unitSpan :=
  ⟨toUnit, fun _ => FamilyMap.equal_of_value_eq fun _ => rfl⟩

variable {B : Context.{0}} (P : Prefix B) (old : P.models.Obj)

private abbrev chosen := unitEnds (external P.paths A)
private abbrev spans := SignatureNativeVaryingReedySpans.category (chosen P)
private abbrev install := includeFixed (chosen P) old

abbrev point := (install P old).obj unitSpan
abbrev labelsAt := (install P old).obj labelSpan
abbrev narrowMarks := SignatureNativeMarkedTransportRowLifts.spanMarks (chosen P)

private theorem covered : (narrowMarks P).weak ((install P old).map fixedCover) :=
  (includeReedy_marked (chosen P) old fixedCover).mpr ⟨toUnitUniform⟩

/-- Two actual span roofs into the fixed one-point receiver. -/
def pointRoof : Cocycle (D := spans P) (narrowMarks P).weak (point P old) (point P old) :=
  ⟨point P old, (spans P).id _, (spans P).id _, (narrowMarks P).identity _⟩

def labelsRoof : Cocycle (D := spans P) (narrowMarks P).weak (point P old) (point P old) :=
  ⟨labelsAt P old, (install P old).map fixedCover, (install P old).map fixedCover, covered P old⟩

private theorem triangle :
    (spans P).thenDo ((install P old).map fixedRefinement) ((install P old).map fixedCover) =
      (spans P).id (point P old) :=
  ((install P old).map_comp fixedRefinement fixedCover).symm.trans
    ((congrArg (install P old).map (SignatureNativeFixedCodeLineTransport.SpanMove.ext endpoints
      (FamilyMap.equal_of_value_eq fun _ => rfl))).trans ((install P old).map_id unitSpan))

/-- The literal strict refinement selects the false label, preserving
    both original roof triangles on the nose. -/
def refinement : Cocycle.Refinement (narrowMarks P).weak (pointRoof P old) (labelsRoof P old) where
  value := (install P old).map fixedRefinement
  left := triangle P old
  right := triangle P old

/-- The original strict roof category has refinements that are not
    original span marks, even over an earlier identity with the
    same two fixed signed endpoint families. -/
theorem refinement_not_marked : ¬ (narrowMarks P).weak (refinement P old).value := by
  intro mark
  exact selectFalse_not_marked ((includeReedy_marked (chosen P) old fixedRefinement).mp mark)

private theorem retaggedMarks {C : PrincipalMatching.SortCategory} (M : Marking C)
    {A B A' B' : C.Obj} (first : A = A') (next : B = B') {f : C.Hom A B} (weak : M.weak f) :
    M.weak (MarkedComma.castArrow first next f) := by
  cases first
  cases next
  exact weak

private def step : (Nerve.ordinal 1).Hom 0 1 := ⟨by decide⟩

/-- In the actual original hammock marking, no literal vertical
    column can encode the strict refinement between these two
    original roofs. Both displayed exterior triangles still hold. -/
theorem no_literal_column (col : Column (narrowMarks P) 1)
    (first : col.diagram.obj 0 = point P old) (next : col.diagram.obj 1 = labelsAt P old)
    (reads : MarkedComma.castArrow first next (col.diagram.map step) = (refinement P old).value) : False :=
  refinement_not_marked P old (reads ▸ retaggedMarks (narrowMarks P) first next (col.marked step))

end
end NatCubical.Glue.Sections.SignatureNativeRoofRefinementUnmarked
