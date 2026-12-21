import CubicalSignatureNativeGuardedVerticalRoofFibres
import CubicalSignatureNativeNonSingletonEndpointUniformExample
import CubicalSignatureNativePrefixBoundaryGeometry

namespace NatCubical.Glue.Sections.SignatureNativeGuardedVerticalRoofExample

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Morphism external)
open SignatureNativePrefixUniverseShapes (weaken)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointPaths (ExactPaths)
open SignatureNativePrefixEndpointTotals (ofExact)
open SignatureNativePrefixEndpointPathNames (ofExactPaths)
open SignatureNativePrefixGuardedEndpoints (Rule Choices forgetRoof)
open SignatureNativePrefixGuardedRoofComma (Factor factors compare)
open SignatureNativePrefixRuleCompilation (guardShape)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativeGuardedStationaryFieldPaths (Field model lowerRoof rightValue_diff)
open SignatureNativeNonSingletonEndpointUniformExample (labels labelContraction different_labels)
open SignatureNativeGuardedVerticalRoofFibres (category testRoof lower_roofs_comparison_limit no_contraction_of_observation)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers ContractedFibres)
open OperationalHypercovers (Cocycle)
open SignatureCocycleNerveInitiality (Contraction)

noncomputable section

private abbrev base : Context.{0} := onePoint.{1}
private abbrev original := Prefix.native base
private abbrev arity := external original.paths base
private abbrev old := original.adjoinUniverse arity
private abbrev index := weaken arity arity

private def entry : Endpoint index where
  family X := X.family
  change f := f.value
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem exactPaths : ExactPaths entry := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
private abbrev motion := ofExact entry exactPaths
private abbrev names := ofExactPaths entry exactPaths

private def parameter : Morphism index (external old.paths base) where
  map _ := Map.identityMap _
  natural _ := rfl
  preserves _ := rfl

private abbrev face := SignatureNativePrefixBoundarySystems.empty base

private def rule : Rule entry motion where
  profile := base
  input := index
  parameter := parameter
  face := face
  result := Morphism.id index
  boundary := {
    map _ := ⟨fun point => (Extent.empty_elim point.property).elim, fun point _ => (Extent.empty_elim point.property).elim⟩
    natural _ := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim
    preserves _ := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim }
  describes := Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim)

private def carrier : old.models.Obj := ⟨original.terminal.obj, labels base⟩

private def field (flag : Bool) : Field rule carrier where
  value := ⟨fun point => ⟨point, fun _ => flag⟩, fun _ _ => rfl⟩
  atIndex := rfl
  atGuard := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim

private theorem fields_distinct : (field false).value ≠ (field true).value := by
  intro same
  exact different_labels (A := base) PUnit.unit (congrArg (fun map => map.apply (d := 0) PUnit.unit) same)

private def outputUniform : UniformFillers (over := (entry.family carrier).family.projection) Cofibrations.original :=
  (labelContraction base).toUniformFillers (labels base).kan

private abbrev roof := testRoof (field false)
private abbrev choice := Choices (model (field false)) (model (field false)) roof
private abbrev terminal : Map choice onePoint.{1} := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩

/-- The actual universe with two Boolean labels yields a concrete native
    roof with contractible exterior choices and a noncontractible strict
    fibre nerve. The uniform lower comparison is its inherited mark. -/
theorem comparison_limit :
    Nonempty (ContractedFibres terminal) ∧ ¬ Nonempty (Contraction (category roof 0)) :=
  lower_roofs_comparison_limit (field false) (field true) names outputUniform fields_distinct
    (Classical.choice (old.leftMarked (old.models.id carrier)).2)

private abbrev centre := model (field false)
private abbrev Comma := factors (old := old) (rule := rule) centre centre roof

private def factor (label : Bool) : Comma.Obj where
  guarded := lowerRoof (field false) (field label) names outputUniform
  leg := Cocycle.Refinement.identity old.Marked roof

private def observe (chosen : Comma.Obj) : Map base (entry.family roof.apex).family.total :=
  chosen.guarded.apex.value.thenMap (entry.change chosen.leg.value).value

private theorem observe_refinement {first next : Comma.Obj} (f : Comma.Hom first next) : observe first = observe next := by
  have triangle : old.models.thenDo f.val.value.old next.leg.value = first.leg.value :=
    congrArg Cocycle.Refinement.value f.property
  have reads : first.guarded.apex.value.thenMap (entry.change f.val.value.old).value = next.guarded.apex.value :=
    f.val.value.preserves
  have composed := congrArg first.guarded.apex.value.thenMap (entry.map_comp f.val.value.old next.leg.value)
  exact (congrArg (fun leg => first.guarded.apex.value.thenMap (entry.change leg).value) triangle.symm).trans
    (composed.trans (congrArg (fun value => value.thenMap (entry.change next.leg.value).value) reads))

private theorem observe_factor (label : Bool) : observe (factor label) = (factor label).guarded.apex.value :=
  congrArg (factor label).guarded.apex.value.thenMap (entry.map_id roof.apex)

/-- Even the comparison comma over this earlier roof fails to contract.
    Refinements may change their older apices here, but the two values
    in the fixed receiving apex are invariant on all strict refinements. -/
theorem comma_comparison_limit : ¬ Nonempty (Contraction Comma) :=
  no_contraction_of_observation observe observe_refinement (a := factor false) (b := factor true) fun equal =>
    rightValue_diff (field false) (field true) names outputUniform fields_distinct
      ((observe_factor false).symm.trans (equal.trans (observe_factor true)))

end
end NatCubical.Glue.Sections.SignatureNativeGuardedVerticalRoofExample
