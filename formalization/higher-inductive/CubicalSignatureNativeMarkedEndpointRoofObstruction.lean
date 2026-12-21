import CubicalSignatureNativeVaryingCartesianRoofLegs
import CubicalSignatureCocycleMarkedRefinements
import CubicalSignatureNativeCheckedTorus

namespace NatCubical.Glue.Sections.SignatureNativeMarkedEndpointRoofObstruction

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (external Morphism)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeMeaningSubstitution (freshSite)
open SignatureNativePrefixCodeLineEndpointPaths (interpretedArrow)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativeNonSingletonEndpointUniformExample (withLabels withUnit collapse collapse_marked declaration)
open SignatureNativeVaryingCartesianRoofLegs (checked_not_cartesian checked_still_marked)
open SignatureNativeCheckedTorus (equalityHost)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open OperationalHypercovers (Cocycle)

noncomputable section

private abbrev base : Context.{0} := onePoint.{1}
private abbrev prior := Prefix.native base

private def site : Site prior.paths (Scope.empty base) where
  input := external prior.paths base
  generated := .fixed _
  parameter := Morphism.id _
  chart _ := Map.identityMap _
  over _ := rfl

private abbrev earlier := prior.adjoinUniverse site.input
private abbrev seed := prior.terminal.obj
private abbrev labelModel := withLabels site seed
private abbrev unitModel := withUnit site seed

abbrev EarlierRoof := Cocycle (D := earlier.models) earlier.Marked unitModel unitModel

/-- Both legs are the original marked collapse of the Boolean label
    family over the selected one-point arity. -/
def labelledRoof : EarlierRoof :=
  ⟨labelModel, collapse site seed, collapse site seed, collapse_marked site seed⟩

/-- Both original legs at the receiving apex are identities. -/
def identityRoof : EarlierRoof :=
  ⟨unitModel, earlier.models.id unitModel, earlier.models.id unitModel, earlier.identityMarked unitModel⟩

/-- The actual earlier roof refinement keeps both declared triangles. -/
def refinement : Cocycle.Refinement earlier.Marked labelledRoof identityRoof :=
  ⟨collapse site seed, earlier.models.then_id _, earlier.models.then_id _⟩

/-- This refinement belongs to the original marked-refinement category. -/
def markedRefinement :
    (SignatureCocycleMarkedRefinements.category earlier.Marked earlier.hypercovers unitModel unitModel).Hom
      labelledRoof identityRoof :=
  ⟨refinement, collapse_marked site seed⟩

theorem checker_selects :
    type_of% (SignatureNativeNonSingletonEndpointUniformExample.selected site equalityHost.{0}) :=
  SignatureNativeNonSingletonEndpointUniformExample.selected site equalityHost.{0}

/-- Read the same fresh endpoint selected by the original resolver in
    this native model, along the actual earlier marked refinement. -/
def endpointArrow :=
  interpretedArrow (declaration site equalityHost.{0}).lower.evaluate.endpoint markedRefinement.val.value

/-- The actual chosen endpoint passes the original relative matching
    test at this refinement. -/
theorem endpoint_matching_uniform : Nonempty (UniformFillers (over := matchingMap endpointArrow) Cofibrations.original) :=
  checked_still_marked site equalityHost.{0} seed

theorem endpoint_marked : (earlier.adjoinUniverse (freshSite site).input).Marked endpointArrow :=
  ⟨markedRefinement.property, endpoint_matching_uniform⟩

/-- The original fresh endpoint map nevertheless has no Cartesian
    family lift along this already marked earlier roof refinement. -/
theorem endpoint_not_cartesian : ¬ Nonempty endpointArrow.value.Lift :=
  checked_not_cartesian site equalityHost.{0} seed PUnit.unit

end
end NatCubical.Glue.Sections.SignatureNativeMarkedEndpointRoofObstruction
