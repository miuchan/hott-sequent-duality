import CubicalSignatureNativeCodeLineClockSpan
import CubicalSignatureNativePrefixCodeLineModels
import CubicalSignatureNativeMixedPrefixes
import CubicalSignatureKaposiKovacsDisplayedUniverse

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLineContractedRoofs

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCylinders (signed)
open SignatureNativePrefixCodeLineModels (Endpoint Model)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers ContractedFibres)

universe u

noncomputable section

def reindexUniform {A B : Context.{u}} (F : Fibrant.{u+1,u} B) (change : Map A B)
    (uniform : UniformFillers (over := F.family.projection) Cofibrations.original) :
    UniformFillers (over := (F.reindex change).family.projection) Cofibrations.original := by
  let chart := F.family.reindexFamilyMap change
  let lift := F.family.reindexLift change
  let project := F.family.projection.pullbackProjection change
  let forget := F.family.projection.pullbackForget change
  refine UniformFillers.retract (over := (F.reindex change).family.projection) (larger := project) {
    intoDomain := ⟨fun point => ⟨(point.1, chart.value.apply point), chart.over point⟩,
      fun point sub => Subtype.ext (Prod.ext rfl (chart.value.natural point sub))⟩
    backDomain := liftMap lift project forget (fun point => point.property)
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare := fun _ => rfl
    backSquare := fun point => lift.lift_parameter _ _ point.property
    domainCancel := fun point => lift.ext (lift.lift_parameter _ _ (chart.over point)) (lift.lift_value _ _ (chart.over point))
    baseCancel := fun _ => rfl } (uniform.pullback change)

variable {B : Context.{u}} {old : Prefix B} {S : Shape old.paths} {ends : Bool → Endpoint S}

/-- The whole cylinder of an actual signed line has uniform fillers
    when its original lower endpoint projection has uniform fillers. -/
def wholeUniform (X : Model ends)
    (lower : UniformFillers (over := ((ends false).family X.old).family.projection) Cofibrations.original) :
    UniformFillers (over := X.native.projection) Cofibrations.original := by
  let source := X.family
  let upper := SignatureNativeCodeLineClockSpan.upperProjection source
  let low := SignatureNativeCodeLineClockSpan.lowerProjection source
  let whole := SignatureNativeCodeLineClockSpan.model source
  let lowFamily := source.reindex ((signed S false).map X.old)
  have lowNamed : UniformFillers (over := lowFamily.family.projection) Cofibrations.original := by
    rw [show lowFamily = (ends false).family X.old from X.atEnd false]
    exact lower
  let lowFibres := reindexUniform lowFamily (SignatureNativeCodeLineClockSpan.intervalDrop (S.space X.old)) lowNamed
  let lowFill := Classical.choice (SignatureNativeCodeLineClockSpan.lowerProjection_marked source)
  let upperChoice := (Classical.choice (SignatureNativeCodeLineClockSpan.upperProjection_marked source)).contractedFibres
  have projection : low.value.thenMap (SignatureNativeCodeLineClockSpan.lowerType source).family.projection =
      whole.family.projection := Map.equal_of_apply_eq low.over
  refine UniformFillers.retract (larger := whole.family.projection) ?_ (projection ▸ lowFill.compose lowFibres)
  exact {
    intoDomain := upperChoice.centre
    backDomain := upper.value
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare := fun point => ((upper.over (upperChoice.centre.apply point)).symm).trans
      (congrArg X.native.projection.apply (upperChoice.sectionAt point))
    backSquare := upper.over
    domainCancel := upperChoice.sectionAt
    baseCancel := fun _ => rfl }

/-- Natural cubical fibre contractions need no thinness assumption. -/
def wholeUniformOfContracted (X : Model ends)
    (lower : ContractedFibres ((ends false).family X.old).family.projection) :
    UniformFillers (over := X.native.projection) Cofibrations.original :=
  wholeUniform X (lower.toUniformFillers ((ends false).family X.old).kan)

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLineContractedRoofs
