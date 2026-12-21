import CubicalSignatureNativeGuardedStationaryJointKan

namespace NatCubical.Glue.Sections.SignatureNativeGuardedStationaryChoices

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixGuardedEndpoints (Rule Model EarlierRoof JointTarget jointMap legMap liftModel Choices choicesUniform)
open SignatureNativeEndpointNamedJointKan (pathRoof)
open SignatureNativeEndpointJointAfterMark (forgetUniform joint_comp)
open SignatureNativeGuardedFixedTargetCompletion (stationary)
open SignatureNativeGuardedStationaryJointKan (rightRoof)
open SignatureNativePointedEndpointFilling (relativeEndsUniform)
open SignatureNativeGuardedCellCorners (onePoint)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPathFibration (relativeEndsMap)
open BrownDenominators (UniformFillers ContractedFibres)
open CubicalMaps (Iso)

universe u

noncomputable section

private def uniformOfProjection {U X Y Z : Context.{u}} {over : Map Y Z} (request : Map X Z)
    (chart : Iso U (over.pullback request)) (read : Map U X)
    (reads : chart.forward.thenMap (over.pullbackProjection request) = read)
    (fills : UniformFillers (over := over) Cofibrations.original) : UniformFillers (over := read) Cofibrations.original :=
  UniformFillers.retract (larger := over.pullbackProjection request) {
    intoDomain := chart.forward
    backDomain := chart.backward
    intoBase := Map.identityMap X
    backBase := Map.identityMap X
    intoSquare point := congrArg (fun map => map.apply point) reads
    backSquare point := (congrArg (fun map => map.apply (chart.backward.apply point)) reads).symm.trans
      (congrArg (over.pullbackProjection request).apply (chart.forward_backward point))
    domainCancel := chart.backward_forward
    baseCancel _ := rfl } (fills.pullback request)

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} (middle target : Model rule)

/-- The exact joint path chart also carries uniform fillers, by pulling
    back the full relative endpoint operation of the contracted result. -/
def namedUniform (f : old.models.Hom middle.old target.old) (names : Naming entry motion)
    (fills : UniformFillers (over := (entry.family target.old).family.projection) Cofibrations.original) :
    UniformFillers (over := jointMap middle target (pathRoof middle target f)) Cofibrations.original :=
  uniformOfProjection _ (SignatureNativeEndpointNamedJointKan.chart middle target f names) _ rfl
    (relativeEndsUniform (entry.family target.old).family.projection fills)

variable (base : old.Supported D) (support : EndpointSupport old entry)

/-- The selected marked right pullback preserves the same uniform
    result matching fillers, including the complete two-end requests. -/
def rightUniform (f : old.models.Hom middle.old target.old) (names : Naming entry motion)
    (fills : UniformFillers (over := (entry.family target.old).family.projection) Cofibrations.original) :
    UniformFillers (over := jointMap middle target (rightRoof middle target f)) Cofibrations.original :=
  uniformOfProjection _ (SignatureNativeGuardedStationaryJointKan.chart middle target f base support) _ rfl
    (namedUniform target target (old.models.id target.old) names fills)

section Completed

variable (source target : Model rule) (names : Naming entry motion)
  (markedOutput : ∀ {X : old.models.Obj} (left : old.models.Hom X source.old),
    old.Marked left → UniformFillers (over := legMap source left) Cofibrations.original)
  (contracted : ContractedFibres (entry.family target.old).family.projection)
  (roof : EarlierRoof source target)

private abbrev cap := liftModel source roof.left (markedOutput roof.left roof.cover)
private abbrev wing := rightRoof (cap source target markedOutput roof) target roof.right

/-- No demanded uniqueness is needed for the entire joint matching
    projection of a completed roof to have natural cubical contractions. -/
def jointUniform : UniformFillers (over := jointMap source target ((stationary source target).obj roof)) Cofibrations.original :=
  joint_comp (wing source target markedOutput roof) roof.left roof.cover ▸
    ((rightUniform (cap source target markedOutput roof) target base support roof.right names
      (contracted.toUniformFillers (entry.family target.old).kan)).compose
      (forgetUniform (wing source target markedOutput roof) roof.left roof.cover (markedOutput roof.left roof.cover)))

def jointContracted : ContractedFibres (jointMap source target ((stationary source target).obj roof)) :=
  (jointUniform base support source target names markedOutput contracted roof).contractedFibres

abbrev choices := Choices source target ((stationary source target).obj roof)

abbrev choiceProjection : Map (choices source target roof) onePoint.{u+1} :=
  ⟨fun value => value.val.1, fun _ _ => rfl⟩

/-- This contracts the actual space of complete guarded field choices
    at the completed earlier roof, holding both strict outward legs and
    every original guard face fixed in every exterior rank. -/
def choicesContracted : ContractedFibres (choiceProjection source target roof) :=
  (choicesUniform source target ((stationary source target).obj roof)
    (jointUniform base support source target names markedOutput contracted roof)).contractedFibres

end Completed

end
end NatCubical.Glue.Sections.SignatureNativeGuardedStationaryChoices
