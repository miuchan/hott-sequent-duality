import CubicalSignatureNativeGuardedRoofChoiceChains
import CubicalSignatureNativePrefixCartesianEndpoints

namespace NatCubical.Glue.Sections.SignatureNativeGuardedRefinementMatching

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule Model EarlierRoof jointMap JointTarget)
open SignatureNativePrefixCoherentRoofRefinements (requestMap)
open SignatureNativeGuardedRefinementChoices (Matching matching)
open SignatureNativePrefixUniverseModels (matchingTarget matchingMap)
open SignatureNativePrefixCodeLineEndpointPaths (interpretedArrow)
open SignatureNativeGuardedRoofChoiceChains (Chain RelativeFills)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open BrownDenominators (UniformFillers)
open CubicalMaps (Iso)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} {source target : Model rule} {first next : EarlierRoof source target}
  (step : Cocycle.Refinement old.Marked first next)

abbrev endpointComparison := interpretedArrow entry step.value
abbrev EndpointMatching := matchingTarget (endpointComparison step)

private def pack : Map (Matching step) (EndpointMatching step) where
  apply point := ⟨(point.val.1, point.val.2.val.1.val.2),
    congrArg (fun full => full.val.1.val.2) point.property⟩
  natural _ _ := Subtype.ext rfl

private theorem keeps_index {Y : old.models.Obj} (early : old.models.Hom first.apex Y)
    (late : old.models.Hom next.apex Y) (commutes : old.models.thenDo step.value late = early)
    {d : Nat} (point : (EndpointMatching step).At d) :
    (D.change early).apply point.val.2 =
      (entry.family Y).family.projection.apply ((entry.change late).value.apply point.val.1) :=
  (congrArg (fun g => (D.change g).apply point.val.2) commutes.symm).trans
    ((congrArg (fun map => map.apply point.val.2) (D.change_comp step.value late)).trans
      ((congrArg (D.change late).apply point.property).trans ((entry.change late).over point.val.1).symm))

private def request {d : Nat} (point : (EndpointMatching step).At d) : (JointTarget source target first).At d :=
  ⟨(⟨((entry.change next.left).value.apply point.val.1, point.val.2), keeps_index step first.left next.left step.left point⟩,
    ⟨((entry.change next.right).value.apply point.val.1, point.val.2), keeps_index step first.right next.right step.right point⟩), rfl⟩

private def unpack : Map (EndpointMatching step) (Matching step) where
  apply point := ⟨(point.val.1, request step point),
    Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl point.property)) (Subtype.ext (Prod.ext rfl point.property)))⟩
  natural point sub := Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext ((entry.change next.left).value.natural point.val.1 sub) rfl))
    (Subtype.ext (Prod.ext ((entry.change next.right).value.natural point.val.1 sub) rfl)))))

/-- A relative joint refinement request has exactly the data of the
    original endpoint comparison. The outgoing held values are forced
    by the two actual refinement triangles. -/
def chart : Iso (Matching step) (EndpointMatching step) where
  forward := pack step
  backward := unpack step
  backward_forward point := Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext (congrArg (fun request => request.val.1.val.1) point.property).symm rfl))
    (Subtype.ext (Prod.ext (congrArg (fun request => request.val.2.val.1) point.property).symm point.val.2.property.symm)))))
  forward_backward _ := Subtype.ext rfl

private theorem chart_reads (point : (entry.family first.apex).family.total.At d) :
    (chart step).forward.apply ((matching step).apply point) = (matchingMap (endpointComparison step)).apply point :=
  Subtype.ext rfl

/-- Uniformity of the literal endpoint matching map contracts the
    associated relative joint comparisons, retaining the original legs. -/
def uniform (chosen : UniformFillers (over := matchingMap (endpointComparison step)) Cofibrations.original) :
    UniformFillers (over := matching step) Cofibrations.original :=
  UniformFillers.retract (larger := matchingMap (endpointComparison step)) {
    intoDomain := Map.identityMap _
    backDomain := Map.identityMap _
    intoBase := (chart step).forward
    backBase := (chart step).backward
    intoSquare point := (chart_reads step point).symm
    backSquare point := ((chart step).backward_forward ((matching step).apply point)).symm.trans
      (congrArg (chart step).backward.apply (chart_reads step point))
    domainCancel _ := rfl
    baseCancel := (chart step).backward_forward } chosen

/-- In particular a Cartesian actual endpoint comparison supplies the
    required relative uniform refinement operation. -/
def uniformOfCartesian (chosen : (entry.change step.value).Lift) :
    UniformFillers (over := matching step) Cofibrations.original :=
  uniform step (SignatureNativePrefixCartesianEndpoints.matchingUniform entry step.value chosen)

def endpointFills
    (chosen : ∀ {a b : EarlierRoof source target} (move : Cocycle.Refinement old.Marked a b),
      UniformFillers (over := matchingMap (endpointComparison move)) Cofibrations.original) :
    ∀ {roof : EarlierRoof source target} (chain : Chain roof), RelativeFills chain
  | _, .single _ => PUnit.unit
  | _, .prepend e tail => (uniform e (chosen e), endpointFills chosen tail)

end
end NatCubical.Glue.Sections.SignatureNativeGuardedRefinementMatching
