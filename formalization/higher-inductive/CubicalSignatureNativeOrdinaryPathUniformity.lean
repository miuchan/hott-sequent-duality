import CubicalSignatureNativePointedEndpointFilling

namespace NatCubical.Glue.Sections.SignatureNativeOrdinaryPathUniformity

open SignatureIdentityCompiler (Context)
open SignatureNativePointedEndpointFilling (relativeEndsUniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open BrownMappingPaths (paths endpoint applyPaths)
open BrownMappingPathFibration (relativeEnds relativeEndsMap RelativeEnds)
open CubicalMaps (Iso)

universe u

noncomputable section

variable {A D : Context.{u}} (over : Map A D)

private abbrev Lower := over.pullback (endpoint D false)
private abbrev lower := over.pullbackProjection (endpoint D false)
private abbrev last := (lower over).thenMap (endpoint D true)
private abbrev Both := over.pullback (last over)
private abbrev upper := over.pullbackProjection (last over)

/-- The two endpoint choices form two consecutive actual pullbacks of
    the same original comparison over its named whole target path. -/
def endpointsIso : Iso (relativeEnds over) (Both over) where
  forward := ⟨fun point => ⟨(⟨(point.named, point.point false), point.atEnd false⟩,
    point.point true), point.atEnd true⟩, fun _ _ => Subtype.ext (Prod.ext (Subtype.ext rfl) rfl)⟩
  backward := ⟨fun point => ⟨point.val.1.val.1, fun side => if side then point.val.2 else point.val.1.val.2,
    fun side => by cases side; exact point.val.1.property; exact point.property⟩,
    fun _ _ => RelativeEnds.ext _ rfl (funext fun side => by cases side <;> rfl)⟩
  backward_forward point := RelativeEnds.ext _ rfl (funext fun side => by cases side <;> rfl)
  forward_backward _ := Subtype.ext (Prod.ext (Subtype.ext rfl) rfl)

def forgetEndpoints : Map (relativeEnds over) (paths D) := ⟨RelativeEnds.named, fun _ _ => rfl⟩

/-- Forgetting the two endpoint choices has chosen lifts whenever the original
    map has chosen lifts, by the original pullbacks at the signed probes. -/
def endpointsUniform {cof : Cofibrations} (chosen : UniformFillers (over := over) cof) :
    UniformFillers (over := forgetEndpoints over) cof :=
  let chart := endpointsIso over
  UniformFillers.retract (larger := (upper over).thenMap (lower over)) {
    intoDomain := chart.forward
    backDomain := chart.backward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare _ := rfl
    domainCancel := chart.backward_forward
    baseCancel _ := rfl }
    ((chosen.pullback (last over)).compose (chosen.pullback (endpoint D false)))

/-- Chosen original-face uniform operations act on ordinary entire paths.
    The target path is lifted with both endpoint values chosen first. -/
def pathUniform (chosen : UniformFillers (over := over) Cofibrations.original) :
    UniformFillers (over := applyPaths over) Cofibrations.original :=
  (relativeEndsUniform over chosen).compose (endpointsUniform over chosen)

end
end NatCubical.Glue.Sections.SignatureNativeOrdinaryPathUniformity
