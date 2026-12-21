import CubicalSignatureNativeCheckedEndpointGeometry
import CubicalSignatureNativeNamedCodeLinePathSquareAction
import CubicalSignatureNativeNamedCodeLineIdentityReversal
import CubicalSignatureNativeNamedCodeLineJointIdentityPathKan

namespace NatCubical.Glue.Sections.SignatureNativeCheckedNamedEndpointGeometry

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRoofResolutionGeometry (Geometry)
open SignatureNativeRawNamedCodeIdentity (Checked)
open SignatureNativeCheckedEndpointGeometry (Source Recognized)
open SignatureNativePrefixCodeLineEndpointPaths (interpretedArrow)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativePrefixMemberIdentityTerminal (SingletonAlong)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {first last : RawTerm} (geometry : Geometry P) (checked : Checked host site first last)
  (lower : Recognized host checked.lower.tree geometry checked.lower.leaves)
  (upper : Recognized host checked.upper.tree geometry checked.upper.leaves)

include lower upper in
/-- The signed geometry is derived from the actual syntax and motion
    datum on each of the two reads of the checked head. -/
theorem signed (side : Bool) : Source geometry (checked.ends side) (checked.motion side) := by
  cases side
  · exact lower.source
  · exact upper.source

def signedUniform (side : Bool) {X Y : P.models.Obj} (f : P.models.Hom X Y) (marked : P.Marked f) :
    UniformFillers (over := matchingMap (interpretedArrow (checked.ends side) f)) Cofibrations.original :=
  (signed geometry checked lower upper side).output f marked

private def terminalFibres (side : Bool) : SingletonAlong ((checked.ends side).family P.terminal.obj).family.projection
    (Map.identityMap (site.input.space P.terminal.obj)) := by
  cases side
  · exact checked.lowerCertificate.terminal
  · exact checked.upperCertificate.terminal

/-- Propagate the full old resolution geometry through the checked
    named code-line head with its actual canonical limits and paths. -/
def next : Geometry checked.next where
  square := SignatureNativeNamedCodeLinePathSquareAction.installGenerated checked.motion checked.named geometry.square
    checked.terminal checked.limits (fun square side => (signed geometry checked lower upper side).square square) site.generated
  cancellation := SignatureNativeCodeLineMarkCancellation.named geometry.cancellation checked.terminal checked.motion checked.named checked.limits
  reversal := SignatureNativeNamedCodeLineIdentityReversal.reversals geometry.reversal site.generated checked.motion checked.named
    (fun X side => (signed geometry checked lower upper side).reverse X) checked.terminal checked.limits
  joint X := SignatureNativeNamedCodeLineJointIdentityPathKan.canonical checked.motion checked.named X (terminalFibres checked)
    (P.generated_supported site.generated) checked.matching
    (SignatureNativePrefixCodeLineKanRealignment.repairs P checked.ends (P.generated_supported site.generated) checked.matching)
    (geometry.joint X.old)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedNamedEndpointGeometry
