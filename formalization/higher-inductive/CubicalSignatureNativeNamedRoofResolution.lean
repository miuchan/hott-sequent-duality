import CubicalSignatureNativeRoofResolutionGeometry
import CubicalSignatureNativeNamedCodeIdentityCertificate
import CubicalSignatureNativeNamedCodeLinePathSquareAction
import CubicalSignatureNativeNamedCodeLineJointIdentityPathKan
import CubicalSignatureNativeNamedCodeLineIdentityReversal

namespace NatCubical.Glue.Sections.SignatureNativeNamedRoofResolution

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawNamedCodeIdentity (Checked)
open SignatureNativePrefixPathSquareAction (Square)
open SignatureNativeGeneratedPathSquares (Compatible)
open SignatureNativeGeneratedPathReversal (Reverses)
open SignatureNativePrefixEndpointTotals (total)
open SignatureNativeRoofResolutionGeometry (Geometry)
open SignatureNativePrefixCodeLineModels (Model)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {first last : RawTerm} (head : Checked host site first last) (prior : Geometry P)
  (squares : ∀ {X Y U V : P.models.Obj} {f : P.models.Hom X Y} {g : P.models.Hom U V}
    (square : Square P f g) side,
      Compatible f g square.target (prior.square.map square) (total (head.ends side) (head.motion side)))
  (signs : ∀ X side, Reverses (P.models.id X) (prior.reversal.flip X) (total (head.ends side) (head.motion side)))

/-- Install the geometry on the actual named prefix used by the raw
    compiler with its original endpoint charts and selected matching cones. -/
def step : Geometry head.next where
  square := SignatureNativeNamedCodeLinePathSquareAction.installGenerated head.motion head.named prior.square
    head.terminal head.limits squares site.generated
  cancellation := SignatureNativeCodeLineMarkCancellation.named prior.cancellation head.terminal head.motion head.named head.limits
  reversal := SignatureNativeNamedCodeLineIdentityReversal.reversals prior.reversal site.generated
    head.motion head.named signs head.terminal head.limits
  joint (X : Model head.ends) := SignatureNativeNamedCodeLineJointIdentityPathKan.withPrevious
    (old := P) (ends := head.ends) head.terminal head.motion head.named head.limits X (prior.joint X.old)

end
end NatCubical.Glue.Sections.SignatureNativeNamedRoofResolution
