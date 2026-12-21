import CubicalSignatureNativePrefixIdentityReversal
import CubicalSignatureNativePrefixCodeLinePathReversal

namespace NatCubical.Glue.Sections.SignatureNativeCodeLineIdentityReversal

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativeGeneratedPathReversal (Reverses)
open SignatureNativePrefixIdentityReversal (Reversals ofGenerated)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativeMixedCodeLineEvaluated (Endpoints adjoin)
open SignatureNativePrefixEndpointTotals (ofExact total)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {S : Shape old.paths} {ends : Bool → Endpoint S}
  (reversal : Reversals old) (arity : Generated old.paths S) (checked : Endpoints old ends)
  (signs : ∀ (X : old.models.Obj) side, Reverses (old.models.id X) (reversal.flip X)
    (total (ends side) (ofExact (ends side) (checked.paths side))))

private def reverseModel (X : Model ends) : SignatureNativePrefixCodeLinePathReversal.Reversal X checked.paths :=
  ⟨reversal.flip X.old, reversal.involutive X.old, reversal.left X.old, ofGenerated reversal arity X.old,
    signs X.old⟩

/-- The repaired code-line prefix inherits the old reversal and the
    actual signed reversal, including its strict involution law. -/
def reversals : Reversals (adjoin old checked) where
  flip X := (reverseModel reversal arity checked signs X).lift
  involutive X := (reverseModel reversal arity checked signs X).lift_involutive
  left X := (reverseModel reversal arity checked signs X).lift_left
  index X := reversal.index X.old
  total X := reversal.total X.old

include reversal arity signs in
/-- The actual upper mark at this installed code-line step uses no
    additional marking rule. -/
theorem upperMarked (X : Model ends) :
    (adjoin old checked).Marked (((adjoin old checked).paths (Arrow.id X)).right) :=
  SignatureNativePrefixCodeLinePathReversal.upperMarked checked X (reverseModel reversal arity checked signs X)

end
end NatCubical.Glue.Sections.SignatureNativeCodeLineIdentityReversal
