import CubicalSignatureNativePrefixExternalPiCertificates
import CubicalSignatureNativePrefixDecodedDeclarationCertificates

namespace NatCubical.Glue.Sections.SignatureNativeStructuralEndpointPullbacks

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeDerivation (CodeDerivation)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixCodeLineEndpointReindex (reindexSupport)
open SignatureNativePrefixCodeMeaningSubstitution
  (freshUniverse_endpoint retainUniverse retainUniverse_endpoint shiftVariable_endpoint along_endpoint)
open SignatureNativePrefixExternalPiCertificates (productSupport)

universe u

noncomputable section

variable {B : Context.{u}} {host : Host.{u}} {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}
variable {written : RawTerm}

/-- The checked code tree is generated from a fresh native universe by
retention, evaluated substitution, or an external product. Opaque host
meanings are outside this grammar. -/
def Structural (tree : CodeDerivation host site written) : Prop := by
  induction tree with
  | known _ => exact False
  | fresh _ => exact True
  | retainUniverse _ prior => exact prior
  | shift _ _ _ _ prior => exact prior
  | positive _ _ prior => exact prior
  | decodedPositive _ _ prior => exact prior
  | externalProduct _ _ prior => exact prior

/-- The actual evaluated code endpoint preserves every selected prior
pullback. The construction uses the original strict family maps and
the literal pullback of their total presheaves, without any independent
endpoint matching or terminal-fibre hypothesis. -/
def support (tree : CodeDerivation host site written) (structural : Structural tree) :
    EndpointSupport P tree.evaluate.endpoint := by
  induction tree with
  | known _ => exact structural.elim
  | @fresh old _ origin =>
    exact (freshUniverse_endpoint host origin).symm ▸ old.universe_total_supported (old.generated_supported origin.generated)
  | @retainUniverse old _ origin _ prior recurse =>
    change EndpointSupport (old.adjoinUniverse origin.input) (retainUniverse prior.evaluate).endpoint
    rw [retainUniverse_endpoint]
    intro _ _ _ a b fib
    exact (recurse structural) a.old b.old fib.1
  | @shift old target prior here there slot sub weakening names body recurse =>
    exact (shiftVariable_endpoint sub slot body.evaluate weakening names).symm ▸
      reindexSupport sub.arity body.evaluate.endpoint (old.generated_supported here.generated)
        (old.generated_supported there.generated) (recurse structural)
  | @positive old _ here _ _ _ step body recurse =>
    exact ((step.body body.evaluate).apply_endpoint step.operand step.picked step.index).symm ▸
      reindexSupport step.substitution.arity body.evaluate.endpoint (old.generated_supported here.generated)
        (old.generated_supported step.binder.generated) (recurse structural)
  | @decodedPositive old _ here _ _ _ step body recurse =>
    exact (along_endpoint body.evaluate step.substitution (step.interpret body.evaluate).checked (step.name body.evaluate)).symm ▸
      reindexSupport step.substitution.arity body.evaluate.endpoint (old.generated_supported here.generated)
        (old.generated_supported step.binder.generated) (recurse structural)
  | externalProduct selected body recurse => exact productSupport selected _ body.evaluate (recurse structural)

end
end NatCubical.Glue.Sections.SignatureNativeStructuralEndpointPullbacks
