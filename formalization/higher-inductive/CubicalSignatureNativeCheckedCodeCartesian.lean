import CubicalSignatureNativePrefixCodeDerivation
import CubicalSignatureNativePrefixCartesianEndpoints
import CubicalSignatureNativeCheckedGuardedTelescope

namespace NatCubical.Glue.Sections.SignatureNativeCheckedCodeCartesian

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixCartesianEndpoints (reindexedLift productLift fixedReindex)
open SignatureNativePrefixExternalEndpointArguments (fixed)
open SignatureNativePrefixCodeMeaningSubstitution (along_endpoint shiftVariable_endpoint retainUniverse_endpoint)
open SignatureNativePrefixCodeDerivation (CodeDerivation PositiveStep)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning product)

universe u v

noncomputable section

variable {B : Context.{u}} {P : Prefix B}

section Geometry

variable {D : Shape P.paths}

/-- Only the originally marked model arrows need actual Cartesian seed
    lifts. No cartesianness of arbitrary arrows is asserted. -/
abbrev MarkedCartesian (entry : Endpoint D) :=
  ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f → (entry.change f).Lift

def reindexed {A : Shape P.paths} {entry : Endpoint D} (site : Morphism A D)
    (available : MarkedCartesian entry) : MarkedCartesian (reindex entry site) :=
  fun f marked => reindexedLift entry site f (available f marked)

/-- A fixed external result family remains Cartesian at every changed
    result arity. Its fibres may vary over the whole external profile. -/
def fixedExternal {K : Context.{u}} (profile : Morphism D (external P.paths K))
    (family : Fibrant.{u+1,u} K) :
    MarkedCartesian (reindex (fixed family) profile) :=
  fun f _ => fixedReindex profile family f

end Geometry

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {written : RawTerm}

private theorem positive_endpoint {function argument source : RawTerm}
    (step : PositiveStep host site function argument source)
    (body : Meaning host step.binder source) :
    (step.interpret body).endpoint = reindex body.endpoint step.substitution.arity :=
  (step.body body).apply_endpoint step.operand step.picked step.index

private theorem decodedPositive_endpoint {function argument source : RawTerm}
    (step : SignatureNativePrefixDecodedPositiveStep.Step host site function argument source)
    (body : Meaning host step.binder source) :
    (step.interpret body).endpoint = reindex body.endpoint step.substitution.arity := by
  unfold SignatureNativePrefixDecodedPositiveStep.Step.interpret
  exact along_endpoint _ _ _ _

/-- Cartesian compatibility is required only at independently
    interpreted code leaves and fresh chosen universes. It is derived
    through the actual selected applications, substitutions and products. -/
def Requirements (tree : CodeDerivation host site written) : Type (u+1) := by
  induction tree with
  | @known prior _ _ _ meaning => exact MarkedCartesian (P := prior) meaning.endpoint
  | @fresh prior _ atSite =>
    exact MarkedCartesian (P := prior.adjoinUniverse atSite.input)
      (SignatureNativePrefixCodeMeaningSubstitution.freshUniverse host atSite).endpoint
  | retainUniverse _ available => exact available
  | shift _ _ _ _ available => exact available
  | positive _ _ available => exact available
  | decodedPositive _ _ available => exact available
  | externalProduct _ _ available => exact available

/-- Compute the seed lift for the actual checked result, using the
    original compiler-selected argument or full external value family. -/
def cartesian (tree : CodeDerivation host site written) (available : Requirements tree) :
    MarkedCartesian tree.evaluate.endpoint := by
  induction tree with
  | known _ => exact available
  | fresh _ => exact available
  | @retainUniverse prior _ earlierSite _ earlier same =>
    change MarkedCartesian (P := prior.adjoinUniverse earlierSite.input)
      (SignatureNativePrefixCodeMeaningSubstitution.retainUniverse earlier.evaluate).endpoint
    rw [retainUniverse_endpoint]
    exact fun f marked => same available f.old marked.1
  | shift sub weakens fits body same =>
    change MarkedCartesian (SignatureNativePrefixCodeMeaningSubstitution.shiftVariable
      sub _ body.evaluate weakens fits).endpoint
    rw [shiftVariable_endpoint]
    exact reindexed sub.arity (same available)
  | positive step body same =>
    change MarkedCartesian (step.interpret body.evaluate).endpoint
    rw [positive_endpoint]
    exact reindexed step.substitution.arity (same available)
  | decodedPositive step body same =>
    change MarkedCartesian (step.interpret body.evaluate).endpoint
    rw [decodedPositive_endpoint]
    exact reindexed step.substitution.arity (same available)
  | externalProduct lookup body same =>
    exact fun f marked => productLift lookup body.evaluate f (same available f marked)

open SignatureNativeCheckedGuardedTelescope (CheckedHead)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (RawType)

variable {raw : RawType} {formed : TypeForm scope.total}
  (head : CheckedHead.{u,v} host site raw formed)
  (code : CodeDerivation host head.terminalSite head.resultSource)
  (whereRead : code.evaluate.endpoint =
    reindex head.seed head.named.index)

/-- Expose the derived local lift at the actual code after evaluating the
    declaration's result index. This is the seed lift for a declaration
    presented directly over its opened result arity. -/
def evaluatedSeed (leaves : Requirements code) :
    MarkedCartesian (reindex head.seed head.named.index) :=
  whereRead ▸ cartesian code leaves

end
end NatCubical.Glue.Sections.SignatureNativeCheckedCodeCartesian
