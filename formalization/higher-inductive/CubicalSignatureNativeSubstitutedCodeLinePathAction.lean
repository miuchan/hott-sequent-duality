import CubicalSignatureNativeCodeLineIdentityPathAction
import CubicalSignatureNativeExactSubstitutedEndpointMotions
import CubicalSignatureNativeDeclaredGuardedRoofComparison
import CubicalSignatureNativePrefixCodeLineKanRealignment

namespace NatCubical.Glue.Sections.SignatureNativeSubstitutedCodeLinePathAction

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativePrefixIdentityPathAction (Action generatedMotion)
open SignatureNativePrefixIdentityReversal (Reversals universeAction ofGenerated declared_reverses)
open SignatureNativeUniverseIdentityPathAction (declared_motion)
open SignatureNativeMixedCodeLineEvaluated (Endpoints declared declared_paths substituted substituted_matching checkedSubstitution adjoin)
open SignatureNativePrefixCodeLineKanRealignment (repairs)
open SignatureNativePrefixUniverseShapes (weaken)
open SignatureNativePrefixEndpointTotals (total ofExact)
open SignatureNativeGeneratedPathSquares (Compatible)
open SignatureNativeGeneratedPathReversal (Reverses)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {arity : Shape old.paths}
  (generated : Generated old.paths arity)

private abbrev next := old.adjoinUniverse arity

variable {S : Shape (next (old := old) (arity := arity)).paths} (input : Generated (next (old := old) (arity := arity)).paths S)
  (site : Bool → Morphism S (weaken arity arity))

private abbrev endpoints := fun side => substituted old arity (site side)

/-- The actual two substituted endpoints are installed using their
    generated support and the existing canonical signed Kan repair. -/
def checked : Endpoints (next (old := old) (arity := arity)) (endpoints site) :=
  let prior : old.Supported arity := old.generated_supported generated
  let supported : (next (old := old) (arity := arity)).Supported S := (next (old := old) (arity := arity)).generated_supported input
  checkedSubstitution old arity site prior supported
    (repairs (next (old := old) (arity := arity)) (endpoints site) supported (fun side =>
      substituted_matching old arity (site side) prior supported))

variable (action : Action old) (reversal : Reversals old)

private abbrev liftedAction := universeAction reversal generated action
private abbrev liftedReversal := SignatureNativePrefixIdentityReversal.adjoinUniverse reversal generated

private theorem signed_motion {X Y : (next (old := old) (arity := arity)).models.Obj}
    (f : (next (old := old) (arity := arity)).models.Hom X Y) (side : Bool) :
    Compatible ((next (old := old) (arity := arity)).models.id X) ((next (old := old) (arity := arity)).models.id Y) f
      ((liftedAction generated action reversal).move f)
      (total (endpoints site side) (ofExact (endpoints site side) ((checked generated input site).paths side))) := by
  have reads : Compatible ((next (old := old) (arity := arity)).models.id X) ((next (old := old) (arity := arity)).models.id Y) f
      ((liftedAction generated action reversal).move f) (total (declared old arity) (ofExact (declared old arity) (declared_paths old arity))) := by
    rw (config := {transparency := .default}) [SignatureNativeDeclaredGuardedRoofComparison.declaredShape (old := old) (arity := arity)]
    exact declared_motion action generated f
  exact SignatureNativeExactSubstitutedEndpointMotions.compatible (declared old arity) (site side) (declared_paths old arity)
    (generatedMotion (liftedAction generated action reversal) input f) reads

theorem signed_reversal (X : (next (old := old) (arity := arity)).models.Obj) (side : Bool) :
    Reverses ((next (old := old) (arity := arity)).models.id X) ((liftedReversal generated reversal).flip X)
      (total (endpoints site side) (ofExact (endpoints site side) ((checked generated input site).paths side))) := by
  have reads : Reverses ((next (old := old) (arity := arity)).models.id X) ((liftedReversal generated reversal).flip X)
      (total (declared old arity) (ofExact (declared old arity) (declared_paths old arity))) := by
    rw (config := {transparency := .default}) [SignatureNativeDeclaredGuardedRoofComparison.declaredShape (old := old) (arity := arity)]
    exact declared_reverses reversal generated X
  exact SignatureNativeExactSubstitutedEndpointMotions.reverses (declared old arity) (site side) (declared_paths old arity)
    (ofGenerated (liftedReversal generated reversal) input X) reads

/-- The installed code line with two actual substituted endpoints has
    an original identity-path action computed from the preceding prefix. -/
def install : Action (adjoin (next (old := old) (arity := arity)) (checked generated input site)) :=
  SignatureNativeCodeLineIdentityPathAction.install (liftedAction generated action reversal) input (checked generated input site)
    (fun f => signed_motion generated input site action reversal f) (liftedReversal generated reversal)
    (signed_reversal generated input site reversal)

def reversals : Reversals (adjoin (next (old := old) (arity := arity)) (checked generated input site)) :=
  SignatureNativeCodeLineIdentityReversal.reversals (liftedReversal generated reversal) input (checked generated input site)
    (signed_reversal generated input site reversal)

end
end NatCubical.Glue.Sections.SignatureNativeSubstitutedCodeLinePathAction
