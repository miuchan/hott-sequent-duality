import CubicalSignatureNativePrefixIdentityReversal
import CubicalSignatureNativeGuardedOneClockComparison
import CubicalSignatureNativeMixedCodeLineEvaluated
import CubicalSignatureNativeReindexedEndpointPathActions
import CubicalSignatureNativePrefixEndpointNamingSubstitution
import CubicalSignatureNativePrefixCodeLineEndpointReindex

namespace NatCubical.Glue.Sections.SignatureNativeDeclaredGuardedRoofComparison

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativeGeneratedPathSquares (Compatible)
open SignatureNativePrefixIdentityPathAction (Action forRule generatedMotion)
open SignatureNativePrefixIdentityReversal (Reversals universeAction)
open SignatureNativeUniverseIdentityPathAction (declared_motion)
open SignatureNativeMixedCodeLineEvaluated (declared declared_paths declared_matching)
open SignatureNativePrefixUniverseShapes (weaken)
open SignatureNativePrefixEndpointTotals (ofExact total)
open SignatureNativePrefixEndpointPathNames (ofExactPaths)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixGuardedEndpoints (Rule Model)
open SignatureNativeGuardedWholeFieldPathMaps (Actions)
open SignatureNativeGuardedOneClockComparison (allRanks)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {arity : Shape old.paths}
  (action : Action old) (reversal : Reversals old) (generated : Generated old.paths arity)

abbrev entry := declared old arity
abbrev motion := ofExact (entry (old := old) (arity := arity)) (declared_paths old arity)

variable {rule : Rule (entry (old := old) (arity := arity)) (motion (old := old) (arity := arity))}
  (input : Generated (old.adjoinUniverse arity).paths rule.input)

theorem declaredShape : total (entry (old := old) (arity := arity)) (motion (old := old) (arity := arity)) =
    SignatureNativePrefixUniverseShapes.declaredTotal arity := rfl

private theorem resultMotion {X Y : (old.adjoinUniverse arity).models.Obj} (f : (old.adjoinUniverse arity).models.Hom X Y) :
    Compatible ((old.adjoinUniverse arity).models.id X) ((old.adjoinUniverse arity).models.id Y) f
      ((universeAction reversal generated action).move f) (total (entry (old := old) (arity := arity)) (motion (old := old) (arity := arity))) := by
  rw (config := {transparency := .default}) [declaredShape (old := old) (arity := arity)]
  exact declared_motion action generated f

/-- For values in a newly declared universe the actual input and output
    path action follows from the previous action and its native reversal. -/
def actions : Actions (old := old.adjoinUniverse arity) rule :=
  forRule (entry := entry (old := old) (arity := arity)) (motion := motion (old := old) (arity := arity))
    (rule := rule) (universeAction reversal generated action) input (fun f => resultMotion action reversal generated f)

/-- The original strict roof comparison in every rank applies to a
    generated guard rule taking values in this actual universe. -/
def compare (source target : Model rule) :=
  allRanks (old := old.adjoinUniverse arity) rule source target
    (ofExactPaths (entry (old := old) (arity := arity)) (declared_paths old arity))
    (old.universe_weaken_supported (old.generated_supported generated))
    (declared_matching old arity (old.generated_supported generated)) (actions action reversal generated input)

section Substitution

variable {A : Shape (old.adjoinUniverse arity).paths} (site : Morphism A (weaken arity arity))

private abbrev pulled := reindex (entry (old := old) (arity := arity)) site
private abbrev pulledMotion := reindexMotions (entry (old := old) (arity := arity)) site (motion (old := old) (arity := arity))

variable (atSite : Generated (old.adjoinUniverse arity).paths A)
  {checked : Rule (pulled site) (pulledMotion site)} (inputShape : Generated (old.adjoinUniverse arity).paths checked.input)

/-- The same concrete path action applies when a checked rule reads
    the declared result at a substituted generated argument. -/
def substitutedActions : Actions (old := old.adjoinUniverse arity) checked :=
  let lifted := universeAction reversal generated action
  forRule (rule := checked) lifted inputShape fun f =>
    SignatureNativeReindexedEndpointPathActions.compatible (entry (old := old) (arity := arity)) site
      (motion (old := old) (arity := arity)) (generatedMotion lifted atSite f) (resultMotion action reversal generated f)

def compareSubstituted (source target : Model checked) :=
  let oldArity : old.Supported arity := old.generated_supported generated
  let next := old.adjoinUniverse arity
  let supported : next.Supported A := next.generated_supported atSite
  let declaredNames := ofExactPaths (entry (old := old) (arity := arity)) (declared_paths old arity)
  let names := SignatureNativePrefixEndpointNamingSubstitution.naming (entry (old := old) (arity := arity)) site
    (motion (old := old) (arity := arity)) declaredNames
  let matching : EndpointSupport next (pulled site) := SignatureNativePrefixCodeLineEndpointReindex.reindexSupport site
    (entry (old := old) (arity := arity)) supported (old.universe_weaken_supported oldArity)
    (declared_matching old arity oldArity)
  allRanks (old := next) checked source target names supported matching
    (substitutedActions action reversal generated site atSite inputShape)

end Substitution

end
end NatCubical.Glue.Sections.SignatureNativeDeclaredGuardedRoofComparison
