import CubicalSignatureUniformCancellation
import CubicalSignatureNativeMixedPrefixes
import CubicalSignatureNativePrefixGuardedEndpointPaths

namespace NatCubical.Glue.Sections.SignatureNativePrefixMarkCancellation

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeGuardedPrefixPaths (Evaluation)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixGuardedEndpoints (Rule TerminalFibres adjoin)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixUniverseModels (Model Arrow matchingMap)
open SignatureNativePrefixUniverseMatchingComposition (compositionIso composition_reads request)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {B : Context.{u}}

/-- Cancellation requires the first arrow's original chosen fibration
    and the two original marks in the resulting triangle. -/
def Cancel (P : Prefix B) : Prop :=
  ∀ {X Y Z : P.models.Obj} (first : P.models.Hom X Y) (next : P.models.Hom Y Z),
    P.Marked (P.models.thenDo first next) → P.Marked next → P.Fibration first → P.Marked first

section Universe

variable {old : Prefix B} {S : Shape old.paths} {X Y Z : Model S} (first : Arrow X Y) (next : Arrow Y Z)

private abbrev projection := (matchingMap next).pullbackProjection (request first next)
private abbrev push := (compositionIso first next).forward.thenMap (projection first next)

private def pushUniform (after : UniformFillers (over := matchingMap next) Cofibrations.original) :
    UniformFillers (over := push first next) Cofibrations.original :=
  let chart := compositionIso first next
  UniformFillers.retract (larger := projection first next)
    { intoDomain := chart.forward
      backDomain := chart.backward
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare := fun _ => rfl
      backSquare := fun point => congrArg (projection first next).apply (chart.forward_backward point)
      domainCancel := chart.backward_forward
      baseCancel := fun _ => rfl }
    (after.pullback (request first next))

/-- Cancel the exact newly declared relative comparison. Both
    original uniform witnesses are read through the composition chart. -/
def matching (composite : UniformFillers (over := matchingMap (first.thenMap next)) Cofibrations.original)
    (after : UniformFillers (over := matchingMap next) Cofibrations.original)
    (fib : Kan Cofibrations.original (matchingMap first)) :
    UniformFillers (over := matchingMap first) Cofibrations.original :=
  SignatureUniformCancellation.cancel (matchingMap first) (push first next)
    ((composition_reads first next).symm ▸ composite) (pushUniform first next after) fib

theorem adjoinUniverse (oldCancel : Cancel old) : Cancel (old.adjoinUniverse S) :=
  fun f g composite after fib =>
    ⟨oldCancel f.old g.old composite.1 after.1 fib.1,
      ⟨matching f g (Classical.choice composite.2) (Classical.choice after.2) fib.2⟩⟩

end Universe

section Guard

variable {old : Prefix B}

theorem guard (oldCancel : Cancel old) (rule : SignatureNativeGuardedCellModels.Rule old.carrier)
    (evaluate : ∀ {X Y : old.models.Obj} (f : old.models.Hom X Y), Evaluation rule (old.paths f)) :
    Cancel (old.guard rule evaluate) :=
  fun f g composite after fib => oldCancel f.old g.old composite after fib

theorem endpointGuard (oldCancel : Cancel old)
    {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
    (rule : Rule entry motion) (names : Naming entry motion) (fibres : TerminalFibres rule old.terminal.obj)
    (base : old.Supported D) (output : EndpointSupport old entry) :
    Cancel (adjoin rule names fibres base output) :=
  fun f g composite after fib => oldCancel f.old g.old composite after fib

end Guard

end
end NatCubical.Glue.Sections.SignatureNativePrefixMarkCancellation
