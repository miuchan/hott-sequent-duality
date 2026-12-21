import CubicalSignatureNativeGuardedRefinementMatching
import CubicalSignatureMarkedRoofPathCompletionMarking

namespace NatCubical.Glue.Sections.SignatureNativeGuardedMarkedChainFilling

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule Model EarlierRoof)
open SignatureNativePrefixCodeLineEndpointPaths (interpretedArrow)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativeGuardedFixedTargetCompletion (stationary)
open SignatureNativeGuardedRoofChoiceChains (Chain RelativeFills complete)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open OperationalHypercovers (Cocycle)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} {source target : Model rule}

/-- The induced earlier refinement is marked when the original
    refinement is marked, using its actual stationary pullback. -/
theorem stationary_marked {first next : EarlierRoof source target} (refinement : Cocycle.Refinement old.Marked first next)
    (marked : old.Marked refinement.value) : old.Marked ((stationary source target).map refinement).value :=
  let path := old.paths (old.models.id target.old)
  SignatureMarkedRoofPathCompletionMarking.map_marked old.Marked old.hypercovers path.left
    (old.leftMarked (old.models.id target.old)) refinement path.right marked

/-- All earlier changes of a chain are original marked maps. -/
def MarkedChain {roof : EarlierRoof source target} : Chain roof → Prop
  | .single _ => True
  | .prepend move tail => old.Marked move.value ∧ MarkedChain tail

variable (output : ∀ {X Y : old.models.Obj} (f : old.models.Hom X Y),
  old.Marked f → UniformFillers (over := matchingMap (interpretedArrow entry f)) Cofibrations.original)

/-- Along any original chain of marked refinements the required
    relative joint fillers are inherited by stationary completion. -/
def completedFills {roof : EarlierRoof source target} (chain : Chain roof) (marked : MarkedChain chain) :
    RelativeFills (complete source target chain) :=
  match chain with
  | .single _ => PUnit.unit
  | .prepend step tail =>
    let finished := (stationary source target).map step
    ⟨SignatureNativeGuardedRefinementMatching.uniform finished (output finished.value (stationary_marked step marked.1)),
      completedFills tail marked.2⟩

end
end NatCubical.Glue.Sections.SignatureNativeGuardedMarkedChainFilling
