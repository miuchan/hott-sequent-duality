import CubicalSignatureNativeDependentMappingPaths
import CubicalSignatureNativeGuardedJointMatching
import CubicalSignatureNativeGuardedCellModelsPullbacks
import CubicalSignatureNativeGuardedCellWitnessRectification

namespace NatCubical.Glue.Sections.SignatureNativeGuardedRoofCompletion

open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model Arrow Marked category)
open SignatureNativeDependentMappingPaths (graph graph_left graph_right left_marked jointKan)
open SignatureNativeGuardedCellRoofRectification (jointMap oldRoof)
open SignatureNativeGuardedJointMatching (jointKan_afterLeft)
open SignatureNativeGuardedCellModels (Rule witnesses roofRepresentative roofRepresentative_old)
open SignatureNativeGuardedCellModelsPullbacks (nativeCarrier)
open SignatureNativeGuardedCellModelLifts (liftMarkedModel liftMarkedArrow)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle)

universe u

noncomputable section

variable {B : Context.{u}} {X Y : Model B}

abbrev PrefixRoof (X Y : Model B) := Cocycle (D := category B) Marked X Y

/-- Replace the original apex by the actual dependent mapping path of its right leg. -/
def complete (roof : PrefixRoof X Y) : PrefixRoof X Y :=
  ⟨SignatureNativeDependentMappingPaths.model roof.right,
    (SignatureNativeDependentMappingPaths.left roof.right).thenMap roof.left,
    SignatureNativeDependentMappingPaths.right roof.right,
    Marked.thenMap _ _ (left_marked roof.right) roof.cover⟩

/-- The constant path graph refines the given marked roof to its completion. -/
def refinement (roof : PrefixRoof X Y) :
    Cocycle.Refinement (D := category B) Marked roof (complete roof) :=
  ⟨graph roof.right,
    ((category B).assoc (graph roof.right) (SignatureNativeDependentMappingPaths.left roof.right) roof.left).symm.trans
      ((congrArg (fun move => move.thenMap roof.left) (graph_left roof.right)).trans ((category B).id_then roof.left)),
    graph_right roof.right⟩

/-- Both original legs can now be held fixed in a joint relative fill. -/
def completedKan (roof : PrefixRoof X Y) :
    Kan Cofibrations.original (jointMap (complete roof).left (complete roof).right) :=
  jointKan_afterLeft (SignatureNativeDependentMappingPaths.left roof.right)
    (SignatureNativeDependentMappingPaths.right roof.right) roof.left (jointKan roof.right) roof.cover

section Guarded

variable {rule : Rule (nativeCarrier B)}
    (source target : SignatureNativeGuardedCellModels.Model rule)

variable (roof : PrefixRoof source.old target.old)

/-- A lift of the actual source constructor to the completed apex gives a strict left leg. -/
def cap : SignatureNativeGuardedCellModels.Model rule :=
  liftMarkedModel rule source (complete roof).left (complete roof).cover

def capLeft : SignatureNativeGuardedCellModels.Arrow (cap source target roof) source :=
  liftMarkedArrow rule source (complete roof).left (complete roof).cover

variable (witness : (witnesses (cap source target roof) target (complete roof).right).At 0)

/-- A native preservation witness on the completed apex gives a strict roof
    using the computed joint Kan operation. -/
def strictRoof : Cocycle (D := SignatureNativeGuardedCellModels.category rule)
    (SignatureNativeGuardedCellModels.Marked rule Marked) source target :=
  roofRepresentative (complete roof) rfl (capLeft source target roof).preserves witness (completedKan roof)

theorem strictRoof_old : oldRoof (strictRoof source target roof witness) = complete roof :=
  roofRepresentative_old (complete roof) rfl (capLeft source target roof).preserves witness (completedKan roof)

end Guarded

end
end NatCubical.Glue.Sections.SignatureNativeGuardedRoofCompletion
