import CubicalSignatureNativePrefixPathCompatibilityTests
import CubicalSignatureNativePrefixGuardUniformity
import CubicalSignatureNativePrefixGuardPullbacks

namespace NatCubical.Glue.Sections.SignatureNativePrefixGuardedPathCompatibility

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixArityLimits (pullback left productProjection)
open SignatureNativePrefixPathCompatibility (parts request observe withPath includeStrict withPathUniform)
open SignatureNativePrefixPathCompatibilityTests
  (Laws strictify strictify_left strictHomotopy strictHomotopy_lower strictHomotopy_upper
   witnessHomotopy witnessHomotopy_lower witnessHomotopy_upper)
open SignatureNativePrefixRuleCompilation (guardShape)
open SignatureNativePrefixGuardUniformity (shapeUniform)
open SignatureNativePrefixGuardPullbacks (restrict)
open SignatureNativeGuardedCellFilling (faceContext pullFace)
open SignatureNativePrefixTestArities (Tests)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownDenominators (UniformFillers)
open BrownMappingPaths (paths endpoint)

universe u x y

noncomputable section

variable {B K : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {L R D : Shape P} (l : Morphism L D) (r : Morphism R D)
  (parameter : Morphism L (external P K)) (face : CofibrantParameterFace Cofibrations.original K)

abbrev strictParameter := (left l r).thenMap parameter

/-- Recover the same left operand from an actual coherent argument. -/
abbrev pathParameter := ((left (request l r) (observe D)).thenMap
  (productProjection (parts L R) ⟨true⟩)).thenMap parameter

abbrev strictGuard := guardShape (pullback l r) (strictParameter l r parameter) face
abbrev pathGuard := guardShape (withPath l r) (pathParameter l r parameter) face

/-- This lifts the original strict inclusion to the two compiled guards,
    with both the written external parameter and all whole motions exact. -/
def includeGuard : Morphism (strictGuard l r parameter face) (pathGuard l r parameter face) where
  map X := restrict face ((includeStrict l r).map X) (Map.equal_of_apply_eq fun _ => rfl)
  natural f := Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun map => map.apply point.val) ((includeStrict l r).natural f))
  preserves f := Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun map => map.apply point.val) ((includeStrict l r).preserves f))

variable (X : C.Obj) (chosen : Kan Cofibrations.original (r.map X))

/-- Rectification changes the right operand only, so the same written guard applies. -/
def rectifyGuard : Map ((pathGuard l r parameter face).space X) ((strictGuard l r parameter face).space X) :=
  restrict face (strictify l r X chosen) (Map.equal_of_apply_eq fun point =>
    congrArg (parameter.map X).apply (strictify_left l r X chosen point))

private def restrictMotion {T : Context.{u}} (profile : Map T K) (motion : Map T (paths T))
    (fixed : ∀ {d} (point : T.At d), profile.apply (motion.apply point) = K.restrict (profile.apply point) CubeSub.weaken) :
    Map (faceContext (pullFace face profile)) (paths (faceContext (pullFace face profile))) where
  apply point := ⟨motion.apply point.val, by
    change face.Holds (profile.apply (motion.apply point.val))
    rw [fixed]
    exact face.stable point.property CubeSub.weaken⟩
  natural point sub := Subtype.ext (motion.natural point.val sub)

/-- The whole deformation is through points on the original guard. -/
def strictGuardHomotopy : Map ((strictGuard l r parameter face).space X) (paths ((strictGuard l r parameter face).space X)) :=
  restrictMotion face ((strictParameter l r parameter).map X) (strictHomotopy l r X chosen)
    (fun point => ((parameter.map X).natural point.val.1 CubeSub.weaken).symm)

def pathGuardHomotopy : Map ((pathGuard l r parameter face).space X) (paths ((pathGuard l r parameter face).space X)) :=
  restrictMotion face ((pathParameter l r parameter).map X) (witnessHomotopy l r X chosen)
    (fun point => ((parameter.map X).natural (point.val.1 ⟨true⟩) CubeSub.weaken).symm)

theorem strictGuardHomotopy_lower : (strictGuardHomotopy l r parameter face X chosen).thenMap (endpoint _ false) =
    Map.identityMap _ :=
  Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun map => map.apply point.val) (strictHomotopy_lower l r X chosen))

theorem strictGuardHomotopy_upper : (strictGuardHomotopy l r parameter face X chosen).thenMap (endpoint _ true) =
    ((includeGuard l r parameter face).map X).thenMap (rectifyGuard l r parameter face X chosen) :=
  Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun map => map.apply point.val) (strictHomotopy_upper l r X chosen))

theorem pathGuardHomotopy_lower : (pathGuardHomotopy l r parameter face X chosen).thenMap (endpoint _ false) =
    Map.identityMap _ :=
  Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun map => map.apply point.val) (witnessHomotopy_lower l r X chosen))

theorem pathGuardHomotopy_upper : (pathGuardHomotopy l r parameter face X chosen).thenMap (endpoint _ true) =
    (rectifyGuard l r parameter face X chosen).thenMap ((includeGuard l r parameter face).map X) :=
  Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun map => map.apply point.val) (witnessHomotopy_upper l r X chosen))

section Comparison

variable {test : Tests.{u}} (laws : Laws test)
  {U V : C.Obj} (f : C.Hom U V)

include chosen laws in
theorem inclusion_weak : test.weak ((includeGuard l r parameter face).map X) :=
  laws.homotopyEquivalence _ (rectifyGuard l r parameter face X chosen)
    (strictGuardHomotopy l r parameter face X chosen) (pathGuardHomotopy l r parameter face X chosen)
    (strictGuardHomotopy_lower l r parameter face X chosen) (strictGuardHomotopy_upper l r parameter face X chosen)
    (pathGuardHomotopy_lower l r parameter face X chosen) (pathGuardHomotopy_upper l r parameter face X chosen)

include laws in
/-- A guard pulled from the preserved operand has the same test weak
    comparison as the whole arity, without a compatibility condition on the chosen Kan data. -/
theorem strict_weak_of_marked (old : Kan Cofibrations.original (r.map U)) (next : Kan Cofibrations.original (r.map V))
    (leftInput : UniformFillers (over := L.change f) Cofibrations.original)
    (rightInput : UniformFillers (over := R.change f) Cofibrations.original)
    (common : UniformFillers (over := D.change f) Cofibrations.original) :
    test.weak ((strictGuard l r parameter face).change f) :=
  laws.cancelRight _ _ (inclusion_weak l r parameter face V next laws)
    (((includeGuard l r parameter face).natural f) ▸ laws.compose _ _
      (inclusion_weak l r parameter face U old laws)
      (laws.uniformWeak _ (shapeUniform (withPath l r) (pathParameter l r parameter) face f
        (withPathUniform l r f leftInput rightInput common))))

end Comparison
end
end NatCubical.Glue.Sections.SignatureNativePrefixGuardedPathCompatibility
