import CubicalSignatureNativeResolvedGuardedRules
import CubicalSignatureNativeRelativeSectionCubes

namespace NatCubical.Glue.Sections.SignatureNativePrescribedResolutionDeformation

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixSharedResolutions (Resolution)
open SignatureNativePrescribedResolutions (Prescribed)
open SignatureNativeGuardedCellFilling (pullFace)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B K : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} {resolution : Resolution S} {parameter : Morphism S (external P K)}
  {face : CofibrantParameterFace Cofibrations.original K} (chosen : Prescribed resolution parameter face) (X : C.Obj)

private abbrev p := chosen.refine.toArgument.map X
set_option hygiene false in
local notation "originalFace" => pullFace face (parameter.map X)
private abbrev contracted := (chosen.refine.uniform X).contractedFibres

/-- At every guarded generalized cube the constrained projection has
literally one lift, including its whole retained filler. -/
theorem equal_on_guard {d : Nat} {a b : (chosen.arity.space X).At d}
    (same : (p chosen X).apply a = (p chosen X).apply b) (active : (originalFace).Holds ((p chosen X).apply a)) : a = b := by
  apply Subtype.ext
  have there : (originalFace).Holds ((p chosen X).apply b) := same ▸ active
  exact (chosen.reads a active).trans
    ((congrArg (chosen.value.map X).apply (Subtype.ext same)).trans (chosen.reads b there).symm)

def centre : Map (S.space X) (chosen.arity.space X) := (contracted chosen X).centre

theorem centre_over : (centre chosen X).thenMap (p chosen X) = Map.identityMap _ :=
  Map.equal_of_apply_eq fun value => (contracted chosen X).sectionAt value

theorem centre_on_guard : ((SignatureNativePrefixRuleCompilation.guardInclusion S parameter face).map X).thenMap
    (centre chosen X) = chosen.pinned.map X := by
  apply Map.equal_of_apply_eq
  intro d point
  have atPin := congrArg (fun map => (map.map X).apply point) chosen.pinned_over
  have atCentre := (contracted chosen X).sectionAt point.val
  exact equal_on_guard chosen X (atCentre.trans atPin.symm) (atCentre.symm ▸ point.property)

/-- Contract the entire refined arity to the section over the unchanged
argument. The computation on the original guard is literal. -/
def deformation : RelativeMapHomotopy (p chosen X) (p chosen X) where
  line := (contracted chosen X).line
  lineAt := (contracted chosen X).overLine
  natural := (contracted chosen X).natural

theorem deformation_lower : ((deformation chosen X).atEnd false).value = (p chosen X).thenMap (centre chosen X) :=
  Map.equal_of_apply_eq fun point => (contracted chosen X).lower point

theorem deformation_upper : ((deformation chosen X).atEnd true).value = Map.identityMap _ :=
  Map.equal_of_apply_eq fun point => (contracted chosen X).upper point

/-- The contraction stays fixed on the complete guard, before taking
any face of its homotopy coordinate. -/
theorem deformation_on_guard {d : Nat} (point : (chosen.arity.space X).At d)
    (active : (originalFace).Holds ((p chosen X).apply point)) :
    (deformation chosen X).line point = (chosen.arity.space X).restrict point CubeSub.weaken := by
  have base := (contracted chosen X).overLine point
  have onLine : (originalFace).Holds ((p chosen X).apply ((deformation chosen X).line point)) :=
    base.symm ▸ (originalFace).stable active CubeSub.weaken
  exact equal_on_guard chosen X (base.trans ((p chosen X).natural point CubeSub.weaken)) onLine

end
end NatCubical.Glue.Sections.SignatureNativePrescribedResolutionDeformation
