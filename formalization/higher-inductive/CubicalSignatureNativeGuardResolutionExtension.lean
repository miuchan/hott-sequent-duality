import CubicalSignatureNativeGuardTableAnchor
import CubicalSignatureNativeGuardTabulationUnits
import CubicalSignatureNativePrefixTableMaps
import CubicalSignatureNativePrefixSharedResolutions

namespace NatCubical.Glue.Sections.SignatureNativeGuardResolutionExtension

open BoundSides (CubeSub)
open DependentProduct (Section evaluate evaluate_at)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixRuleCompilation (guardShape guardInclusion)
open SignatureNativePrefixSharedResolutions (Resolution)
open SignatureNativePrefixArityLimits (pullback left right square lift)
open SignatureNativePrefixTables (tabulate readSlot)
open SignatureNativeGuardTableAnchor (anchor slot)
open SignatureNativeGuardedCellFilling (inclusion)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B K : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} (parameter : Morphism S (external P K)) (face : CofibrantParameterFace Cofibrations.original K)
  (localResolution : Resolution (guardShape S parameter face))

abbrev coordinate := localResolution.toArgument.thenMap (slot parameter face)

abbrev projectTable := SignatureNativePrefixTableMaps.map (inclusion face) (coordinate parameter face localResolution)
  (slot parameter face) localResolution.toArgument rfl

/-- A full argument carries one compatible table of local choices at all
of its guarded probes. A probe with no active slot requires no choice. -/
def full : Shape P := pullback (anchor parameter face) (projectTable parameter face localResolution)

def argument : Morphism (full parameter face localResolution) S :=
  left (anchor parameter face) (projectTable parameter face localResolution)

def dataTable : Morphism (full parameter face localResolution) (tabulate (inclusion face) (coordinate parameter face localResolution)) :=
  right (anchor parameter face) (projectTable parameter face localResolution)

/-- Uniform lifts of the local resolution give uniform lifts over all
original arguments, by tabulation followed by actual pullback. -/
def extend : Resolution S where
  arity := full parameter face localResolution
  toArgument := argument parameter face localResolution
  uniform X := (SignatureNativePrefixTableMaps.uniform (inclusion face) (coordinate parameter face localResolution)
    (slot parameter face) localResolution.toArgument rfl X (localResolution.uniform X)).pullback ((anchor parameter face).map X)

abbrev fullParameter := (argument parameter face localResolution).thenMap parameter

abbrev guarded := guardShape (full parameter face localResolution) (fullParameter parameter face localResolution) face

def restrictArgument : Morphism (guarded parameter face localResolution) (guardShape S parameter face) where
  map X := ⟨fun point => ⟨((argument parameter face localResolution).map X).apply point.val, point.property⟩,
    fun point sub => Subtype.ext (((argument parameter face localResolution).map X).natural point.val sub)⟩
  natural f := Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun map => map.apply point.val) ((argument parameter face localResolution).natural f))
  preserves f := Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun map => map.apply point.val) ((argument parameter face localResolution).preserves f))

abbrev guardTable := (guardInclusion (full parameter face localResolution) (fullParameter parameter face localResolution) face).thenMap
  (dataTable parameter face localResolution)

abbrev guardSlot := (restrictArgument parameter face localResolution).thenMap (slot parameter face)

private theorem root_slot (X : C.Obj) :
    ((guardSlot parameter face localResolution).map X).thenMap (inclusion face) =
    ((guardTable parameter face localResolution).map X).thenMap (SignatureNativeArityMotionTables.parameter (inclusion face)) := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg Sigma.fst point.val.property).symm

/-- On the original guard the extension reads the local resolution by
evaluation at the actual root slot. -/
def evaluateGuard : Morphism (guarded parameter face localResolution) localResolution.arity :=
  readSlot (inclusion face) (coordinate parameter face localResolution) (guardTable parameter face localResolution)
    (guardSlot parameter face localResolution) (root_slot parameter face localResolution)

theorem evaluate_over : (evaluateGuard parameter face localResolution).thenMap localResolution.toArgument =
    restrictArgument parameter face localResolution := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  let root := ((guardSlot parameter face localResolution).map X).apply point
  let value := ((guardTable parameter face localResolution).map X).apply point
  let fit := congrArg (fun map => map.apply point) (root_slot parameter face localResolution X)
  let tableMap := (projectTable parameter face localResolution).map X
  have base : tableMap.apply value = ((anchor parameter face).map X).apply point.val.val.1 := point.val.property
  have mapped := SignatureNativeArityMotionTables.mapTables_evaluate (inclusion face)
    (localResolution.toArgument.map X) (a := (coordinate parameter face localResolution).map X)
    (b := (slot parameter face).map X) rfl value root fit
  have evaluated := DependentProduct.evaluate_eq base rfl fit rfl
  have reached : evaluate (((anchor parameter face).map X).apply point.val.val.1) root rfl =
      ((restrictArgument parameter face localResolution).map X).apply point :=
    Subtype.ext ((S.space X).identity point.val.val.1)
  exact mapped.symm.trans (evaluated.trans reached)

private theorem inclusion_monic {d : Nat} : Function.Injective ((inclusion face).apply (d := d)) :=
  fun _ _ same => Subtype.ext same

abbrev namedTable := SignatureNativeGuardTabulationUnits.name (inclusion face) (@inclusion_monic K face)
  (coordinate parameter face localResolution)

abbrev originalSite := localResolution.toArgument.thenMap (guardInclusion S parameter face)

private theorem named_matches (X : C.Obj) :
    ((originalSite parameter face localResolution).map X).thenMap ((anchor parameter face).map X) =
    ((namedTable parameter face localResolution).map X).thenMap ((projectTable parameter face localResolution).map X) := by
  apply Map.equal_of_apply_eq
  intro d value
  refine Sigma.ext rfl (heq_of_eq (Section.ext ?_))
  intro e probe _ _
  exact Subtype.ext (congrArg Subtype.val ((localResolution.toArgument.map X).natural value probe))

def nameFull : Morphism localResolution.arity (full parameter face localResolution) :=
  lift (anchor parameter face) (projectTable parameter face localResolution)
    (originalSite parameter face localResolution) (namedTable parameter face localResolution)
    (named_matches parameter face localResolution)

/-- A local choice names all of its restrictions on the guarded cube. -/
def nameGuard : Morphism localResolution.arity (guarded parameter face localResolution) where
  map X := ⟨fun point => ⟨((nameFull parameter face localResolution).map X).apply point,
    ((localResolution.toArgument.map X).apply point).property⟩,
    fun point sub => Subtype.ext (((nameFull parameter face localResolution).map X).natural point sub)⟩
  natural f := Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun map => map.apply point) ((nameFull parameter face localResolution).natural f))
  preserves f := Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun map => map.apply point) ((nameFull parameter face localResolution).preserves f))

theorem name_evaluate : (nameGuard parameter face localResolution).thenMap (evaluateGuard parameter face localResolution) =
    Morphism.id _ := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  exact (localResolution.arity.space X).identity point

theorem evaluate_name : (evaluateGuard parameter face localResolution).thenMap (nameGuard parameter face localResolution) =
    Morphism.id _ := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg Subtype.val (congrArg (fun map => (map.map X).apply point)
      (evaluate_over parameter face localResolution))
  · exact SignatureNativeGuardTabulationUnits.name_evaluation (inclusion face) (@inclusion_monic K face)
      (coordinate parameter face localResolution) X (((guardTable parameter face localResolution).map X).apply point)
      (((guardSlot parameter face localResolution).map X).apply point)
      (congrArg (fun map => map.apply point) (root_slot parameter face localResolution X))

end
end NatCubical.Glue.Sections.SignatureNativeGuardResolutionExtension
