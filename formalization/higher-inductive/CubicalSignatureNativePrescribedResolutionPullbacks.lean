import CubicalSignatureNativePrescribedResolutions
import CubicalSignatureNativePrefixShapePullbacks

namespace NatCubical.Glue.Sections.SignatureNativePrescribedResolutionPullbacks

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixSharedResolutions (Resolution)
open SignatureNativePrescribedResolutions (Prescribed)
open SignatureNativePrescribedResolutionFibres (Respects)
open SignatureNativePrefixRuleCompilation (guardShape)
open SignatureNativePrefixShapePullbacks (AtPullback)
open SignatureNativeGuardedCellFilling (pullFace)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Pullback)
open RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B K : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} {resolution : Resolution S} {parameter : Morphism S (external P K)}
  {face : CofibrantParameterFace Cofibrations.original K} (chosen : Prescribed resolution parameter face)

set_option hygiene false in
local notation "originalGuard" => (fun X => pullFace face (parameter.map X))

section Detection

variable {A T : C.Obj} (arrow : C.Hom A T) {d e : Nat} (value : (resolution.arity.space A).At d) (probe : CubeSub d e)

private theorem visible_change (active : (originalGuard A).Holds ((resolution.toArgument.map A).apply ((resolution.arity.space A).restrict value probe))) :
    (originalGuard T).Holds ((resolution.toArgument.map T).apply ((resolution.arity.space T).restrict ((resolution.arity.change arrow).apply value) probe)) := by
  let point := (resolution.arity.space A).restrict value probe
  have base : (resolution.toArgument.map T).apply ((resolution.arity.space T).restrict ((resolution.arity.change arrow).apply value) probe) =
      (S.change arrow).apply ((resolution.toArgument.map A).apply point) :=
    (congrArg (resolution.toArgument.map T).apply ((resolution.arity.change arrow).natural value probe)).trans
      (congrArg (fun map => map.apply point) (resolution.toArgument.natural arrow)).symm
  have clock := (congrArg (parameter.map T).apply base).trans
    (congrArg (fun map => map.apply ((resolution.toArgument.map A).apply point)) (parameter.natural arrow)).symm
  exact (congrArg (fun value => face.Holds value) clock).mpr active

private theorem checks_after
    (active : (originalGuard A).Holds ((resolution.toArgument.map A).apply ((resolution.arity.space A).restrict value probe)))
    (fixed : Respects (resolution.toArgument.map T) (originalGuard T) (chosen.value.map T) ((resolution.arity.change arrow).apply value)) :
    (resolution.arity.change arrow).apply ((resolution.arity.space A).restrict value probe) =
      (resolution.arity.change arrow).apply ((chosen.value.map A).apply ⟨(resolution.toArgument.map A).apply ((resolution.arity.space A).restrict value probe), active⟩) := by
  let prior := (resolution.arity.space A).restrict value probe
  let point : ((guardShape S parameter face).space A).At e := ⟨(resolution.toArgument.map A).apply prior, active⟩
  have moved := (resolution.arity.change arrow).natural value probe
  have base := (congrArg (resolution.toArgument.map T).apply moved).trans (congrArg (fun map => map.apply prior) (resolution.toArgument.natural arrow)).symm
  exact moved.symm.trans ((fixed probe (visible_change arrow value probe active)).trans
    ((congrArg (chosen.value.map T).apply (Subtype.ext base)).trans
      (congrArg (fun map => map.apply point) (chosen.value.natural arrow)).symm))

end Detection

variable {X Y Z : C.Obj} {l : C.Hom X Z} {r : C.Hom Y Z} (cone : Pullback l r)
  (original : AtPullback resolution.arity cone)

private abbrev Pair := (chosen.arity.change r).pullback (chosen.arity.change l)

private def forgetPair : Map (Pair chosen (l := l) (r := r)) ((resolution.arity.change r).pullback (resolution.arity.change l)) where
  apply point := ⟨(point.val.1.val, point.val.2.val), congrArg Subtype.val point.property⟩
  natural _ _ := rfl

private theorem paired_respects {d : Nat} (point : (Pair chosen (l := l) (r := r)).At d) :
    Respects (resolution.toArgument.map cone.apex) (originalGuard cone.apex) (chosen.value.map cone.apex)
      (original.unpack.apply ((forgetPair chosen).apply point)) := by
  let query := (forgetPair chosen).apply point
  let result := original.unpack.apply query
  have one : (resolution.arity.change cone.left).apply result = point.val.1.val :=
    congrArg (fun map => map.apply query) original.unpack_left
  have two : (resolution.arity.change cone.right).apply result = point.val.2.val :=
    congrArg (fun map => map.apply query) original.unpack_right
  intro e probe active
  exact original.ext_at
    (checks_after chosen cone.left result probe active (one.symm ▸ point.val.1.property))
    (checks_after chosen cone.right result probe active (two.symm ▸ point.val.2.property))

/-- The constrained arity preserves each chosen model pullback preserved
by the original resolution. The two projections jointly detect its exact
guarded readings, including every mixed substitution. -/
def preserves : AtPullback chosen.arity cone where
  square := Map.equal_of_apply_eq fun point => Subtype.ext (congrArg (fun map => map.apply point.val) original.square)
  unpack := ⟨fun point => ⟨original.unpack.apply ((forgetPair chosen).apply point), paired_respects chosen cone original point⟩,
    fun point sub => Subtype.ext ((original.unpack.natural ((forgetPair chosen).apply point) sub).trans
      (congrArg original.unpack.apply ((forgetPair chosen).natural point sub)))⟩
  unpack_left := Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun map => map.apply ((forgetPair chosen).apply point)) original.unpack_left)
  unpack_right := Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun map => map.apply ((forgetPair chosen).apply point)) original.unpack_right)
  unpack_pair point := Subtype.ext (original.unpack_pair point.val)

end
end NatCubical.Glue.Sections.SignatureNativePrescribedResolutionPullbacks
