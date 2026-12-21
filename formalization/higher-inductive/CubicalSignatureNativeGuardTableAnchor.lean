import CubicalSignatureNativePrefixTables
import CubicalSignatureNativePrefixRuleCompilation
import CubicalPresheafLineExtension

namespace NatCubical.Glue.Sections.SignatureNativeGuardTableAnchor

open BoundSides (CubeSub)
open DependentProduct (Section)
open FibreAxes (specialize lift_specialize_exterior)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixRuleCompilation (guardShape guardInclusion)
open SignatureNativePrefixTables (tabulate tabulateParameter)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B K : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} (parameter : Morphism S (external P K)) (face : CofibrantParameterFace Cofibrations.original K)

/-- The original guarded input determines its actual inspected external face slot. -/
def slot : Morphism (guardShape S parameter face) (external P (faceContext face)) where
  map X := ⟨fun point => ⟨(parameter.map X).apply point.val, point.property⟩,
    fun point sub => Subtype.ext ((parameter.map X).natural point.val sub)⟩
  natural f := Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun map => map.apply point.val) (parameter.natural f))
  preserves f := Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun map => map.apply point.val) (parameter.preserves f))

abbrev table := tabulate (inclusion face) (slot parameter face)

/-- A generalized slot above the restricted parameter uniquely names the
original guarded probe, including its whole source cube. -/
def probe (X : C.Obj) {d e : Nat} (point : (S.space X).At d) (sub : CubeSub d e)
    (position : (faceContext face).At e) (named : position.val = K.restrict ((parameter.map X).apply point) sub) :
    ((guardShape S parameter face).space X).At e :=
  ⟨(S.space X).restrict point sub,
    (congrArg (fun value => face.Holds value) (named.trans ((parameter.map X).natural point sub))).mp position.property⟩

theorem probe_slot (X : C.Obj) {d e : Nat} (point : (S.space X).At d) (sub : CubeSub d e)
    (position : (faceContext face).At e) (named : position.val = K.restrict ((parameter.map X).apply point) sub) :
    ((slot parameter face).map X).apply (probe parameter face X point sub position named) = position :=
  Subtype.ext (((parameter.map X).natural point sub).symm.trans named.symm)

def sectionAt (X : C.Obj) {d : Nat} (point : (S.space X).At d) :
    Section (inclusion face) ((slot parameter face).map X) ((parameter.map X).apply point) where
  apply sub position named := probe parameter face X point sub position named
  atArgument sub position named := probe_slot parameter face X point sub position named
  natural sub _ _ next _ := Subtype.ext ((S.space X).compose point sub next)
  congruent same _ _ _ := Subtype.ext ((S.space X).congruent point same)

private def anchorMap (X : C.Obj) : Map (S.space X) ((table parameter face).space X) where
  apply point := ⟨(parameter.map X).apply point, sectionAt parameter face X point⟩
  natural point sub := Sigma.ext ((parameter.map X).natural point sub)
    (Section.dependent_ext ((parameter.map X).natural point sub) fun probe _ _ _ =>
      Subtype.ext ((S.space X).compose point sub probe).symm)

/-- Tabulate the exact guard of each original argument over all generalized
external slots. A mixed probe of a model trajectory is evaluated using its
original exterior restriction and its actual last coordinate. -/
def anchor : Morphism S (table parameter face) where
  map := anchorMap parameter face
  natural {X Y} f := by
    apply Map.equal_of_apply_eq
    intro d point
    have same : (parameter.map X).apply point = (parameter.map Y).apply ((S.change f).apply point) :=
      congrArg (fun map => map.apply point) (parameter.natural f)
    refine Sigma.ext same (Section.dependent_ext same ?_)
    intro e sub _ _ _
    exact Subtype.ext ((S.change f).natural point sub).symm
  preserves {_ Y} f := by
    apply Map.equal_of_apply_eq
    intro d point
    have same : K.restrict ((parameter.map (P f).apex).apply point) CubeSub.weaken =
        (parameter.map Y).apply ((S.motion f).apply point) :=
      congrArg (fun map => map.apply point) (parameter.preserves f)
    refine Sigma.ext same (Section.dependent_ext same ?_)
    intro e sub position before after
    let whole := (S.motion f).apply point
    let old := exteriorMap sub
    let tick := specialize (sub 0)
    apply Subtype.ext
    change (S.space Y).restrict ((S.motion f).apply ((S.space (P f).apex).restrict point old)) tick =
      (S.space Y).restrict whole sub
    exact (congrArg (fun value => (S.space Y).restrict value tick) ((S.motion f).natural point old).symm).trans
      (((S.space Y).compose whole old.lift tick).trans
        (congrArg ((S.space Y).restrict whole) (lift_specialize_exterior sub)))

theorem anchor_parameter : (anchor parameter face).thenMap (tabulateParameter (inclusion face) (slot parameter face)) = parameter :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)

end
end NatCubical.Glue.Sections.SignatureNativeGuardTableAnchor
