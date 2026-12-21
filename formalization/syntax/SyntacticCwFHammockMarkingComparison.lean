import SyntacticCwFHammockSaturatedRoofs

namespace SyntacticCwF.Hammock.MarkingComparison

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection
open OperationalHypercovers (Cocycle)
open RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (small large : Marking C)
  (includeMark : ∀ {X Y} (f : C.Hom X Y), small.weak f → large.weak f)
  (invertSmall : ∀ {X Y} (f : C.Hom X Y), large.weak f →
    Nonempty (Inverse ((Components.inclusion small).map f)))

/-- The ordinary comparison is the map induced by the original
    hammock inclusion, with the identity on its objects. -/
abbrev forward :=
  Components.mapComponents small large (Nerve.identity C) includeMark

def backward : Functor (Components.category large) (Components.category small) :=
  Components.descend large (Components.inclusion small) invertSmall

theorem backward_graph :
    (Components.inclusion large).comp (backward small large invertSmall) = Components.inclusion small :=
  Components.descend_agrees large (Components.inclusion small) invertSmall

theorem forward_backward :
    (forward small large includeMark).comp (backward small large invertSmall) =
      Nerve.identity (Components.category small) := by
  let G := Components.inclusion small
  obtain ⟨_, _, unique⟩ := Components.universal small G
    (fun f marked => ⟨Components.marked_inverse small f marked⟩)
  have reads : G.comp ((forward small large includeMark).comp (backward small large invertSmall)) = G :=
    (congrArg (fun F => F.comp (backward small large invertSmall))
      (Components.mapComponents_graph small large (Nerve.identity C) includeMark)).trans
      (backward_graph small large invertSmall)
  exact (unique _ reads).trans (unique _ rfl).symm

theorem backward_forward :
    (backward small large invertSmall).comp (forward small large includeMark) =
      Nerve.identity (Components.category large) := by
  let G := Components.inclusion large
  obtain ⟨_, _, unique⟩ := Components.universal large G
    (fun f marked => ⟨Components.marked_inverse large f marked⟩)
  have reads : G.comp ((backward small large invertSmall).comp (forward small large includeMark)) = G :=
    (congrArg (fun F => F.comp (forward small large includeMark)) (backward_graph small large invertSmall)).trans
      (Components.mapComponents_graph small large (Nerve.identity C) includeMark)
  exact (unique _ reads).trans (unique _ rfl).symm

private theorem map_heq {D E : SortCategory} {F G : Functor D E} (same : F = G)
    {X Y : D.Obj} (f : D.Hom X Y) : HEq (F.map f) (G.map f) := by cases same; rfl

include includeMark invertSmall in
/-- A weaker input class with the same inverted arrows on components
    has exactly the same saturation, as a predicate on original maps. -/
theorem saturates_iff {X Y : C.Obj} (f : C.Hom X Y) :
    (SaturatedRoofs.marking small).weak f ↔ (SaturatedRoofs.marking large).weak f := by
  constructor
  · exact SaturatedRoofs.preservesSaturation small large (Nerve.identity C) includeMark f
  · intro weak
    have reads := eq_of_heq (map_heq (backward_graph small large invertSmall) f)
    exact ⟨reads ▸ mapInverse (backward small large invertSmall) (Classical.choice weak)⟩

private theorem markingExt {M N : Marking C}
    (reads : ∀ {X Y} (f : C.Hom X Y), M.weak f ↔ N.weak f) : M = N := by
  cases M with
  | mk weak id comp =>
    cases N with
    | mk other id' comp' =>
      have same : @weak = @other := funext fun _ => funext fun _ => funext fun f => propext (reads f)
      cases same
      rfl

include includeMark invertSmall in
theorem saturation_eq :
    SaturatedRoofs.marking small = SaturatedRoofs.marking large :=
  markingExt (saturates_iff small large includeMark invertSmall)

/-- On the saturated classes the enlargement has a strict inverse
    on the actual reduced hammock simplicial sets in every degree. -/
def saturatedInverse (X Y : C.Obj) :
    Inverse (E := Simplicial.category)
      (mapMappingSpace (SaturatedRoofs.marking large) (Nerve.identity C)
        (fun f => (saturates_iff small large includeMark invertSmall f).mp) X Y) := by
  let S := SaturatedRoofs.marking small
  let L := SaturatedRoofs.marking large
  let move := fun {A B} (f : C.Hom A B) => (saturates_iff small large includeMark invertSmall f).mp
  let come := fun {A B} (f : C.Hom A B) => (saturates_iff small large includeMark invertSmall f).mpr
  exact ⟨mapMappingSpace S (Nerve.identity C) come X Y,
    (mapMappingSpace_comp L (Nerve.identity C) move S (Nerve.identity C) come X Y).trans
      (mapMappingSpace_identity S X Y),
    (mapMappingSpace_comp S (Nerve.identity C) come L (Nerve.identity C) move X Y).trans
      (mapMappingSpace_identity L X Y)⟩

/-- The actual saturated roof entrances compare along the original
    widening, preserving every strict roof refinement. -/
theorem saturatedEntrance_reads (X Y : C.Obj) :
    (SaturatedRoofs.entrance small X Y).thenMap
      (mapMappingSpace (SaturatedRoofs.marking large) (Nerve.identity C)
        (fun f => (saturates_iff small large includeMark invertSmall f).mp) X Y) =
      (Simplicial.nerveMap (RoofWords.mapRoof (Nerve.identity C) small.weak large.weak includeMark X Y)).thenMap
        (SaturatedRoofs.entrance large X Y) :=
  SaturatedRoofs.entrance_natural small large (Nerve.identity C) includeMark X Y

end
end SyntacticCwF.Hammock.MarkingComparison
