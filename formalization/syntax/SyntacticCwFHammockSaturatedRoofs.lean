import SyntacticCwFHammockLocalizationReadback
import SyntacticCwFHammockRoofNaturality

namespace SyntacticCwF.Hammock.SaturatedRoofs

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open OperationalHypercovers (Cocycle)
open GuardedCarrierReflection
open RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C)

private def identityInverse {D : SortCategory} (x : D.Obj) : Inverse (D.id x) := ⟨_, D.id_then _, D.id_then _⟩

private def cancelRight {D : SortCategory} {X Y Z : D.Obj} {f : D.Hom X Y} {g : D.Hom Y Z}
    (right : Inverse g) (both : Inverse (D.thenDo f g)) : Inverse f :=
  InvertibleSquare.top (D.id_then (D.thenDo f g)).symm (identityInverse X) right both

private def cancelLeft {D : SortCategory} {X Y Z : D.Obj} {f : D.Hom X Y} {g : D.Hom Y Z}
    (left : Inverse f) (both : Inverse (D.thenDo f g)) : Inverse g :=
  InvertibleSquare.bottom (D.then_id (D.thenDo f g)) left (identityInverse Z) both

private abbrev graph := Components.inclusion M

/-- Saturate the marking using the components of the original reduced
    hammock. This records invertibility of the actual forward vertex. -/
def marking : Marking C where
  weak f := Nonempty (Inverse ((graph M).map f))
  identity X := ⟨((graph M).map_id X).symm ▸ identityInverse (D := Components.category M) X⟩
  compose first next := ⟨((graph M).map_comp _ _).symm ▸
    composeInverse (Classical.choice first) (Classical.choice next)⟩

theorem includesOriginal {X Y : C.Obj} (f : C.Hom X Y) (mark : M.weak f) : (marking M).weak f :=
  ⟨Components.marked_inverse M f mark⟩

theorem cancel_right {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z}
    (right : (marking M).weak g) (both : (marking M).weak (C.thenDo f g)) : (marking M).weak f :=
  ⟨cancelRight (Classical.choice right) ((graph M).map_comp f g ▸ Classical.choice both)⟩

theorem cancel_left {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z}
    (left : (marking M).weak f) (both : (marking M).weak (C.thenDo f g)) : (marking M).weak g :=
  ⟨cancelLeft (Classical.choice left) ((graph M).map_comp f g ▸ Classical.choice both)⟩

/-- Every original strict refinement belongs to the saturated class,
    by its actual left triangle. -/
theorem refinement_marked {X Y : C.Obj} {r s : Cocycle M.weak X Y} (move : Cocycle.Refinement M.weak r s) :
    (marking M).weak move.value :=
  cancel_right M (includesOriginal M s.left s.cover) (move.left.symm ▸ includesOriginal M r.left r.cover)

/-- Enter the full reduced hammock with saturated marks using exactly
    the original two roof legs and all strict refinements. -/
def entrance (X Y : C.Obj) := RoofWords.toHammock (marking M) M.weak (X := X) (Y := Y)
  (refinement_marked M) (includesOriginal M)

private abbrev enterComponents := Components.mapComponents M (marking M) (Nerve.identity C) (includesOriginal M)

/-- The comparison on components coming from the actual inclusion of
    hammock simplices, with identity on objects. -/
def componentInclusion := enterComponents M

def componentReturn : Functor (Components.category (marking M)) (Components.category M) :=
  Components.descend (marking M) (graph M) (fun _ mark => mark)

theorem componentReturn_graph : (Components.inclusion (marking M)).comp (componentReturn M) = graph M :=
  Components.descend_agrees (marking M) (graph M) (fun _ mark => mark)

theorem componentInclusion_return : (componentInclusion M).comp (componentReturn M) = Nerve.identity (Components.category M) := by
  obtain ⟨_, _, unique⟩ := Components.universal M (graph M) (fun f mark => ⟨Components.marked_inverse M f mark⟩)
  have first : (graph M).comp ((componentInclusion M).comp (componentReturn M)) = graph M :=
    (congrArg (fun F => F.comp (componentReturn M))
      (Components.mapComponents_graph M (marking M) (Nerve.identity C) (includesOriginal M))).trans (componentReturn_graph M)
  exact (unique _ first).trans (unique _ rfl).symm

theorem componentReturn_inclusion : (componentReturn M).comp (componentInclusion M) = Nerve.identity (Components.category (marking M)) := by
  let G := Components.inclusion (marking M)
  obtain ⟨_, _, unique⟩ := Components.universal (marking M) G (fun f mark => ⟨Components.marked_inverse (marking M) f mark⟩)
  have first : G.comp ((componentReturn M).comp (componentInclusion M)) = G :=
    (congrArg (fun F => F.comp (componentInclusion M)) (componentReturn_graph M)).trans
      (Components.mapComponents_graph M (marking M) (Nerve.identity C) (includesOriginal M))
  exact (unique _ first).trans (unique _ rfl).symm

section Naturality

variable {D : SortCategory.{u,u}} (N : Marking D) (F : Functor C D)
  (preserves : ∀ {X Y} (f : C.Hom X Y), M.weak f → N.weak (F.map f))

private theorem compareGraph {D E : SortCategory} {F G : Functor D E} (same : F = G)
    {X Y : D.Obj} (f : D.Hom X Y) : HEq (F.map f) (G.map f) := by cases same; rfl

include preserves in
theorem preservesSaturation {X Y : C.Obj} (f : C.Hom X Y) (mark : (marking M).weak f) :
    (marking N).weak (F.map f) :=
  ⟨(eq_of_heq (compareGraph (Components.mapComponents_graph M N F preserves) f)) ▸
    mapInverse (Components.mapComponents M N F preserves) (Classical.choice mark)⟩

/-- The actual roof entrance commutes with the full hammock map after
    applying the saturated markings. -/
theorem entrance_natural (X Y : C.Obj) :
    (entrance M X Y).thenMap (mapMappingSpace (marking N) F (preservesSaturation M N F preserves) X Y) =
      (Simplicial.nerveMap (RoofWords.mapRoof F M.weak N.weak preserves X Y)).thenMap (entrance N (F.obj X) (F.obj Y)) :=
  RoofWords.toHammock_natural F M.weak N.weak preserves X Y (marking M) (marking N)
    (preservesSaturation M N F preserves) (refinement_marked M) (refinement_marked N)
    (includesOriginal M) (includesOriginal N)

end Naturality
end
end SyntacticCwF.Hammock.SaturatedRoofs
