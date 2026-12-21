import SyntacticCwFHammockOrdinaryLocalization
import SyntacticCwFHammockForwardFunctoriality
import SyntacticCwFHammockComponentActions
import CubicalSignatureLocalizationTransformations

namespace SyntacticCwF.Hammock.Components

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial Realization)
open GuardedCarrierReflection (mapInverse)

universe u v w
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C)

abbrev Localized := GuardedCarrierReflection.Localization.category M.weak
private abbrev quotient := GuardedCarrierReflection.Localization.includeMaps M.weak

/-- Read the class of a reduced hammock by evaluating its marked
    backwards columns in the ordinary word localization. -/
def toWords : Functor (category M) (Localized M) :=
  descend M (quotient M) (fun f mark => ⟨GuardedCarrierReflection.Localization.inverts M.weak f mark⟩)

/-- Read a word of the ordinary localization in the component
    category of the actual reduced hammock. -/
def fromWords : Functor (Localized M) (category M) :=
  GuardedCarrierReflection.Localization.descend M.weak (inclusion M) (marked_inverse M)

theorem toWords_graph : (inclusion M).comp (toWords M) = quotient M :=
  descend_agrees M _ (fun f mark => ⟨GuardedCarrierReflection.Localization.inverts M.weak f mark⟩)

theorem fromWords_graph : (quotient M).comp (fromWords M) = inclusion M :=
  GuardedCarrierReflection.Localization.descend_graph M.weak _ _

theorem toWords_fromWords : (toWords M).comp (fromWords M) = Nerve.identity (category M) := by
  obtain ⟨_, _, unique⟩ := universal M (inclusion M) (fun f mark => ⟨marked_inverse M f mark⟩)
  exact (unique _ ((congrArg (fun t => t.comp (fromWords M)) (toWords_graph M)).trans (fromWords_graph M))).trans
    (unique _ rfl).symm

theorem fromWords_toWords : (fromWords M).comp (toWords M) = Nerve.identity (Localized M) := by
  let inv : ∀ {A B : C.Obj} (f : C.Hom A B), M.weak f → Inverse ((quotient M).map f) :=
    fun f mark => GuardedCarrierReflection.Localization.inverts M.weak f mark
  exact (GuardedCarrierReflection.Localization.descend_unique M.weak (quotient M) inv _
    ((congrArg (fun t => t.comp (toWords M)) (fromWords_graph M)).trans (toWords_graph M))).trans
    (GuardedCarrierReflection.Localization.descend_unique M.weak (quotient M) inv _ rfl).symm

private theorem map_eq_of_functor_eq {C D : SortCategory} {F G : Functor C D} (same : F = G)
    {A B : C.Obj} (f : C.Hom A B) : HEq (F.map f) (G.map f) := by cases same; rfl

/-- The ordinary inverse of a graph arrow transfers to that exact
    forward point of the reduced hammock. -/
def inverseFromWords {A B : C.Obj} (arrow : C.Hom A B) (inverse : Inverse ((quotient M).map arrow)) :
    Inverse ((inclusion M).map arrow) :=
  have reads : (fromWords M).map ((quotient M).map arrow) = (inclusion M).map arrow :=
    eq_of_heq (map_eq_of_functor_eq (fromWords_graph M) arrow)
  reads ▸ mapInverse (fromWords M) inverse

variable {D : SortCategory.{u,u}} (N : Marking D) (F : Functor C D)
  (keeps : ∀ {A B} (arrow : C.Hom A B), M.weak arrow → N.weak (F.map arrow))

private theorem mapEdge {A B : C.Obj} {a b : Grade M 0 A B}
    (edge : Edge (mappingSpace M A B) a b) :
    Edge (mappingSpace N (F.obj A) (F.obj B))
      ((mapMappingSpace N F keeps A B).apply a) ((mapMappingSpace N F keeps A B).apply b) := by
  obtain ⟨line, lower, upper⟩ := edge
  let M := mapMappingSpace N F keeps A B
  exact ⟨M.apply line, (M.natural _ _).symm.trans (congrArg M.apply lower),
    (M.natural _ _).symm.trans (congrArg M.apply upper)⟩

/-- The functor on components acts by the actual simplicial map of
    reduced hammocks, including on composite words. -/
def mapComponents : Functor (category M) (category N) where
  obj := F.obj
  map {A B} := Quot.lift (fun a => classOf ((mapMappingSpace N F keeps A B).apply a))
    (fun _ _ edge => Quot.sound (mapEdge M N F keeps edge))
  map_id A := congrArg classOf ((mapDegree N F keeps 0).map_id A)
  map_comp first next := Quot.inductionOn first (fun a => Quot.inductionOn next (fun b =>
    congrArg classOf ((mapDegree N F keeps 0).map_comp a b)))

theorem mapComponents_graph : (inclusion M).comp (mapComponents M N F keeps) = F.comp (inclusion N) :=
  Functor.ext_pointwise (fun _ => rfl) (fun {A B} arrow => heq_of_eq
    (congrArg (fun point : Simplicial.Map Simplicial.Point (mappingSpace N (F.obj A) (F.obj B)) =>
      classOf (point.apply (n := 0) PUnit.unit)) (mapMappingSpace_forward M N F keeps arrow)))

abbrev mapWords := GuardedCarrierReflection.Localization.descend M.weak (F.comp (quotient N))
  (fun arrow mark => GuardedCarrierReflection.Localization.inverts N.weak (F.map arrow) (keeps arrow mark))

theorem toWords_natural : (mapComponents M N F keeps).comp (toWords N) = (toWords M).comp (mapWords M N F keeps) := by
  let W := F.comp (quotient N)
  have preserved : Evaluation.Inverts M W := fun f mark =>
    ⟨GuardedCarrierReflection.Localization.inverts N.weak (F.map f) (keeps f mark)⟩
  obtain ⟨_, _, unique⟩ := universal M W preserved
  have first : (inclusion M).comp ((mapComponents M N F keeps).comp (toWords N)) = W :=
    (congrArg (fun t => t.comp (toWords N)) (mapComponents_graph M N F keeps)).trans
    (congrArg (Functor.comp F) (toWords_graph N))
  have next : (inclusion M).comp ((toWords M).comp (mapWords M N F keeps)) = W :=
    (congrArg (fun t => t.comp (mapWords M N F keeps)) (toWords_graph M)).trans
    (GuardedCarrierReflection.Localization.descend_graph M.weak W _)
  exact (unique _ first).trans (unique _ next).symm

private def unitOfEq {T : SortCategory} {G : Functor T T} (same : G = Nerve.identity T) :
    Transformation (Nerve.identity T) G := by
  cases same
  exact ⟨T.id, fun f => (T.then_id f).trans (T.id_then f).symm⟩

private def counitOfEq {T : SortCategory} {G : Functor T T} (same : G = Nerve.identity T) :
    Transformation G (Nerve.identity T) := by
  cases same
  exact ⟨T.id, fun f => (T.then_id f).trans (T.id_then f).symm⟩

private def unitOfEqInverse {T : SortCategory} {G : Functor T T} (same : G = Nerve.identity T) (A : T.Obj) :
    Inverse ((unitOfEq same).component A) := by
  cases same
  exact ⟨T.id A, T.id_then _, T.id_then _⟩

private def counitOfEqInverse {T : SortCategory} {G : Functor T T} (same : G = Nerve.identity T) (A : T.Obj) :
    Inverse ((counitOfEq same).component A) := by
  cases same
  exact ⟨T.id A, T.id_then _, T.id_then _⟩

/-- The comparison between the two ordinary localizations uses
    identity maps on objects and the two exact word readings. -/
def wordsEquivalence : GuardedCarrierReflection.LocalizedEquivalence.Data (category M) (Localized M) where
  forward := toWords M
  backward := fromWords M
  unit := unitOfEq (toWords_fromWords M)
  counit := counitOfEq (fromWords_toWords M)
  unitInverse := unitOfEqInverse (toWords_fromWords M)
  counitInverse := counitOfEqInverse (fromWords_toWords M)

end
end SyntacticCwF.Hammock.Components
