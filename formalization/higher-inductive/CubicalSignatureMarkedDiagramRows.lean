import SyntacticCwFHammockWords
import CubicalSignatureSimplicialFibrantReduction

namespace NatCubical.Glue.Sections.SignatureMarkedDiagramRows

open PrincipalMatching (SortCategory)
open SyntacticCwF.Hammock (Marking)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open RoofNerves
open SignatureSimplicialFibrantReduction (nativeRealization)
open GuardedCarrierReflection.LocalizedEquivalence (compose)

universe p u v

noncomputable section

variable (J : SortCategory.{p,p}) {C : SortCategory.{u,u}} {D : SortCategory.{v,v}} (M : Marking C)

structure Move (first next : Functor J C) extends Transformation first next where
  marked : ∀ x, M.weak (component x)

private theorem Move.ext {first next : Functor J C} {a b : Move J M first next}
    (same : ∀ x, a.component x = b.component x) : a = b := by
  cases a with
  | mk a aw =>
    cases b with
    | mk b bw =>
      cases a with
      | mk a an =>
        cases b with
        | mk b bn =>
          have contents : a = b := funext same
          cases contents
          rfl

/-- One row of the relative classification diagram: horizontal diagrams
    in the original category and pointwise-marked natural transformations. -/
def category : SortCategory.{max p u,max p u} where
  Obj := Functor J C
  Hom := Move J M
  id diagram :=
    ⟨⟨fun x => C.id (diagram.obj x), fun f => (C.then_id (diagram.map f)).trans (C.id_then (diagram.map f)).symm⟩,
      fun x => M.identity (diagram.obj x)⟩
  thenDo first next :=
    ⟨compose first.toTransformation next.toTransformation, fun x => M.compose (first.marked x) (next.marked x)⟩
  id_then _ := Move.ext J M fun _ => C.id_then _
  then_id _ := Move.ext J M fun _ => C.then_id _
  assoc _ _ _ := Move.ext J M fun _ => C.assoc _ _ _

variable (N : Marking D) (F : Functor C D)
  (keep : ∀ {x y} (f : C.Hom x y), M.weak f → N.weak (F.map f))

/-- The original relative functor acts on every diagram and every
    marked refinement, with no changes to the horizontal indexing. -/
def map : Functor (category J M) (category J N) where
  obj diagram := diagram.comp F
  map f := ⟨⟨fun x => F.map (f.component x), fun arrow =>
    (F.map_comp _ _).symm.trans ((congrArg F.map (f.natural arrow)).trans (F.map_comp _ _))⟩,
    fun x => keep _ (f.marked x)⟩
  map_id _ := Move.ext J N fun _ => F.map_id _
  map_comp _ _ := Move.ext J N fun _ => F.map_comp _ _

/-- Restriction by the original horizontal map keeps the actual
    selected components and their original marks. -/
def restrict {I : SortCategory.{p,p}} (restriction : Functor I J) :
    Functor (category J M) (category I M) where
  obj diagram := restriction.comp diagram
  map f := ⟨⟨fun x => f.component (restriction.obj x), fun arrow => f.natural (restriction.map arrow)⟩,
    fun x => f.marked (restriction.obj x)⟩
  map_id _ := Move.ext I M fun _ => rfl
  map_comp _ _ := Move.ext I M fun _ => rfl

/-- Applying the relative functor and restricting the horizontal
    indexing commute strictly on the marked diagram categories. -/
theorem map_restrict {I : SortCategory.{p,p}} (restriction : Functor I J) :
    (map J M N F keep).comp (restrict J N restriction) =
      (restrict J M restriction).comp (map I M N F keep) := rfl

variable {F} {G : Functor C D} (keepNext : ∀ {x y} (f : C.Hom x y), M.weak f → N.weak (G.map f))
  (change : Transformation F G) (marked : ∀ x, N.weak (change.component x))

/-- A pointwise-marked natural comparison gives an actual natural
    transformation of the categories computing all vertical simplices. -/
def transform : Transformation (map J M N F keep) (map J M N G keepNext) where
  component diagram := ⟨⟨fun x => change.component (diagram.obj x), fun arrow => change.natural (diagram.map arrow)⟩,
    fun x => marked (diagram.obj x)⟩
  natural f := Move.ext J N fun x => change.natural (f.component x)

/-- A natural round trip with marked components acts simplicially
    in all vertical degrees for each original horizontal shape. -/
def roundtrip {F : Functor C D} {G : Functor D C}
    (keepF : ∀ {x y} (f : C.Hom x y), M.weak f → N.weak (F.map f))
    (keepG : ∀ {x y} (f : D.Hom x y), N.weak f → M.weak (G.map f))
    (compare : Transformation (Nerve.identity C) (F.comp G))
    (markedCompare : ∀ x, M.weak (compare.component x)) :
    Transformation (Nerve.identity (category J M)) ((map J M N F keepF).comp (map J N M G keepG)) :=
  ⟨fun diagram => ⟨⟨fun x => compare.component (diagram.obj x), fun f => compare.natural (diagram.map f)⟩,
    fun x => markedCompare (diagram.obj x)⟩, fun f => Move.ext J M fun x => compare.natural (f.component x)⟩

/-- Natural transformations with original marked components in both
    directions give mutually inverse maps of the completed vertical row
    nerves. The horizontal shape may be any finite ordinal diagram,
    or any other small diagram. -/
def realizedInverse {D' : SortCategory.{u,u}} (N' : Marking D') {F : Functor C D'} {G : Functor D' C}
    (keepF : ∀ {x y} (f : C.Hom x y), M.weak f → N'.weak (F.map f))
    (keepG : ∀ {x y} (f : D'.Hom x y), N'.weak f → M.weak (G.map f))
    (left : Transformation (Nerve.identity C) (F.comp G)) (leftMarked : ∀ x, M.weak (left.component x))
    (right : Transformation (Nerve.identity D') (G.comp F)) (rightMarked : ∀ x, N'.weak (right.component x)) :
    Inverse (nativeRealization.nerveFunctor.map (map J M N' F keepF)) := by
  let before := map J M N' F keepF
  let after := map J N' M G keepG
  let evaluate := nativeRealization.nerveFunctor
  refine ⟨evaluate.map after, ?_, ?_⟩
  · exact (evaluate.map_comp before after).symm.trans
      ((nativeRealization.nerveZigzag (.step (Nerve.transformationHomotopy
        (roundtrip J M N' keepF keepG left leftMarked)))).symm.trans (evaluate.map_id _))
  · exact (evaluate.map_comp after before).symm.trans
      ((nativeRealization.nerveZigzag (.step (Nerve.transformationHomotopy
        (roundtrip J N' M keepG keepF right rightMarked)))).symm.trans (evaluate.map_id _))

end
end NatCubical.Glue.Sections.SignatureMarkedDiagramRows
