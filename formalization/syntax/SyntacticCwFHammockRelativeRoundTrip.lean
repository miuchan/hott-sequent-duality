import SyntacticCwFHammockMarkedTransformationInversion
import CubicalSignatureSimplicialFibrantReduction

namespace SyntacticCwF.Hammock.RelativeRoundTrip

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial Realization)

universe u v w

noncomputable section

variable {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)
  {C D : SortCategory.{u,u}} (M : Marking C) (N : Marking D)

/-- A marked unit for a relative endofunctor proves inversion on
    each original hammock mapping simplicial set. -/
def fromUnit (F : Functor C C) (preserve : ∀ {A B} (f : C.Hom A B), M.weak f → M.weak (F.map f))
    (unit : Transformation (Nerve.identity C) F) (marked : ∀ X, M.weak (unit.component X)) (X Y : C.Obj) :
    Inverse (eval.functor.map (mapMappingSpace M F preserve X Y)) :=
  MarkedTransformation.inverseOfFirst M eval M (Nerve.identity C) F unit (fun _ mark => mark)
    preserve marked X Y ((mapMappingSpace_identity M X Y).symm ▸
      eval.strictInverse (Simplicial.Map.identity _) (Simplicial.Map.identity _) rfl rfl)

private def firstOfPair {A B C D : T.Obj} {f : T.Hom A B} {g : T.Hom B C} {h : T.Hom C D}
    (front : Inverse (T.thenDo f g)) (back : Inverse (T.thenDo g h)) : Inverse f where
  inv := T.thenDo g front.inv
  forward_inv := (T.assoc _ _ _).symm.trans front.forward_inv
  inv_forward := by
    apply Inverse.cancel_right back
    calc
      T.thenDo (T.thenDo (T.thenDo g front.inv) f) (T.thenDo g h) =
          T.thenDo g (T.thenDo front.inv (T.thenDo f (T.thenDo g h))) :=
        (T.assoc _ _ _).trans (T.assoc _ _ _)
      _ = T.thenDo g (T.thenDo front.inv (T.thenDo (T.thenDo f g) h)) :=
        congrArg (fun value => T.thenDo g (T.thenDo front.inv value)) (T.assoc _ _ _).symm
      _ = T.thenDo g (T.thenDo (T.thenDo front.inv (T.thenDo f g)) h) :=
        congrArg (T.thenDo g) (T.assoc _ _ _).symm
      _ = T.thenDo (T.id B) (T.thenDo g h) :=
        (congrArg (fun m => T.thenDo g (T.thenDo m h)) front.inv_forward).trans
          ((congrArg (T.thenDo g) (T.id_then h)).trans (T.id_then _).symm)

variable (F : Functor C D) (G : Functor D C)
  (keepF : ∀ {A B} (f : C.Hom A B), M.weak f → N.weak (F.map f))
  (keepG : ∀ {A B} (f : D.Hom A B), N.weak f → M.weak (G.map f))

/-- Invert the actual hammock map from inversion of the two realized
    round trips. The proof uses their strict simplicial composition
    laws and cancellation in the realized category. -/
def inverseOfRoundTrips (X Y : C.Obj)
    (source : Inverse (eval.functor.map
      (mapMappingSpace M (F.comp G) (fun f mark => keepG (F.map f) (keepF f mark)) X Y)))
    (target : Inverse (eval.functor.map
      (mapMappingSpace N (G.comp F) (fun f mark => keepF (G.map f) (keepG f mark)) (F.obj X) (F.obj Y)))) :
    Inverse (eval.functor.map (mapMappingSpace N F keepF X Y)) := by
  let f := mapMappingSpace N F keepF X Y
  let g := mapMappingSpace M G keepG (F.obj X) (F.obj Y)
  let h := mapMappingSpace N F keepF (G.obj (F.obj X)) (G.obj (F.obj Y))
  have front := (eval.functor.map_comp f g).symm.trans
    (congrArg eval.functor.map (mapMappingSpace_comp N F keepF M G keepG X Y))
  have back := (eval.functor.map_comp g h).symm.trans
    (congrArg eval.functor.map (mapMappingSpace_comp M G keepG N F keepF (F.obj X) (F.obj Y)))
  exact firstOfPair (front.symm ▸ source) (back.symm ▸ target)

/-- Resolve the mapping-space comparison by the two actual pointwise
    marked natural units, without appealing to recognition of
    classification diagrams. -/
def inverseOfUnits (source : Transformation (Nerve.identity C) (F.comp G))
    (sourceMarked : ∀ X, M.weak (source.component X))
    (target : Transformation (Nerve.identity D) (G.comp F))
    (targetMarked : ∀ X, N.weak (target.component X)) (X Y : C.Obj) :
    Inverse (eval.functor.map (mapMappingSpace N F keepF X Y)) :=
  inverseOfRoundTrips eval M N F G keepF keepG X Y
    (fromUnit eval M (F.comp G) _ source sourceMarked X Y)
    (fromUnit eval N (G.comp F) _ target targetMarked (F.obj X) (F.obj Y))

end
end SyntacticCwF.Hammock.RelativeRoundTrip
