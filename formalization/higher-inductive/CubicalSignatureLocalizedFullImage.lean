import CubicalSignatureLocalizationTransformations

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection.LocalizedEquivalence

open PrincipalMatching (SortCategory)
open RoofLocalization (Functor Inverse)

universe u v w

noncomputable section

variable {C : SortCategory.{u,v}} {Models : Type w} (present : Models → C.Obj)

/-- Retain the given models and all the arrows between their images. -/
def fullImage : SortCategory where
  Obj := Models
  Hom X Y := C.Hom (present X) (present Y)
  id X := C.id (present X)
  thenDo := C.thenDo
  id_then := C.id_then
  then_id := C.then_id
  assoc := C.assoc

def includeFullImage : Functor (fullImage present) C where
  obj := present
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

variable (select : C.Obj → Models) (toOriginal : ∀ X, C.Hom (present (select X)) X)
  (invert : ∀ X, Inverse (toOriginal X))

private abbrev lifted {X Y : C.Obj} (f : C.Hom X Y) :=
  C.thenDo (toOriginal X) (C.thenDo f (invert Y).inv)

private theorem lifted_reads {X Y : C.Obj} (f : C.Hom X Y) :
    C.thenDo (lifted present select toOriginal invert f) (toOriginal Y) = C.thenDo (toOriginal X) f := by
  let finish := invert Y
  exact (C.assoc _ _ _).trans
    (congrArg (C.thenDo (toOriginal X)) ((C.assoc _ _ _).trans
      ((congrArg (C.thenDo f) finish.inv_forward).trans (C.then_id f))))

private def restore : Functor C (fullImage present) where
  obj := select
  map f := lifted present select toOriginal invert f
  map_id X := by
    apply Inverse.cancel_right (invert X)
    exact (lifted_reads present select toOriginal invert (C.id X)).trans ((C.then_id _).trans (C.id_then _).symm)
  map_comp {X Y Z} f g := by
    apply Inverse.cancel_right (invert Z)
    change C.thenDo (lifted present select toOriginal invert (C.thenDo f g)) (toOriginal Z) =
      C.thenDo (C.thenDo (lifted present select toOriginal invert f) (lifted present select toOriginal invert g)) (toOriginal Z)
    exact (lifted_reads present select toOriginal invert (C.thenDo f g)).trans
      ((C.assoc _ _ _).symm.trans
        ((congrArg (fun map => C.thenDo map g) (lifted_reads present select toOriginal invert f).symm).trans
          ((C.assoc _ _ _).trans
            ((congrArg (C.thenDo (lifted present select toOriginal invert f)) (lifted_reads present select toOriginal invert g).symm).trans
              (C.assoc _ _ _).symm))))

/-- A selected set of models with marked comparison isomorphisms for
    every object is a presentation using all actual localized arrows. -/
def fullImageComparison : Data (fullImage present) C where
  forward := includeFullImage present
  backward := restore present select toOriginal invert
  unit := {
    component X := (invert (present X)).inv
    natural {X Y} f := by
      apply Inverse.cancel_right (invert (present Y))
      change C.thenDo (C.thenDo f (invert (present Y)).inv) (toOriginal (present Y)) =
        C.thenDo (C.thenDo (invert (present X)).inv (lifted present select toOriginal invert f)) (toOriginal (present Y))
      exact ((C.assoc _ _ _).trans ((congrArg (C.thenDo f) (invert (present Y)).inv_forward).trans (C.then_id f))).trans
        ((C.id_then f).symm.trans
          ((congrArg (fun map => C.thenDo map f) (invert (present X)).inv_forward.symm).trans
            ((C.assoc _ _ _).trans
              ((congrArg (C.thenDo (invert (present X)).inv) (lifted_reads present select toOriginal invert f).symm).trans
                (C.assoc _ _ _).symm)))) }
  counit := {
    component := toOriginal
    natural f := lifted_reads present select toOriginal invert f }
  unitInverse X := ⟨toOriginal (present X), (invert (present X)).inv_forward, (invert (present X)).forward_inv⟩
  counitInverse := invert

end
end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection.LocalizedEquivalence
