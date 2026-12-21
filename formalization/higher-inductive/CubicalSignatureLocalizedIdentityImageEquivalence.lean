import CubicalSignatureLocalizedFullImage

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection.LocalizedEquivalence

open PrincipalMatching (SortCategory)
open RoofLocalization (Functor)

universe u v w x

noncomputable section

section ExactObjects

variable {C : SortCategory.{u,v}} {D : SortCategory.{w,x}} (present : C.Obj → D.Obj)
  (map : ∀ {X Y}, C.Hom X Y → D.Hom (present X) (present Y))
  (identities : ∀ X, map (C.id X) = D.id (present X))
  (composition : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.thenDo f g) = D.thenDo (map f) (map g))

private def fixedForward : Functor C (fullImage present) := ⟨id, map, identities, composition⟩

variable (full : ∀ {X Y}, Function.Surjective (@map X Y))
  (faithful : ∀ {X Y}, Function.Injective (@map X Y))

private def preimage {X Y} (f : D.Hom (present X) (present Y)) : C.Hom X Y := Classical.choose (full f)

private theorem preimage_reads {X Y} (f : D.Hom (present X) (present Y)) :
    map (preimage present (@map) (@full) f) = f := Classical.choose_spec (full f)

include faithful in
private theorem preimage_recovers {X Y} (f : C.Hom X Y) :
    preimage present (@map) (@full) (map f) = f := faithful (preimage_reads present (@map) (@full) (map f))

include identities composition faithful in
private def fixedBackward : Functor (fullImage present) C where
  obj := id
  map := preimage present (@map) (@full)
  map_id X := by
    apply faithful
    exact (preimage_reads present (@map) (@full) _).trans (identities X).symm
  map_comp f g := by
    apply faithful
    exact (preimage_reads present (@map) (@full) _).trans
      ((composition _ _).trans
        ((congrArg (fun first => D.thenDo first (map (preimage present (@map) (@full) g)))
          (preimage_reads present (@map) (@full) f)).trans
          (congrArg (D.thenDo f) (preimage_reads present (@map) (@full) g)))).symm

include identities composition faithful in
private def fixedEquivalence : Data C (fullImage present) where
  forward := fixedForward present (@map) identities (@composition)
  backward := fixedBackward present (@map) identities (@composition) (@full) (@faithful)
  unit := {
    component := C.id
    natural f := (C.then_id f).trans ((C.id_then _).trans (preimage_recovers present (@map) (@full) (@faithful) f)).symm }
  counit := {
    component X := D.id (present X)
    natural f := ((D.then_id _).trans (preimage_reads present (@map) (@full) f)).trans (D.id_then _).symm }
  unitInverse X := ⟨C.id X, C.id_then _, C.id_then _⟩
  counitInverse X := ⟨D.id (present X), D.id_then _, D.id_then _⟩

end ExactObjects

/-- A full and faithful functor into a full image indexed by its original objects
    has an inverse functor with invertible unit and counit. The given functor is
    the forward part of the equivalence. -/
def fullImageIdentityEquivalence {C : SortCategory.{u,v}} {D : SortCategory.{w,x}}
    (present : C.Obj → D.Obj) (forward : Functor C (fullImage present)) (objects : forward.obj = id)
    (full : ∀ {X Y}, Function.Surjective (@forward.map X Y))
    (faithful : ∀ {X Y}, Function.Injective (@forward.map X Y)) :
    {result : Data C (fullImage present) // result.forward = forward} := by
  rcases forward with ⟨forwardObjects, forwardMap, identities, composition⟩
  change forwardObjects = id at objects
  subst forwardObjects
  exact ⟨fixedEquivalence present (@forwardMap) identities (@composition) (@full) (@faithful), rfl⟩

end
end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection.LocalizedEquivalence
