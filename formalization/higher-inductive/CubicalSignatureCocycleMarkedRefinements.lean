import CubicalSignatureOperationalHypercovers

namespace NatCubical.Glue.Sections.SignatureCocycleMarkedRefinements

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle HypercoverSystem)
open RoofLocalization (Functor)

universe u v

noncomputable section

variable {C : SortCategory.{u,v}} (W : ∀ {X Y : C.Obj}, C.Hom X Y → Prop)
  (covers : HypercoverSystem (D := C) W) (source target : C.Obj)

/-- The original marked-refinement subcategory of the actual roof
    category, with both original endpoint triangles. -/
def category : SortCategory where
  Obj := Cocycle W source target
  Hom first next := {arrow : Cocycle.Refinement W first next // W arrow.value}
  id roof := ⟨Cocycle.Refinement.identity W roof, covers.identities roof.apex⟩
  thenDo first next := ⟨Cocycle.Refinement.compose W first.val next.val, covers.composition first.property next.property⟩
  id_then arrow := Subtype.ext ((Cocycle.category W source target).id_then arrow.val)
  then_id arrow := Subtype.ext ((Cocycle.category W source target).then_id arrow.val)
  assoc first next last := Subtype.ext ((Cocycle.category W source target).assoc first.val next.val last.val)

def include_ : Functor (category W covers source target) (Cocycle.category W source target) where
  obj := id
  map arrow := arrow.val
  map_id _ := rfl
  map_comp _ _ := rfl

end
end NatCubical.Glue.Sections.SignatureCocycleMarkedRefinements
