import CubicalSignatureSimplicialDiagramMapping

namespace NatCubical.Glue.Sections.SignatureSimplicialDiagramMapping

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation)
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open RoofNerves
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialMappingObject (product)

universe u

variable {C : SortCategory.{u,u}} {F G H L : Diagram.{u,u} C}

private def forgetPoint (F : Diagram.{u,u} C) : Transformation (tensor F Simplicial.Point) F :=
  ⟨fun _ => ⟨Prod.fst, fun _ _ => rfl⟩, fun _ => rfl⟩

/-- Name a strict natural map as a point of its full simplicial
    mapping object. -/
def namePoint (t : Transformation F G) : Simplicial.Map Simplicial.Point (mapping F G) :=
  parametrize (compose (forgetPoint F) t)

theorem namePoint_pre (left : Transformation L F) (right : Transformation F G) :
    (namePoint right).thenMap (pre left) = namePoint (compose left right) :=
  Simplicial.Map.ext fun _ => transformation_ext fun _ => Simplicial.Map.ext fun _ => rfl

theorem namePoint_post (left : Transformation F G) (right : Transformation G H) :
    (namePoint left).thenMap (post right) = namePoint (compose left right) :=
  Simplicial.Map.ext fun _ => transformation_ext fun _ => Simplicial.Map.ext fun _ => rfl

theorem atPoint_namePoint (t : Transformation F G) : atPoint (namePoint t) = t :=
  transformation_ext fun _ => Simplicial.Map.ext fun _ => rfl

theorem namePoint_atPoint (p : Simplicial.Map Simplicial.Point (mapping F G)) :
    namePoint (atPoint p) = p := by
  apply Simplicial.Map.ext
  intro n k
  cases k
  apply transformation_ext
  intro Y
  apply Simplicial.Map.ext
  intro m x
  exact congrArg (fun t => (t.component Y).apply (x.1, ULift.up (Nerve.OrdinalMap.identity m)))
    (p.natural x.2.down PUnit.unit)

end NatCubical.Glue.Sections.SignatureSimplicialDiagramMapping
