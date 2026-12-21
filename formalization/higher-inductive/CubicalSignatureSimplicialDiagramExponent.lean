import CubicalSignatureSimplicialDiagramMapping
import CubicalSignatureSimplicialHornExponent

namespace NatCubical.Glue.Sections.SignatureSimplicialDiagramExponent

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open RoofNerves.Nerve (OrdinalMap)
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram tensor reparametrize transformation_ext pre evaluate mapping)
open SignatureSimplicialMappingObject (productMap exponent precompose postcompose curry uncurry)
open SignatureSimplicialHornExponent (swap)

universe u

variable {C : SortCategory.{u,u}} {F G H : Diagram.{u,u} C} {K L : Simplicial.{u}}

/-- The strict pointwise simplicial power of a diagram. -/
def power (K : Simplicial.{u}) (H : Diagram.{u,u} C) : Diagram.{u,u} C where
  obj Y := exponent K (H.obj Y)
  map f := postcompose (H.map f)
  map_id Y := (congrArg postcompose (H.map_id Y)).trans rfl
  map_comp f g := (congrArg postcompose (H.map_comp f g)).trans rfl

def restrictPower (i : Simplicial.Map L K) (H : Diagram.{u,u} C) :
    Transformation (power K H) (power L H) :=
  ⟨fun _ => precompose i, fun _ => rfl⟩

def tensorMap (f : Transformation F G) (K : Simplicial.{u}) : Transformation (tensor F K) (tensor G K) :=
  ⟨fun Y => productMap (f.component Y) (Simplicial.Map.identity K),
    fun m => congrArg (fun g => productMap g (Simplicial.Map.identity K)) (f.natural m)⟩

theorem evaluate_pre (f : Transformation F G) (param : Simplicial.Map K (mapping G H)) :
    evaluate (param.thenMap (pre f)) = compose (tensorMap f K) (evaluate param) :=
  transformation_ext fun _ => rfl

/-- Curry the global parameter without changing strict target
    naturality. -/
def transpose (t : Transformation (tensor F K) H) : Transformation F (power K H) where
  component Y := curry ((swap K (F.obj Y)).thenMap (t.component Y))
  natural {Y Z} f := by
    apply Simplicial.Map.ext
    intro n x
    apply Simplicial.Map.ext
    intro m a
    have moves := congrArg (fun g => g.apply ((F.obj Y).restrict a.2.down x, a.1)) (t.natural f)
    exact (congrArg (fun y => (t.component Z).apply (y, a.1)) ((F.map f).natural a.2.down x).symm).trans moves

def untranspose (t : Transformation F (power K H)) : Transformation (tensor F K) H where
  component Y := (swap (F.obj Y) K).thenMap (uncurry (t.component Y))
  natural f := Simplicial.Map.ext fun {n} x =>
    congrArg (fun g => g.apply (x.2, ⟨OrdinalMap.identity n⟩))
      (congrArg (fun m => m.apply x.1) (t.natural f))

theorem untranspose_transpose (t : Transformation (tensor F K) H) : untranspose (transpose t) = t :=
  transformation_ext fun Y => Simplicial.Map.ext fun x =>
    congrArg (fun v => (t.component Y).apply (v, x.2)) ((F.obj Y).ident x.1)

theorem transpose_untranspose (t : Transformation F (power K H)) : transpose (untranspose t) = t :=
  transformation_ext fun Y => Simplicial.Map.ext fun x => Simplicial.Map.ext fun p =>
    congrArg (fun a => a.apply (p.1, ⟨OrdinalMap.identity _⟩)) ((t.component Y).natural p.2.down x)

theorem untranspose_pre (f : Transformation F G) (t : Transformation G (power K H)) :
    untranspose (compose f t) = compose (tensorMap f K) (untranspose t) :=
  transformation_ext fun _ => rfl

theorem untranspose_restrict (i : Simplicial.Map L K) (t : Transformation F (power K H)) :
    untranspose (compose t (restrictPower i H)) = compose (reparametrize F i) (untranspose t) :=
  transformation_ext fun _ => rfl

end NatCubical.Glue.Sections.SignatureSimplicialDiagramExponent
