import CubicalSignatureRankedArrowCalculus

namespace NatCubical.Glue.Sections.SignatureRankedArrowCalculus

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u v

/-- Reparameterizing a whole cube preserves its constant and diagonal
    evaluations, over every ordinary arrow of the model category. -/
structure Restriction {C : SortCategory.{u,v}} (T U : Cotensor C) where
  component : ∀ X, C.Hom (T.power.obj X) (U.power.obj X)
  natural : ∀ {X Y} (f : C.Hom X Y),
    C.thenDo (T.power.map f) (component Y) = C.thenDo (component X) (U.power.map f)
  constant : ∀ X, C.thenDo (T.constant X) (component X) = U.constant X
  diagonal : ∀ X, C.thenDo (T.diagonal X) (component X) =
    C.thenDo (component (T.power.obj X)) (C.thenDo (U.power.map (component X)) (U.diagonal X))

namespace Restriction

variable {C : SortCategory.{u,v}} {T U : Cotensor C} (σ : Restriction T U) {X Y Z : C.Obj}

def cube (arrow : T.Cube X Y) : U.Cube X Y := C.thenDo arrow (σ.component Y)

theorem cube_constant (arrow : C.Hom X Y) : cube σ (T.constantCube arrow) = U.constantCube arrow :=
  (C.assoc _ _ _).trans (congrArg (C.thenDo arrow) (σ.constant Y))

theorem cube_post (arrow : T.Cube X Y) (after : C.Hom Y Z) :
    cube σ (C.thenDo arrow (T.power.map after)) = C.thenDo (cube σ arrow) (U.power.map after) :=
  (C.assoc _ _ _).trans ((congrArg (C.thenDo arrow) (σ.natural after)).trans (C.assoc _ _ _).symm)

theorem cube_then (first : T.Cube X Y) (next : T.Cube Y Z) :
    cube σ (T.thenCube first next) = U.thenCube (cube σ first) (cube σ next) := by
  unfold cube Cotensor.thenCube Cotensor.extend
  rw [U.power.map_comp]
  simp only [C.assoc]
  rw [σ.diagonal, ← C.assoc (T.power.map next), σ.natural]
  simp only [C.assoc]

/-- Substitute the parameters of every whole cube, preserving its strict
    identity and composition. -/
def functor : Functor T.category U.category where
  obj := id
  map := cube σ
  map_id X := σ.constant X
  map_comp f g := cube_then σ f g

end Restriction
end NatCubical.Glue.Sections.SignatureRankedArrowCalculus
