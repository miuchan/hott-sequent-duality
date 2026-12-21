import CubicalSignatureSimplicialMappingObject
import CubicalSignatureSimplicialFibrantReduction

namespace NatCubical.Glue.Sections.SignatureSimplicialProductRealization

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open SignatureSimplicialRealization (Simplicial Realization)
open SignatureBisimplicialSkeletalAttachment (external externalMap)
open SignatureSimplicialMappingObject (product productMap)
open SignatureSimplicialFibrantReduction (nativeRealization)

universe u v w

variable {A B C D : Simplicial.{u}} {K : SortCategory.{v,w}} (eval : Realization.{u,v,w} K)

def fst (A C : Simplicial.{u}) : Simplicial.Map (product A C) A := ⟨Prod.fst, fun _ _ => rfl⟩
def snd (A C : Simplicial.{u}) : Simplicial.Map (product A C) C := ⟨Prod.snd, fun _ _ => rfl⟩

def pair (first : Simplicial.Map A B) (second : Simplicial.Map A C) : Simplicial.Map A (product B C) where
  apply point := (first.apply point, second.apply point)
  natural a x := Prod.ext (first.natural a x) (second.natural a x)

def diagonal (A : Simplicial.{u}) : Simplicial.Map A (product A A) :=
  pair (Simplicial.Map.identity A) (Simplicial.Map.identity A)

private def rowChart (A C : Simplicial.{u}) (n : Nat) :
    Simplicial.Map ((external A C).row n) (Simplicial.sum (fun _ : A.grade n => C)) :=
  ⟨fun x => ⟨x.1, x.2⟩, fun _ _ => rfl⟩

private def rowChartBack (A C : Simplicial.{u}) (n : Nat) :
    Simplicial.Map (Simplicial.sum (fun _ : A.grade n => C)) ((external A C).row n) :=
  ⟨fun x => (x.1, x.2), fun _ _ => rfl⟩

private def colChart (A C : Simplicial.{u}) (n : Nat) :
    Simplicial.Map ((external A C).col n) (Simplicial.sum (fun _ : C.grade n => A)) :=
  ⟨fun x => ⟨x.2, x.1⟩, fun _ _ => rfl⟩

private def colChartBack (A C : Simplicial.{u}) (n : Nat) :
    Simplicial.Map (Simplicial.sum (fun _ : C.grade n => A)) ((external A C).col n) :=
  ⟨fun x => (x.2, x.1), fun _ _ => rfl⟩

/-- Change the second coordinate of an actual simplicial product by
    an inverted map, using the full coproduct chart of every row. -/
def secondInverse (A : Simplicial.{u}) (f : Simplicial.Map C D)
    (inverted : Inverse (eval.functor.map f)) :
    Inverse (eval.functor.map (productMap (Simplicial.Map.identity A) f)) :=
  eval.rows (externalMap (Simplicial.Map.identity A) f) fun n => by
    let split := rowChart A C n
    let pack := rowChartBack A D n
    let copies := Simplicial.sumMap (fun _ : A.grade n => f)
    have reads : (split.thenMap copies).thenMap pack = (externalMap (Simplicial.Map.identity A) f).row n := rfl
    exact reads ▸ eval.composed (eval.composed
      (eval.strictInverse split (rowChartBack A C n) rfl rfl)
      (eval.sums (fun _ : A.grade n => f) (fun _ => inverted)))
      (eval.strictInverse pack (rowChart A D n) rfl rfl)

/-- Change the first coordinate using the full coproduct chart of
    every column. -/
def firstInverse (f : Simplicial.Map A B) (C : Simplicial.{u})
    (inverted : Inverse (eval.functor.map f)) :
    Inverse (eval.functor.map (productMap f (Simplicial.Map.identity C))) :=
  eval.columns (externalMap f (Simplicial.Map.identity C)) fun n => by
    let split := colChart A C n
    let pack := colChartBack B C n
    let copies := Simplicial.sumMap (fun _ : C.grade n => f)
    have reads : (split.thenMap copies).thenMap pack = (externalMap f (Simplicial.Map.identity C)).col n := rfl
    exact reads ▸ eval.composed (eval.composed
      (eval.strictInverse split (colChartBack A C n) rfl rfl)
      (eval.sums (fun _ : C.grade n => f) (fun _ => inverted)))
      (eval.strictInverse pack (colChart B C n) rfl rfl)

/-- Products preserve the realized equivalences on the literal
    simplicial product, before any change to a fibrant representative. -/
def productInverse (f : Simplicial.Map A B) (g : Simplicial.Map C D)
    (first : Inverse (eval.functor.map f)) (second : Inverse (eval.functor.map g)) :
    Inverse (eval.functor.map (productMap f g)) :=
  eval.composed (firstInverse eval f C first) (secondInverse eval B g second)

end NatCubical.Glue.Sections.SignatureSimplicialProductRealization
