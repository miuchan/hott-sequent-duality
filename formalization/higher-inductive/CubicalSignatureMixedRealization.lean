import CubicalSignatureSimplicialRealization
import CubicalSignatureBrownDenominatorComparison
import CubicalSignatureLocalizationTransformations

namespace NatCubical.Glue.Sections.SignatureMixedRealization

open BoundSides (CubeSub)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open BrownDenominators (ContractedFibres)
open RoofNerves
open Nerve (OrdinalMap constantTime)
open SignatureSimplicialRealization (Simplicial Realization)

universe u v w

def cubicalCategory : SortCategory.{u+1,u} where
  Obj := Presheaf.{u}
  Hom := NatCubical.Glue.Sections.Map
  id := NatCubical.Glue.Sections.Map.identityMap
  thenDo := NatCubical.Glue.Sections.Map.thenMap
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

/-- A simplicial object in cubical presheaves. -/
structure Mixed where
  grade : Nat → Presheaf.{u}
  restrict : ∀ {m n}, OrdinalMap m n → NatCubical.Glue.Sections.Map (grade n) (grade m)
  ident : ∀ n, restrict (OrdinalMap.identity n) = NatCubical.Glue.Sections.Map.identityMap (grade n)
  comp : ∀ {l m n} (a : OrdinalMap l m) (b : OrdinalMap m n),
    (restrict b).thenMap (restrict a) = restrict (a.comp b)

namespace Mixed

structure Map (X Y : Mixed.{u}) where
  grade : ∀ n, NatCubical.Glue.Sections.Map (X.grade n) (Y.grade n)
  natural : ∀ {m n} (a : OrdinalMap m n),
    (X.restrict a).thenMap (grade m) = (grade n).thenMap (Y.restrict a)

namespace Map

variable {X Y Z : Mixed.{u}}

def identity (X : Mixed.{u}) : Map X X := ⟨fun _ => NatCubical.Glue.Sections.Map.identityMap _, fun _ => rfl⟩

def thenMap (f : Map X Y) (g : Map Y Z) : Map X Z where
  grade n := (f.grade n).thenMap (g.grade n)
  natural {m n} a := (congrArg (fun h => h.thenMap (g.grade m)) (f.natural a)).trans
    (congrArg (f.grade n).thenMap (g.natural a))

theorem ext {f g : Map X Y} (same : ∀ n, f.grade n = g.grade n) : f = g := by
  cases f with
  | mk f _ =>
    cases g with
    | mk g _ =>
      have eq : f = g := funext same
      cases eq
      rfl

end Map

def category : SortCategory.{u+1,u} where
  Obj := Mixed
  Hom := Map
  id := Map.identity
  thenDo := Map.thenMap
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

def simplicial (X : Mixed.{u}) (rank : Nat) : Simplicial.{u} where
  grade n := (X.grade n).At rank
  restrict a := (X.restrict a).apply
  ident x := congrArg (fun f : NatCubical.Glue.Sections.Map _ _ => f.apply (d := rank) x) (X.ident _)
  comp a b x := congrArg (fun f : NatCubical.Glue.Sections.Map _ _ => f.apply (d := rank) x) (X.comp a b)

def Map.simplicial {X Y : Mixed.{u}} (f : Map X Y) (rank : Nat) :
    Simplicial.Map (X.simplicial rank) (Y.simplicial rank) where
  apply x := (f.grade _).apply x
  natural {m n} a x := congrArg
    (fun g : NatCubical.Glue.Sections.Map (X.grade n) (Y.grade m) => g.apply (d := rank) x) (f.natural a)

def constantCube (A : Type u) : Presheaf.{u} :=
  ⟨fun _ => A, fun x _ => x, fun _ => rfl, fun _ _ _ => rfl, by intros; rfl⟩

def constant (X : Simplicial.{u}) : Mixed.{u} where
  grade n := constantCube (X.grade n)
  restrict a := ⟨X.restrict a, fun _ _ => rfl⟩
  ident _ := NatCubical.Glue.Sections.Map.equal_of_apply_eq (fun {_} x => X.ident x)
  comp a b := NatCubical.Glue.Sections.Map.equal_of_apply_eq (fun {_} x => X.comp a b x)

def constantMap {X Y : Simplicial.{u}} (f : Simplicial.Map X Y) : Map (constant X) (constant Y) where
  grade _ := ⟨f.apply, fun _ _ => rfl⟩
  natural a := NatCubical.Glue.Sections.Map.equal_of_apply_eq (fun {_} x => f.natural a x)

def embed : Functor Simplicial.category.{u} category.{u} where
  obj := constant
  map := constantMap
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A homotopy in the simplicial direction that strictly respects all
    exterior cube substitutions, with the same simplicial time. -/
structure Homotopy {X Y : Mixed.{u}} (f g : Map X Y) where
  level : ∀ rank, Simplicial.Homotopy (f.simplicial rank) (g.simplicial rank)
  cubes : ∀ {n d e} (x : (X.grade n).At d) (time : OrdinalMap n 1) (sub : CubeSub d e),
    (Y.grade n).restrict ((level d).value x time) sub =
      (level e).value ((X.grade n).restrict x sub) time

end Mixed

/-- Realization rules for the two directions, with the canonical
    comparison on simplicial sets viewed as cubically constant. -/
structure MixedRealization {T : SortCategory.{v,w}} (simplicial : Realization.{u,v,w} T) where
  cubical : Functor cubicalCategory.{u} T
  both : Functor Mixed.category.{u} T
  constant : Transformation simplicial.functor (Mixed.embed.comp both)
  constantInverse : ∀ X, Inverse (constant.component X)
  contract : ∀ {A B : Presheaf.{u}} {f : NatCubical.Glue.Sections.Map A B},
    ContractedFibres f → Inverse (cubical.map f)
  rows : ∀ {X Y : Mixed.{u}} (f : Mixed.Map X Y),
    (∀ n, Inverse (cubical.map (f.grade n))) → Inverse (both.map f)
  columns : ∀ {X Y : Mixed.{u}} (f : Mixed.Map X Y),
    (∀ rank, Inverse (simplicial.functor.map (f.simplicial rank))) → Inverse (both.map f)
  homotopy : ∀ {X Y : Mixed.{u}} {f g : Mixed.Map X Y}, Mixed.Homotopy f g → both.map f = both.map g

namespace MixedRealization

variable {T : SortCategory.{v,w}} {eval : Realization.{u,v,w} T} (mixed : MixedRealization eval)

def constantMapInverse {X Y : Simplicial.{u}} (f : Simplicial.Map X Y)
    (bothInverse : Inverse (mixed.both.map (Mixed.constantMap f))) : Inverse (eval.functor.map f) :=
  GuardedCarrierReflection.InvertibleSquare.top (mixed.constant.natural f)
    (mixed.constantInverse X) (mixed.constantInverse Y) bothInverse

end MixedRealization

end NatCubical.Glue.Sections.SignatureMixedRealization
