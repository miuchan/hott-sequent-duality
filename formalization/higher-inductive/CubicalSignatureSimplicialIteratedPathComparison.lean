import CubicalSignatureSimplicialFunctorialDerivedPullback
import CubicalSignatureSimplicialProductRealization
import CubicalSignatureSimplicialRealizedHomotopyInverse

namespace NatCubical.Glue.Sections.SignatureSimplicialIteratedPathComparison

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialMappingObject (product productMap)
open SignatureSimplicialProductRealization (pair diagonal productInverse)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialFunctorialDerivedPullback (Cospan Change resolved resolvedMap resolvedInverse)
open SignatureSimplicialKanHomotopyCategory (completeMap)
open SignatureSimplicialRealizedHomotopyInverse (HomotopyInverse ofRealized)

universe u
noncomputable section

abbrev Point (A : Simplicial.{u}) := Simplicial.Map Simplicial.Point A

private def endpointCospan {A : Simplicial.{u}} (left right : Point A) : Cospan :=
  ⟨A, product A A, Simplicial.Point, diagonal A, pair left right⟩

/-- The homotopy fibre of the diagonal at the specified pair of
    points, computed by the native functorial Kan pullback. -/
abbrev pathSpace {A : Simplicial.{u}} (left right : Point A) := resolved (endpointCospan left right)

private def endpointChange {A B : Simplicial.{u}} (f : Simplicial.Map A B) (left right : Point A) :
    Change (endpointCospan left right) (endpointCospan (left.thenMap f) (right.thenMap f)) :=
  ⟨f, productMap f f, Simplicial.Map.identity _, rfl, rfl⟩

/-- Change the path space by applying the original map to both
    named points. The parameter map is literally the identity. -/
def pathMap {A B : Simplicial.{u}} (f : Simplicial.Map A B) (left right : Point A) :
    Simplicial.Map (pathSpace left right) (pathSpace (left.thenMap f) (right.thenMap f)) :=
  resolvedMap (endpointChange f left right)

theorem pathMap_id {A : Simplicial.{u}} (left right : Point A) :
    pathMap (Simplicial.Map.identity A) left right = Simplicial.Map.identity (pathSpace left right) :=
  let same : endpointChange (Simplicial.Map.identity A) left right = Change.identity (endpointCospan left right) :=
    Change.ext rfl rfl rfl
  (congrArg resolvedMap same).trans (SignatureSimplicialFunctorialDerivedPullback.resolvedMap_id _)

theorem pathMap_comp {A B C : Simplicial.{u}} (f : Simplicial.Map A B) (g : Simplicial.Map B C) (left right : Point A) :
    pathMap (f.thenMap g) left right =
      (pathMap f left right).thenMap (pathMap g (left.thenMap f) (right.thenMap f)) :=
  let same : endpointChange (f.thenMap g) left right =
      (endpointChange f left right).thenDo (endpointChange g (left.thenMap f) (right.thenMap f)) :=
    Change.ext rfl rfl rfl
  (congrArg resolvedMap same).trans (SignatureSimplicialFunctorialDerivedPullback.resolvedMap_comp _ _)

def pathInverse {A B : Simplicial.{u}} (f : Simplicial.Map A B) (left right : Point A)
    (inverted : Inverse (nativeRealization.functor.map f)) :
    Inverse (nativeRealization.functor.map (pathMap f left right)) :=
  resolvedInverse (endpointChange f left right) inverted (productInverse nativeRealization f f inverted inverted)
    (nativeRealization.strictInverse (Simplicial.Map.identity Simplicial.Point)
      (Simplicial.Map.identity Simplicial.Point) rfl rfl)

/-- Each further pair is chosen in the actual path space computed
    by the previous pair. -/
inductive Endpoints : Simplicial.{u} → Nat → Type (u + 1)
  | base (A : Simplicial.{u}) : Endpoints A 0
  | step {A : Simplicial.{u}} {n : Nat} (left right : Point A)
      (rest : Endpoints (pathSpace left right) n) : Endpoints A (n + 1)

def Endpoints.space : {A : Simplicial.{u}} → {n : Nat} → Endpoints A n → Simplicial.{u}
  | A, _, .base _ => A
  | _, _, .step _ _ rest => rest.space

/-- All the transported endpoint pairs, with the exact resulting
    simplicial map on the last path space. -/
structure Comparison {A : Simplicial.{u}} {n : Nat} (names : Endpoints A n) (B : Simplicial.{u}) where
  target : Endpoints B n
  map : Simplicial.Map names.space target.space

def compare : {A B : Simplicial.{u}} → {n : Nat} → (names : Endpoints A n) →
    Simplicial.Map A B → Comparison names B
  | _, B, _, .base _, f => ⟨.base B, f⟩
  | _, _, _, .step left right rest, f =>
    let next := compare rest (pathMap f left right)
    ⟨.step (left.thenMap f) (right.thenMap f) next.target, next.map⟩

/-- Inversion iterates along any finite tower of actual named
    endpoint pairs. At each step use the derived pullback comparison
    at the exact images of the previous names. -/
def realizedInverse : {A B : Simplicial.{u}} → {n : Nat} → (names : Endpoints A n) →
    (f : Simplicial.Map A B) → Inverse (nativeRealization.functor.map f) →
    Inverse (nativeRealization.functor.map (compare names f).map)
  | _, _, _, .base _, _, inverted => inverted
  | _, _, _, .step left right rest, f, inverted =>
    realizedInverse rest (pathMap f left right) (pathInverse f left right inverted)

/-- The iterated comparison has an actual simplicial inverse up to
    two homotopies on the chosen Kan completions. -/
def homotopyInverse {A B : Simplicial.{u}} {n : Nat} (names : Endpoints A n)
    (f : Simplicial.Map A B) (inverted : Inverse (nativeRealization.functor.map f)) :
    HomotopyInverse (completeMap (compare names f).map) :=
  ofRealized _ (realizedInverse names f inverted)

end
end NatCubical.Glue.Sections.SignatureSimplicialIteratedPathComparison
