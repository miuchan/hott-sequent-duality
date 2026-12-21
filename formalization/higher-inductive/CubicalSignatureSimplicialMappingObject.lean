import CubicalSignatureBisimplicialSkeletalAttachment

namespace NatCubical.Glue.Sections.SignatureSimplicialMappingObject

open SignatureSimplicialRealization (Simplicial)
open SignatureBisimplicialSkeletalAttachment (external externalMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve (OrdinalMap)

universe u

abbrev product (X Y : Simplicial.{u}) := (external X Y).diagonal

abbrev productMap {X Y A B : Simplicial.{u}} (first : Simplicial.Map X Y) (next : Simplicial.Map A B) :=
  (externalMap first next).diagonal

local notation "Δ" => SignatureBisimplicialSkeletalAttachment.representable

def simplexMap {m n : Nat} (shape : OrdinalMap m n) :
    Simplicial.Map (SignatureBisimplicialSkeletalAttachment.representable.{u} m) (Δ n) :=
  ⟨fun name => ⟨name.down.comp shape⟩, fun _ _ => rfl⟩

def sample {X : Simplicial.{u}} {n : Nat} (x : X.grade n) : Simplicial.Map (Δ n) X :=
  ⟨fun name => X.restrict name.down x, fun move name => (X.comp move name.down x).symm⟩

theorem sample_restrict {X : Simplicial.{u}} {m n : Nat} (shape : OrdinalMap m n) (x : X.grade n) :
    sample (X.restrict shape x) = (simplexMap shape).thenMap (sample x) :=
  Simplicial.Map.ext fun name => X.comp name.down shape x

/-- The actual simplicial mapping object has maps out of the product
    of the fixed input and a varying representable simplex as its cells. -/
def exponent (K Y : Simplicial.{u}) : Simplicial.{u} where
  grade n := Simplicial.Map (product K (Δ n)) Y
  restrict shape f := (productMap (Simplicial.Map.identity K) (simplexMap shape)).thenMap f
  ident _ := Simplicial.Map.ext fun _ => rfl
  comp _ _ _ := Simplicial.Map.ext fun _ => rfl

section Maps

variable {J K X Y Z : Simplicial.{u}}

def precompose (move : Simplicial.Map J K) : Simplicial.Map (exponent K Y) (exponent J Y) where
  apply f := (productMap move (Simplicial.Map.identity _)).thenMap f
  natural _ _ := Simplicial.Map.ext fun _ => rfl

def postcompose (move : Simplicial.Map Y Z) : Simplicial.Map (exponent K Y) (exponent K Z) where
  apply f := f.thenMap move
  natural _ _ := Simplicial.Map.ext fun _ => rfl

theorem pre_post (first : Simplicial.Map J K) (next : Simplicial.Map Y Z) :
    (precompose (Y := Y) first).thenMap (postcompose (K := J) next) =
      (postcompose (K := K) next).thenMap (precompose (Y := Z) first) := rfl

def curry (f : Simplicial.Map (product K X) Y) : Simplicial.Map X (exponent K Y) where
  apply x := (productMap (Simplicial.Map.identity K) (sample x)).thenMap f
  natural shape x := by
    apply Simplicial.Map.ext
    intro rank point
    exact congrArg (fun map : Simplicial.Map _ X => f.apply (point.1, map.apply point.2)) (sample_restrict shape x)

private abbrev generic (n : Nat) : (SignatureBisimplicialSkeletalAttachment.representable.{u} n).grade n := ⟨OrdinalMap.identity n⟩

def uncurry (f : Simplicial.Map X (exponent K Y)) : Simplicial.Map (product K X) Y where
  apply {n} point := (f.apply point.2).apply (point.1, generic n)
  natural {m n} shape point := by
    have same := congrArg (fun map : Simplicial.Map (product K (Δ m)) Y => map.apply (K.restrict shape point.1, generic m))
      (f.natural shape point.2)
    exact same.trans ((f.apply point.2).natural shape (point.1, generic n))

theorem uncurry_curry (f : Simplicial.Map (product K X) Y) : uncurry (curry f) = f :=
  Simplicial.Map.ext fun point => congrArg (fun x => f.apply (point.1, x)) (X.ident point.2)

theorem curry_uncurry (f : Simplicial.Map X (exponent K Y)) : curry (uncurry f) = f := by
  apply Simplicial.Map.ext
  intro n x
  apply Simplicial.Map.ext
  intro m point
  exact congrArg (fun map : Simplicial.Map (product K (Δ m)) Y => map.apply (point.1, generic m)) (f.natural point.2.down x)

theorem curry_source (move : Simplicial.Map X J) (f : Simplicial.Map (product K J) Y) :
    curry ((productMap (Simplicial.Map.identity K) move).thenMap f) = move.thenMap (curry f) := by
  apply Simplicial.Map.ext
  intro n x
  apply Simplicial.Map.ext
  intro m point
  exact congrArg (fun value => f.apply (point.1, value)) (move.natural point.2.down x)

theorem curry_domain (move : Simplicial.Map J K) (f : Simplicial.Map (product K X) Y) :
    curry ((productMap move (Simplicial.Map.identity X)).thenMap f) = (curry f).thenMap (precompose move) := rfl

theorem curry_target (f : Simplicial.Map (product K X) Y) (move : Simplicial.Map Y Z) :
    curry (f.thenMap move) = (curry f).thenMap (postcompose move) := rfl

theorem uncurry_source (move : Simplicial.Map X J) (f : Simplicial.Map J (exponent K Y)) :
    uncurry (move.thenMap f) = (productMap (Simplicial.Map.identity K) move).thenMap (uncurry f) := rfl

theorem uncurry_domain (move : Simplicial.Map J K) (f : Simplicial.Map X (exponent K Y)) :
    uncurry (f.thenMap (precompose move)) = (productMap move (Simplicial.Map.identity X)).thenMap (uncurry f) := rfl

theorem uncurry_target (f : Simplicial.Map X (exponent K Y)) (move : Simplicial.Map Y Z) :
    uncurry (f.thenMap (postcompose move)) = (uncurry f).thenMap move := rfl

end Maps

end NatCubical.Glue.Sections.SignatureSimplicialMappingObject
