import CubicalSignatureSimplicialRealization
import CubicalSignatureLocalizationTransformations

namespace NatCubical.Glue.Sections.SignatureSimplicialRealization

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open RoofNerves
open Nerve (OrdinalMap)
open GuardedCarrierReflection (mapInverse)

universe u v w

namespace Bisimplicial

/-- Interchange the two ordinal directions using the actual columns.
    Their other restrictions are supplied by the original row maps. -/
def transpose (X : Bisimplicial.{u}) : Bisimplicial.{u} where
  row := X.col
  restrict a := ⟨fun {rank} x => (X.row rank).restrict a x,
    fun b x => ((X.restrict b).natural a x).symm⟩
  ident _ := Simplicial.Map.ext fun {rank} x => (X.row rank).ident x
  comp a b := Simplicial.Map.ext fun {rank} x => (X.row rank).comp a b x

def Map.transpose {X Y : Bisimplicial.{u}} (f : Map X Y) : Map X.transpose Y.transpose where
  row := f.col
  natural a := Simplicial.Map.ext fun {rank} x => (f.row rank).natural a x

/-- Transposition changes the order of restriction along the diagonal.
    The actual simplices remain the same in every degree. -/
def diagonalTranspose (X : Bisimplicial.{u}) : Simplicial.Map X.diagonal X.transpose.diagonal :=
  ⟨id, fun a x => ((X.restrict a).natural a x).symm⟩

def diagonalUntranspose (X : Bisimplicial.{u}) : Simplicial.Map X.transpose.diagonal X.diagonal :=
  ⟨id, fun a x => (X.restrict a).natural a x⟩

def diagonalTransposeInverse (X : Bisimplicial.{u}) : Inverse (E := Simplicial.category) (diagonalTranspose X) :=
  ⟨diagonalUntranspose X, Simplicial.Map.ext fun _ => rfl, Simplicial.Map.ext fun _ => rfl⟩

theorem diagonalTranspose_natural {X Y : Bisimplicial.{u}} (f : Map X Y) :
    f.diagonal.thenMap (diagonalTranspose Y) = (diagonalTranspose X).thenMap f.transpose.diagonal :=
  Simplicial.Map.ext fun _ => rfl

end Bisimplicial

namespace Realization

open Bisimplicial (diagonalTranspose diagonalTransposeInverse diagonalTranspose_natural)

variable {T : SortCategory.{v,w}} (F : Functor Simplicial.category.{u} T)
  (homotopy : ∀ {X Y : Simplicial.{u}} {f g : Simplicial.Map X Y},
    Simplicial.Homotopy f g → F.map f = F.map g)
  (rows : ∀ {X Y : Bisimplicial.{u}} (f : Bisimplicial.Map X Y),
    (∀ n, Inverse (F.map (f.row n))) → Inverse (F.map f.diagonal))
  (sums : ∀ {I : Type u} {X Y : I → Simplicial.{u}} (f : ∀ i, Simplicial.Map (X i) (Y i)),
    (∀ i, Inverse (F.map (f i))) → Inverse (F.map (Simplicial.sumMap f)))

/-- The row comparison also gives column comparison by the strict
    natural diagonal isomorphism of the transposition. -/
def ofRows : Realization.{u,v,w} T where
  functor := F
  homotopy := homotopy
  rows := rows
  columns {X Y} f each :=
    let square : T.thenDo (F.map f.diagonal) (F.map (diagonalTranspose Y)) =
        T.thenDo (F.map (diagonalTranspose X)) (F.map f.transpose.diagonal) :=
      (F.map_comp _ _).symm.trans ((congrArg F.map (diagonalTranspose_natural f)).trans (F.map_comp _ _))
    GuardedCarrierReflection.InvertibleSquare.top square (mapInverse F (diagonalTransposeInverse X))
      (mapInverse F (diagonalTransposeInverse Y)) (rows f.transpose each)
  sums := sums

end Realization
end NatCubical.Glue.Sections.SignatureSimplicialRealization
