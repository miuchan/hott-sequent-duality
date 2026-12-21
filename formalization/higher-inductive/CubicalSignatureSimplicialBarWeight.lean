import CubicalSignatureSimplicialRepresentableBar
import CubicalSignatureSimplicialRepresentableWeight
import CubicalSignatureSimplicialOrdinalFactorization

namespace NatCubical.Glue.Sections.SignatureSimplicialBarWeight

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection (mapInverse)
open RoofNerves
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialLastVertex (category shape shape_reads)
open SignatureSimplicialRepresentableBar (toLast diagram)
open SignatureSimplicialRepresentableWeight (Weight)

universe u

variable (D : SortCategory.{u,u})

private abbrev N := Simplicial.nerve D
private abbrev Index := (category (N D)).Obj
private abbrev last (x : Index D) := x.value.obj (Fin.last x.rank)

private def castFrom {m : Nat} {x y : Nerve.Simplex D m} (same : x = y) {A : D.Obj}
    (f : D.Hom (x.obj (Fin.last m)) A) : D.Hom (y.obj (Fin.last m)) A := same ▸ f

private def lastMap {x y : Index D} (f : (category (N D)).Hom x y) : D.Hom (last D x) (last D y) :=
  castFrom D (shape_reads (N D) f) (y.value.map (toLast (shape (N D) f)))

private theorem lastMap_comp {x y z : Index D} (f : (category (N D)).Hom x y) (g : (category (N D)).Hom y z) :
    lastMap D ((category (N D)).thenDo f g) = D.thenDo (lastMap D f) (lastMap D g) := by
  obtain ⟨l, x⟩ := x
  obtain ⟨m, y⟩ := y
  obtain ⟨n, z⟩ := z
  obtain ⟨⟨a, fs⟩⟩ := f
  obtain ⟨⟨b, gs⟩⟩ := g
  change Nerve.OrdinalMap l m at a
  change Nerve.OrdinalMap m n at b
  change Nerve.restrict y a = x at fs
  change Nerve.restrict z b = y at gs
  subst x y
  change z.map (toLast (a.comp b)) = D.thenDo (z.map (b.functor.map (toLast a))) (z.map (toLast b))
  exact (congrArg z.map (Subsingleton.elim _ _)).trans (z.map_comp _ _)

/-- Read the last object of the actual indexing simplex and its final
    arrow under an ordinal operator. -/
def lastFunctor : Functor (category (N D)) D where
  obj := last D
  map := lastMap D
  map_id x := by
    have tail : toLast (Nerve.OrdinalMap.identity x.rank) = (Nerve.ordinal x.rank).id _ := Subsingleton.elim _ _
    change x.value.map (toLast (Nerve.OrdinalMap.identity x.rank)) = _
    exact (congrArg x.value.map tail).trans (x.value.map_id _)
  map_comp := lastMap_comp D

private theorem lastOfOnto {m n : Nat} (a : Nerve.OrdinalMap m n) (onto : Function.Surjective a.value) :
    a.value (Fin.last m) = Fin.last n := by
  obtain ⟨j, eq⟩ := onto (Fin.last n)
  exact Fin.le_antisymm (Fin.le_last _) (eq ▸ a.mono (Fin.le_last j))

private def ordinalInverse {n : Nat} {i j : Fin (n+1)} (same : i = j) (f : (Nerve.ordinal n).Hom i j) :
    Inverse (E := Nerve.ordinal n) f := by
  cases same
  exact ⟨(Nerve.ordinal n).id i, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

private def lastInverse {a b : Index D} (f : (category (N D)).Hom a b)
    (onto : Function.Surjective (shape (N D) f).value) : Inverse ((lastFunctor D).map f) := by
  let m := shape (N D) f
  have chosen := mapInverse b.value (ordinalInverse (lastOfOnto m onto) (toLast m))
  have castInverse {k : Nat} {x y : Nerve.Simplex D k} (same : x = y) {A : D.Obj}
      {arrow : D.Hom (x.obj (Fin.last k)) A} (inv : Inverse arrow) : Inverse (castFrom D same arrow) := by cases same; exact inv
  exact castInverse (shape_reads (N D) f) chosen

variable {D} {C : SortCategory.{u,u}} (P : Functor D C)

/-- The represented bar is a simplicial weight, with repeated rows
    inducing actual invertible changes of represented domain. -/
def weight : Weight C where
  shapes := N D
  sources := (lastFunctor D).comp P
  degeneracy f onto := mapInverse P (lastInverse D f onto)

/-- This is the original bar as a strict diagram. -/
theorem diagram_reads : SignatureSimplicialRepresentableWeight.diagram (weight P) = diagram P := rfl

end NatCubical.Glue.Sections.SignatureSimplicialBarWeight
