import SyntacticCwFHammockForwardArrays

namespace NatCubical.Glue.Sections.SignatureOrdinalDiagramFirstEdge

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open RoofNerves
open SyntacticCwF.Hammock.ForwardArrays (Array ofNerve toNerve_ofNerve)

universe u

variable {C : SortCategory.{u,u}} {n : Nat}

def suffixShape (n : Nat) : Nerve.OrdinalMap n (n+1) :=
  ⟨Fin.succ, fun h => Nat.succ_le_succ h⟩

abbrev suffix (d : Nerve.Simplex C (n+1)) : Nerve.Simplex C n :=
  Nerve.restrict d (suffixShape n)

def firstStep (n : Nat) : (Nerve.ordinal (n+1)).Hom 0 ((0 : Fin (n+1)).succ) :=
  ⟨Nat.zero_le _⟩

def firstEdge (d : Nerve.Simplex C (n+1)) : C.Hom (d.obj 0) ((suffix d).obj 0) :=
  d.map (firstStep n)

private def prependArray (X : C.Obj) (tail : Nerve.Simplex C n) (edge : C.Hom X (tail.obj 0)) :
    Array C (n+1) where
  vertex := Fin.cases (motive := fun _ => C.Obj) X tail.obj
  edge i := Fin.cases
    (motive := fun j => C.Hom (Fin.cases (motive := fun _ => C.Obj) X tail.obj j.castSucc)
      (Fin.cases (motive := fun _ => C.Obj) X tail.obj j.succ))
    edge (ofNerve tail).edge i

def prepend (X : C.Obj) (tail : Nerve.Simplex C n) (edge : C.Hom X (tail.obj 0)) :
    Nerve.Simplex C (n+1) :=
  (prependArray X tail edge).toNerve

theorem diagrams_ext {first next : Nerve.Simplex C n}
    (vertex : ∀ i, first.obj i = next.obj i)
    (adjacent : ∀ i : Fin n, HEq ((ofNerve first).edge i) ((ofNerve next).edge i)) :
    first = next := by
  have array_ext {a b : Array C n} (vEq : a.vertex = b.vertex)
      (eEq : ∀ i, HEq (a.edge i) (b.edge i)) : a = b := by
    cases a
    cases b
    cases vEq
    exact congrArg (SyntacticCwF.Hammock.ForwardArrays.Array.mk _) (funext fun i => eq_of_heq (eEq i))
  exact (toNerve_ofNerve first).symm.trans
    ((congrArg Array.toNerve (array_ext (funext vertex) adjacent)).trans (toNerve_ofNerve next))

theorem prepend_first (X : C.Obj) (tail : Nerve.Simplex C n) (edge : C.Hom X (tail.obj 0)) :
    firstEdge (prepend X tail edge) = edge :=
  (prependArray X tail edge).toNerve_edge 0

theorem prepend_suffix (X : C.Obj) (tail : Nerve.Simplex C n) (edge : C.Hom X (tail.obj 0)) :
    suffix (prepend X tail edge) = tail :=
  diagrams_ext (fun _ => rfl) fun i =>
    heq_of_eq ((prependArray X tail edge).toNerve_edge i.succ)

theorem prepend_later (X : C.Obj) (tail : Nerve.Simplex C n) (edge : C.Hom X (tail.obj 0))
    (i : Fin n) : (ofNerve (prepend X tail edge)).edge i.succ = (ofNerve tail).edge i :=
  (prependArray X tail edge).toNerve_edge i.succ

theorem prepend_restore (d : Nerve.Simplex C (n+1)) : prepend (d.obj 0) (suffix d) (firstEdge d) = d := by
  apply diagrams_ext
  · intro i
    exact Fin.cases rfl (fun _ => rfl) i
  · intro i
    refine Fin.cases (motive := fun j =>
      HEq ((ofNerve (prepend (d.obj 0) (suffix d) (firstEdge d))).edge j) ((ofNerve d).edge j))
      (heq_of_eq (prepend_first _ _ _)) ?_ i
    intro j
    exact heq_of_eq ((prependArray (d.obj 0) (suffix d) (firstEdge d)).toNerve_edge j.succ)

theorem diagrams_eq_zero (first next : Nerve.Simplex C 0) (head : first.obj 0 = next.obj 0) :
    first = next :=
  diagrams_ext (fun i => (Fin.fin_one_eq_zero i).symm ▸ head) (fun i => i.elim0)

private theorem maps_heq {first next : Nerve.Simplex C n} (same : first = next) {i j}
    (f : (Nerve.ordinal n).Hom i j) : HEq (first.map f) (next.map f) := by
  cases same
  rfl

/-- A family of squares on the actual adjacent arrows determines
the full natural transformation between the original diagrams. -/
def transformation {first next : Nerve.Simplex C n}
    (component : ∀ i, C.Hom (first.obj i) (next.obj i))
    (square : ∀ i : Fin n, C.thenDo ((ofNerve first).edge i) (component i.succ) =
      C.thenDo (component i.castSucc) ((ofNerve next).edge i)) :
    Transformation first next where
  component := component
  natural f := by
    let lifted : SyntacticCwF.Hammock.ForwardArrays.AdjacentMap (ofNerve first) (ofNerve next) := ⟨component, square⟩
    have left := eq_of_heq (maps_heq (toNerve_ofNerve first) f)
    have right := eq_of_heq (maps_heq (toNerve_ofNerve next) f)
    exact (congrArg (fun h => C.thenDo h _) left.symm).trans
      ((lifted.toTransformation.natural f).trans (congrArg (C.thenDo _) right))

theorem transformation_reads {first next : Nerve.Simplex C n}
    (component : ∀ i, C.Hom (first.obj i) (next.obj i)) (square) :
    (transformation component square).component = component := rfl

end NatCubical.Glue.Sections.SignatureOrdinalDiagramFirstEdge
