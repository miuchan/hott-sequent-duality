import SyntacticCwFHammockColumns

namespace SyntacticCwF.Hammock.ForwardArrays

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor Transformation)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

universe u
variable {C : SortCategory.{u,u}} {n : Nat}
local infixr:70 " ≫ " => C.thenDo

/-- The free finite forward string on its original adjacent arrows. -/
structure Array (C : SortCategory.{u,u}) (n : Nat) where
  vertex : Fin (n+1) → C.Obj
  edge (i : Fin n) : C.Hom (vertex i.castSucc) (vertex i.succ)

namespace Array

variable (d : Array C n)

private abbrev node (i : Nat) (bounded : i ≤ n) : C.Obj := d.vertex ⟨i, Nat.lt_succ_of_le bounded⟩

private abbrev adjacent (i : Nat) (bounded : i < n) :
    C.Hom (d.node i (Nat.le_of_lt bounded)) (d.node (i+1) bounded) :=
  d.edge ⟨i, bounded⟩

/-- Compose the actual adjacent arrows through precisely the
    original vertices from the first index to the last. -/
private def segment (i : Nat) : (j : Nat) → (order : i ≤ j) → (bounded : j ≤ n) →
    C.Hom (d.node i (Nat.le_trans order bounded)) (d.node j bounded)
  | 0, order, bounded => by
    have equal : i = 0 := Nat.eq_zero_of_le_zero order
    subst i
    exact C.id (d.node 0 bounded)
  | j+1, order, bounded =>
    if equal : i = j+1 then
      by subst i; exact C.id (d.node (j+1) bounded)
    else
      segment i j (by omega) (by omega) ≫ d.adjacent j bounded

private theorem segment_id (i : Nat) (bounded : i ≤ n) :
    d.segment i i (Nat.le_refl i) bounded = C.id (d.node i bounded) := by
  cases i with
  | zero => rfl
  | succ i => simp [segment]

private theorem segment_step {i j : Nat} (order : i ≤ j) (bounded : j+1 ≤ n) :
    d.segment i (j+1) (by omega) bounded = d.segment i j order (by omega) ≫ d.adjacent j bounded := by
  have different : i ≠ j+1 := by omega
  rw [segment, dite_eq_right different]

private theorem segment_comp {i j k : Nat} (a : i ≤ j) (b : j ≤ k) (bounded : k ≤ n) :
    d.segment i k (Nat.le_trans a b) bounded =
      d.segment i j a (Nat.le_trans b bounded) ≫ d.segment j k b bounded := by
  induction k generalizing i j with
  | zero =>
    have first : i = 0 := by omega
    have next : j = 0 := by omega
    subst i
    subst j
    exact (C.id_then _).symm
  | succ k ih =>
    by_cases equal : j = k+1
    · subst j
      exact ((congrArg (C.thenDo (d.segment i (k+1) a bounded)) (d.segment_id (k+1) bounded)).trans (C.then_id _)).symm
    · have jLe : j ≤ k := by omega
      have iLe : i ≤ k := Nat.le_trans a jLe
      have kLe : k ≤ n := by omega
      have first := d.segment_step iLe bounded
      have second := d.segment_step jLe bounded
      exact first.trans ((congrArg (fun f => f ≫ d.adjacent k bounded) (ih a jLe kLe)).trans
        ((C.assoc _ _ _).trans (congrArg (C.thenDo (d.segment i j a (Nat.le_trans jLe kLe))) second.symm)))

/-- Adjacent arrows determine the entire ordinal diagram. -/
def toNerve : Nerve.Simplex C n where
  obj := d.vertex
  map {i j} step := d.segment i.val j.val step.down (Nat.le_of_lt_succ j.isLt)
  map_id i := d.segment_id i.val (Nat.le_of_lt_succ i.isLt)
  map_comp {_ _ k} a b := d.segment_comp a.down b.down (Nat.le_of_lt_succ k.isLt)

theorem toNerve_edge (i : Fin n) :
    d.toNerve.map (a := i.castSucc) (b := i.succ) ⟨Nat.le_succ i.val⟩ = d.edge i := by
  have bounded : i.val + 1 ≤ n := i.isLt
  have reads := d.segment_step (Nat.le_refl i.val) bounded
  exact reads.trans ((congrArg (fun f => f ≫ d.adjacent i.val bounded) (d.segment_id i.val (Nat.le_of_lt bounded))).trans (C.id_then _))

end Array

/-- Recover the original numbered vertices and adjacent arrows of
    an existing ordinal diagram. -/
def ofNerve (s : Nerve.Simplex C n) : Array C n where
  vertex := s.obj
  edge i := s.map (a := i.castSucc) (b := i.succ) ⟨Nat.le_succ i.val⟩

theorem ofNerve_toNerve (d : Array C n) : ofNerve d.toNerve = d := by
  cases d with
  | mk vertices edges =>
    let d : Array C n := ⟨vertices, edges⟩
    have same : (fun i : Fin n => d.toNerve.map (a := i.castSucc) (b := i.succ) ⟨Nat.le_succ i.val⟩) = edges :=
      funext d.toNerve_edge
    exact congrArg (Array.mk vertices) same

private theorem read_segment (s : Nerve.Simplex C n) (i j : Nat)
    (order : i ≤ j) (bounded : j ≤ n) :
    (ofNerve s).segment i j order bounded =
      s.map (a := ⟨i, Nat.lt_succ_of_le (Nat.le_trans order bounded)⟩)
        (b := ⟨j, Nat.lt_succ_of_le bounded⟩) ⟨order⟩ := by
  induction j with
  | zero =>
    have equal : i = 0 := by omega
    subst i
    exact (s.map_id _).symm
  | succ j ih =>
    by_cases equal : i = j+1
    · subst i
      exact ((ofNerve s).segment_id (j+1) bounded).trans (s.map_id _).symm
    · have smaller : i ≤ j := by omega
      have bound : j ≤ n := by omega
      let old : (Nerve.ordinal n).Hom ⟨i, Nat.lt_succ_of_le (Nat.le_trans smaller bound)⟩ ⟨j, Nat.lt_succ_of_le bound⟩ := ⟨smaller⟩
      let last : (Nerve.ordinal n).Hom ⟨j, Nat.lt_succ_of_le bound⟩ ⟨j+1, Nat.lt_succ_of_le bounded⟩ := ⟨Nat.le_succ _⟩
      exact ((ofNerve s).segment_step smaller bounded).trans
        ((congrArg (fun leg => leg ≫ s.map last) (ih smaller bound)).trans (s.map_comp old last).symm)

theorem toNerve_ofNerve (s : Nerve.Simplex C n) : (ofNerve s).toNerve = s := by
  refine Functor.ext_pointwise (first := (ofNerve s).toNerve) (next := s) (fun _ => rfl) ?_
  intro i j step
  exact heq_of_eq (read_segment s i.val j.val step.down (Nat.le_of_lt_succ j.isLt))

/-- A component family natural on the original adjacent arrows. -/
structure AdjacentMap (first next : Array C n) where
  component (i : Fin (n+1)) : C.Hom (first.vertex i) (next.vertex i)
  square (i : Fin n) : first.edge i ≫ component i.succ = component i.castSucc ≫ next.edge i

private theorem segment_natural {first next : Array C n} (f : AdjacentMap first next) (i j : Nat)
    (order : i ≤ j) (bounded : j ≤ n) :
    first.segment i j order bounded ≫ f.component ⟨j, Nat.lt_succ_of_le bounded⟩ =
      f.component ⟨i, Nat.lt_succ_of_le (Nat.le_trans order bounded)⟩ ≫ next.segment i j order bounded := by
  induction j with
  | zero =>
    have equal : i = 0 := by omega
    subst i
    exact (C.id_then _).trans (C.then_id _).symm
  | succ j ih =>
    by_cases equal : i = j+1
    · subst i
      rw [first.segment_id, next.segment_id, C.id_then, C.then_id]
    · have smaller : i ≤ j := by omega
      have bound : j ≤ n := by omega
      let before := first.segment i j smaller bound
      let after := next.segment i j smaller bound
      let oldEdge := first.adjacent j bounded
      let nextEdge := next.adjacent j bounded
      let x := f.component (⟨i, Nat.lt_succ_of_le (Nat.le_trans smaller bound)⟩ : Fin (n+1))
      let y := f.component (⟨j, Nat.lt_succ_of_le bound⟩ : Fin (n+1))
      let z := f.component (⟨j+1, Nat.lt_succ_of_le bounded⟩ : Fin (n+1))
      have original : before ≫ y = x ≫ after := ih smaller bound
      have step : oldEdge ≫ z = y ≫ nextEdge := f.square ⟨j, bounded⟩
      calc
        _ = (before ≫ oldEdge) ≫ z :=
          congrArg (fun h => h ≫ z) (first.segment_step smaller bounded)
        _ = before ≫ oldEdge ≫ z := C.assoc _ _ _
        _ = before ≫ y ≫ nextEdge := congrArg (C.thenDo before) step
        _ = (before ≫ y) ≫ nextEdge := (C.assoc _ _ _).symm
        _ = (x ≫ after) ≫ nextEdge := congrArg (fun h => h ≫ nextEdge) original
        _ = x ≫ after ≫ nextEdge := C.assoc _ _ _
        _ = _ := congrArg (C.thenDo x) (next.segment_step smaller bounded).symm

/-- The original adjacent squares determine a full natural
    transformation on the generated finite forward strings. -/
def AdjacentMap.toTransformation {first next : Array C n} (f : AdjacentMap first next) :
    Transformation first.toNerve next.toNerve where
  component := f.component
  natural {i j} step := segment_natural f i.val j.val step.down (Nat.le_of_lt_succ j.isLt)

end SyntacticCwF.Hammock.ForwardArrays
