import SyntacticCwFHoTTJudgmentalLocalization

namespace SyntacticCwF.HoTTComprehension.Judgmental.ClassificationDiagram

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor Inverse)

private theorem arrow_eq {n : Nat} {a b : Fin n} (first next : PLift (a ≤ b)) : first = next := by
  cases first
  cases next
  rfl

/-- A finite ordinal as a thin category. Objects of `[n]` run from zero to n. -/
abbrev ordinal (n : Nat) : SortCategory where
  Obj := Fin (n+1)
  Hom i j := PLift (i ≤ j)
  id i := ⟨Fin.le_refl i⟩
  thenDo first next := ⟨Fin.le_trans first.down next.down⟩
  id_then _ := arrow_eq _ _
  then_id _ := arrow_eq _ _
  assoc _ _ _ := arrow_eq _ _

/-- The double ordinals used to index strings of commuting marked arrows. -/
abbrev grid (m n : Nat) : SortCategory where
  Obj := (ordinal m).Obj × (ordinal n).Obj
  Hom first next := (ordinal m).Hom first.1 next.1 × (ordinal n).Hom first.2 next.2
  id pair := ⟨(ordinal m).id pair.1, (ordinal n).id pair.2⟩
  thenDo first next := ⟨(ordinal m).thenDo first.1 next.1, (ordinal n).thenDo first.2 next.2⟩
  id_then _ := Prod.ext (arrow_eq _ _) (arrow_eq _ _)
  then_id _ := Prod.ext (arrow_eq _ _) (arrow_eq _ _)
  assoc _ _ _ := Prod.ext (arrow_eq _ _) (arrow_eq _ _)

private theorem grid_eq {m n : Nat} {a b : (grid m n).Obj} (first next : (grid m n).Hom a b) : first = next :=
  Prod.ext (arrow_eq _ _) (arrow_eq _ _)

abbrev OrdinalMap (m n : Nat) := { f : Fin (m+1) → Fin (n+1) // ∀ {a b}, a ≤ b → f a ≤ f b }

namespace OrdinalMap

variable {k m n : Nat}

def identity (n : Nat) : OrdinalMap n n := ⟨id, fun same => same⟩

def compose (first : OrdinalMap k m) (next : OrdinalMap m n) : OrdinalMap k n :=
  ⟨next.val ∘ first.val, fun order => next.property (first.property order)⟩

def toFunctor (f : OrdinalMap m n) : Functor (ordinal m) (ordinal n) where
  obj := f.val
  map arrow := ⟨f.property arrow.down⟩
  map_id _ := arrow_eq _ _
  map_comp _ _ := arrow_eq _ _

end OrdinalMap

variable {m n m' n' m'' n'' : Nat}

def gridMap (horizontal : OrdinalMap m' m) (vertical : OrdinalMap n' n) : Functor (grid m' n') (grid m n) where
  obj pair := ⟨horizontal.val pair.1, vertical.val pair.2⟩
  map pair := ⟨horizontal.toFunctor.map pair.1, vertical.toFunctor.map pair.2⟩
  map_id _ := grid_eq _ _
  map_comp _ _ := grid_eq _ _

/-- A bisimplex of the classification diagram of the checked typed
    syntax. Marks are the actual whole-context homotopy equivalences. -/
structure Simplex (m n : Nat) where
  diagram : Functor (grid m n) category
  marks : ∀ (column : (ordinal m).Obj) {a b : (ordinal n).Obj} (vertical : (ordinal n).Hom a b),
    Weak (diagram.map (a := (column, a)) (b := (column, b)) ⟨(ordinal m).id column, vertical⟩)

namespace Simplex

theorem ext {first next : Simplex m n} (same : first.diagram = next.diagram) : first = next := by
  cases first
  cases next
  cases same
  rfl

/-- Restrictions of both directions preserve the vertical marks. -/
def restrict (simplex : Simplex m n) (horizontal : OrdinalMap m' m) (vertical : OrdinalMap n' n) : Simplex m' n' := by
  refine ⟨(gridMap horizontal vertical).comp simplex.diagram, ?_⟩
  intro column a b arrow
  exact simplex.marks (horizontal.val column) (vertical.toFunctor.map arrow)

theorem restrict_identity (s : Simplex m n) : s.restrict (OrdinalMap.identity m) (OrdinalMap.identity n) = s := by
  apply ext
  apply Functor.ext_pointwise (fun _ => rfl)
  intro _ _ arrow
  exact heq_of_eq (congrArg s.diagram.map (grid_eq ((gridMap (OrdinalMap.identity m) (OrdinalMap.identity n)).map arrow) arrow))

theorem restrict_comp (s : Simplex m n) (first : OrdinalMap m' m) (second : OrdinalMap n' n)
    (earlier : OrdinalMap m'' m') (other : OrdinalMap n'' n') :
    (s.restrict first second).restrict earlier other = s.restrict (earlier.compose first) (other.compose second) := by
  apply ext
  apply Functor.ext_pointwise (fun _ => rfl)
  intro _ _ arrow
  exact heq_of_eq (congrArg s.diagram.map
    (grid_eq ((gridMap first second).map ((gridMap earlier other).map arrow))
      ((gridMap (earlier.compose first) (other.compose second)).map arrow)))

end Simplex

private def zeroRow (m : Nat) : Functor (ordinal m) (grid m 0) where
  obj a := (a, 0)
  map f := (f, (ordinal 0).id 0)
  map_id _ := grid_eq _ _
  map_comp _ _ := grid_eq _ _

private def forgetRow (m : Nat) : Functor (grid m 0) (ordinal m) where
  obj := Prod.fst
  map := Prod.fst
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The row with zero vertical degree is the ordinary nerve of the
    judgmental category, realized by its ordinal diagrams. -/
def readZeroRow (s : Simplex m 0) : Functor (ordinal m) category := (zeroRow m).comp s.diagram

def includeZeroRow (chain : Functor (ordinal m) category) : Simplex m 0 := by
  refine ⟨(forgetRow m).comp chain, ?_⟩
  intro column a b arrow
  change Weak (chain.map ((ordinal m).id column))
  rw [chain.map_id column]
  exact actualContextualPathObjects.weak_of_iso
    ⟨category.id (chain.obj column), category.id_then _, category.id_then _⟩

@[simp] theorem readZeroRow_include (chain : Functor (ordinal m) category) : readZeroRow (includeZeroRow chain) = chain := by
  apply Functor.ext_pointwise (fun _ => rfl)
  intro _ _ _
  rfl

private theorem uniqueZero (row : Fin 1) : row = 0 := Fin.ext (by have := row.isLt; omega)

@[simp] theorem includeZeroRow_read (s : Simplex m 0) : includeZeroRow (readZeroRow s) = s := by
  apply Simplex.ext
  apply Functor.ext_pointwise
  · rintro ⟨column, row⟩
    have same : row = 0 := uniqueZero row
    cases same
    rfl
  · intro x y arrow
    obtain ⟨first, row⟩ := x
    obtain ⟨last, row'⟩ := y
    have src : row = 0 := uniqueZero row
    have dst : row' = 0 := uniqueZero row'
    cases src
    cases dst
    exact heq_of_eq (congrArg s.diagram.map (grid_eq (arrow.1, (ordinal 0).id 0) arrow))

end SyntacticCwF.HoTTComprehension.Judgmental.ClassificationDiagram
