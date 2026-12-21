import SyntacticCwFHoTTClassificationDiagram

namespace SyntacticCwF.HoTTComprehension.Judgmental.ClassificationDiagram

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Transformation)

abbrev HorizontalDiagram (m : Nat) := Functor (ordinal m) category

/-- Vertical maps of horizontal diagrams are natural transformations whose components
are actual weak maps of syntactic contexts. -/
structure MarkedTransformation {m : Nat} (first next : HorizontalDiagram m) extends Transformation first next where
  weak : ∀ column, Weak (component column)

namespace MarkedTransformation

variable {m : Nat} {F G H : HorizontalDiagram m}

theorem ext {first next : MarkedTransformation F G} (same : ∀ a, first.component a = next.component a) :
    first = next := by
  cases first with
  | mk left leftWeak =>
    cases next with
    | mk right rightWeak =>
      cases left with
      | mk left leftNatural =>
        cases right with
        | mk right rightNatural =>
          have equal : left = right := funext same
          cases equal
          rfl

theorem heq_of_components {F' G' : HorizontalDiagram m} {left : MarkedTransformation F G}
    {right : MarkedTransformation F' G'} (sources : F = F') (targets : G = G')
    (same : ∀ column, HEq (left.component column) (right.component column)) : HEq left right := by
  cases sources
  cases targets
  exact heq_of_eq (ext fun column => eq_of_heq (same column))

def identity (F : HorizontalDiagram m) : MarkedTransformation F F where
  component column := category.id (F.obj column)
  natural arrow := (category.then_id (F.map arrow)).trans (category.id_then (F.map arrow)).symm
  weak column := actualContextualPathObjects.weak_of_iso
    ⟨category.id (F.obj column), category.id_then _, category.id_then _⟩

def thenDo (first : MarkedTransformation F G) (next : MarkedTransformation G H) : MarkedTransformation F H where
  component column := category.thenDo (first.component column) (next.component column)
  natural {a b} arrow := by
    calc
      _ = category.thenDo (category.thenDo (F.map arrow) (first.component b)) (next.component b) :=
        (category.assoc _ _ _).symm
      _ = category.thenDo (category.thenDo (first.component a) (G.map arrow)) (next.component b) :=
        congrArg (fun f => category.thenDo f (next.component b)) (first.natural arrow)
      _ = category.thenDo (first.component a) (category.thenDo (G.map arrow) (next.component b)) :=
        category.assoc _ _ _
      _ = category.thenDo (first.component a) (category.thenDo (next.component a) (H.map arrow)) :=
        congrArg (category.thenDo (first.component a)) (next.natural arrow)
      _ = _ := (category.assoc _ _ _).symm
  weak column := (weak_two_of_three (first.component column) (next.component column)).1
    (first.weak column) (next.weak column)

end MarkedTransformation

/-- The ordinary category whose nerve is the vertical simplicial direction. -/
abbrev markedDiagrams (m : Nat) : SortCategory where
  Obj := HorizontalDiagram m
  Hom := MarkedTransformation
  id := MarkedTransformation.identity
  thenDo := MarkedTransformation.thenDo
  id_then arrow := MarkedTransformation.ext fun column => category.id_then (arrow.component column)
  then_id arrow := MarkedTransformation.ext fun column => category.then_id (arrow.component column)
  assoc _ _ _ := MarkedTransformation.ext fun _ => category.assoc _ _ _

/-- Precomposition by a horizontal ordinal map preserves objectwise weak transformations. -/
def restrictDiagrams {m m' : Nat} (horizontal : OrdinalMap m' m) : Functor (markedDiagrams m) (markedDiagrams m') where
  obj F := horizontal.toFunctor.comp F
  map arrow :=
    { component := fun column => arrow.component (horizontal.val column)
      natural := fun h => arrow.natural (horizontal.toFunctor.map h)
      weak := fun column => arrow.weak (horizontal.val column) }
  map_id _ := MarkedTransformation.ext fun _ => rfl
  map_comp _ _ := MarkedTransformation.ext fun _ => rfl

private theorem ordinal_arrow_unique {n : Nat} {a b : (ordinal n).Obj} (first next : (ordinal n).Hom a b) :
    first = next := by
  cases first
  cases next
  rfl

private theorem grid_arrow_unique {m n : Nat} {a b : (grid m n).Obj} (first next : (grid m n).Hom a b) :
    first = next := Prod.ext (ordinal_arrow_unique _ _) (ordinal_arrow_unique _ _)

variable {m n : Nat}

private def rowInclusion (row : (ordinal n).Obj) : Functor (ordinal m) (grid m n) where
  obj column := (column, row)
  map arrow := (arrow, (ordinal n).id row)
  map_id _ := grid_arrow_unique _ _
  map_comp _ _ := grid_arrow_unique _ _

namespace Simplex

def row (s : Simplex m n) (a : (ordinal n).Obj) : HorizontalDiagram m := (rowInclusion a).comp s.diagram

def vertical (s : Simplex m n) {a b : (ordinal n).Obj} (arrow : (ordinal n).Hom a b) :
    MarkedTransformation (s.row a) (s.row b) where
  component column := s.diagram.map (a := (column, a)) (b := (column, b)) ((ordinal m).id column, arrow)
  natural {i j} h := by
    let hStart : (grid m n).Hom (i, a) (j, a) := (h, (ordinal n).id a)
    let hEnd : (grid m n).Hom (i, b) (j, b) := (h, (ordinal n).id b)
    let vStart : (grid m n).Hom (i, a) (i, b) := ((ordinal m).id i, arrow)
    let vEnd : (grid m n).Hom (j, a) (j, b) := ((ordinal m).id j, arrow)
    exact (s.diagram.map_comp hStart vEnd).symm.trans
      ((congrArg s.diagram.map (grid_arrow_unique _ _)).trans (s.diagram.map_comp vStart hEnd))
  weak column := s.marks column arrow

/-- Read a grid as an ordinary nerve simplex of the category of marked horizontal diagrams. -/
def toNerve (s : Simplex m n) : Functor (ordinal n) (markedDiagrams m) where
  obj := s.row
  map := s.vertical
  map_id a := MarkedTransformation.ext fun column => s.diagram.map_id (column, a)
  map_comp {a b c} first next := MarkedTransformation.ext fun column =>
    let vFirst : (grid m n).Hom (column, a) (column, b) := ((ordinal m).id column, first)
    let vNext : (grid m n).Hom (column, b) (column, c) := ((ordinal m).id column, next)
    let vBoth : (grid m n).Hom (column, a) (column, c) := ((ordinal m).id column, (ordinal n).thenDo first next)
    (congrArg s.diagram.map (grid_arrow_unique vBoth ((grid m n).thenDo vFirst vNext))).trans
      (s.diagram.map_comp vFirst vNext)

/-- Reconstruct the grid by traversing the horizontal arrow in its source row and then
the marked component at its target column. Naturality gives the grid composition law. -/
def ofNerve (chain : Functor (ordinal n) (markedDiagrams m)) : Simplex m n where
  diagram :=
    { obj := fun a => (chain.obj a.2).obj a.1
      map := fun {a b} arrow => category.thenDo ((chain.obj a.2).map arrow.1)
        ((chain.map arrow.2).component b.1)
      map_id := fun a => by
        change category.thenDo ((chain.obj a.2).map ((ordinal m).id a.1))
            ((chain.map ((ordinal n).id a.2)).component a.1) = _
        rw [(chain.obj a.2).map_id a.1, chain.map_id a.2]
        exact category.id_then _
      map_comp := fun {a b c} first next => by
        change category.thenDo ((chain.obj a.2).map ((ordinal m).thenDo first.1 next.1))
            ((chain.map ((ordinal n).thenDo first.2 next.2)).component c.1) = _
        rw [(chain.obj a.2).map_comp, chain.map_comp]
        let firstHorizontal := (chain.obj a.2).map first.1
        let nextInSource := (chain.obj a.2).map next.1
        let nextInMiddle := (chain.obj b.2).map next.1
        let firstAtTarget := (chain.map first.2).component c.1
        let firstAtMiddle := (chain.map first.2).component b.1
        let nextVertical := (chain.map next.2).component c.1
        calc
          category.thenDo (category.thenDo firstHorizontal nextInSource) (category.thenDo firstAtTarget nextVertical) =
              category.thenDo firstHorizontal (category.thenDo nextInSource (category.thenDo firstAtTarget nextVertical)) :=
            category.assoc _ _ _
          _ = category.thenDo firstHorizontal (category.thenDo (category.thenDo nextInSource firstAtTarget) nextVertical) :=
            congrArg (category.thenDo firstHorizontal) (category.assoc _ _ _).symm
          _ = category.thenDo firstHorizontal (category.thenDo (category.thenDo firstAtMiddle nextInMiddle) nextVertical) :=
            congrArg (fun f => category.thenDo firstHorizontal (category.thenDo f nextVertical))
              ((chain.map first.2).natural next.1)
          _ = category.thenDo firstHorizontal (category.thenDo firstAtMiddle (category.thenDo nextInMiddle nextVertical)) :=
            congrArg (category.thenDo firstHorizontal) (category.assoc _ _ _)
          _ = _ := (category.assoc _ _ _).symm }
  marks column {a b} arrow := by
    change Weak (category.thenDo ((chain.obj a).map ((ordinal m).id column)) ((chain.map arrow).component column))
    rw [(chain.obj a).map_id column, category.id_then]
    exact (chain.map arrow).weak column

@[simp] theorem ofNerve_toNerve (s : Simplex m n) : ofNerve s.toNerve = s := by
  apply Simplex.ext
  apply Functor.ext_pointwise
  · intro _
    rfl
  · intro a b arrow
    apply heq_of_eq
    let horizontal : (grid m n).Hom a (b.1, a.2) := (arrow.1, (ordinal n).id a.2)
    let vertical : (grid m n).Hom (b.1, a.2) b := ((ordinal m).id b.1, arrow.2)
    exact (s.diagram.map_comp horizontal vertical).symm.trans
      (congrArg s.diagram.map (grid_arrow_unique _ _))

@[simp] theorem toNerve_ofNerve (chain : Functor (ordinal n) (markedDiagrams m)) : (ofNerve chain).toNerve = chain := by
  have rows (a : (ordinal n).Obj) : (ofNerve chain).row a = chain.obj a := by
    apply Functor.ext_pointwise
    · intro _
      rfl
    · intro i j arrow
      apply heq_of_eq
      change category.thenDo ((chain.obj a).map arrow) ((chain.map ((ordinal n).id a)).component j) = _
      rw [chain.map_id a]
      exact category.then_id _
  apply Functor.ext_pointwise rows
  intro a b arrow
  apply MarkedTransformation.heq_of_components (rows a) (rows b)
  intro column
  apply heq_of_eq
  change category.thenDo ((chain.obj a).map ((ordinal m).id column)) ((chain.map arrow).component column) = _
  rw [(chain.obj a).map_id column]
  exact category.id_then _

/-- The correspondence commutes with all ordinal face and degeneracy operators in both directions. -/
theorem toNerve_restrict (s : Simplex m n) {m' n' : Nat} (horizontal : OrdinalMap m' m) (vertical : OrdinalMap n' n) :
    (s.restrict horizontal vertical).toNerve = (vertical.toFunctor.comp s.toNerve).comp (restrictDiagrams horizontal) := by
  have rows (a : (ordinal n').Obj) : (s.restrict horizontal vertical).row a =
      (restrictDiagrams horizontal).obj (s.row (vertical.val a)) := by
    apply Functor.ext_pointwise
    · intro _
      rfl
    · intro _ _ _
      rfl
  apply Functor.ext_pointwise rows
  intro a b arrow
  apply MarkedTransformation.heq_of_components (rows a) (rows b)
  intro _
  rfl

end Simplex

end SyntacticCwF.HoTTComprehension.Judgmental.ClassificationDiagram
