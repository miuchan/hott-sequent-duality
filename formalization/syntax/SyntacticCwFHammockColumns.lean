import SyntacticCwFHammockWords
import CubicalSignatureAdaptiveRoofNerves

namespace SyntacticCwF.Hammock

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Transformation)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

universe u

variable {C : SortCategory.{u,u}}

/-- A column of a degree-`n` hammock is an actual ordinal diagram
    whose vertical arrows are marked. -/
structure Column (M : Marking C) (n : Nat) where
  diagram : Nerve.Simplex C n
  marked : ∀ {a b : Fin (n+1)} (vertical : (Nerve.ordinal n).Hom a b), M.weak (diagram.map vertical)

namespace Column

variable {M : Marking C} {n : Nat}

/-- The marking on the fixed diagram is propositional. -/
theorem ext {first next : Column M n} (same : first.diagram = next.diagram) : first = next := by
  cases first
  cases next
  cases same
  rfl

/-- The forward horizontal arrows are all commuting transformations.
    The category's marking will select the backward arrows. -/
abbrev Hom (first next : Column M n) := Transformation first.diagram next.diagram

variable {first next last : Column M n}

/-- A horizontal arrow is determined by its original components. -/
theorem hom_ext {left right : Hom first next} (same : ∀ i, left.component i = right.component i) :
    left = right := by
  cases left with
  | mk components natural =>
    cases right with
    | mk components' natural' =>
      have equal : components = components' := funext same
      cases equal
      rfl

theorem hom_heq {first' next' : Column M n} {left : Hom first next} {right : Hom first' next'}
    (sources : first = first') (targets : next = next')
    (same : ∀ i, HEq (left.component i) (right.component i)) : HEq left right := by
  cases sources
  cases targets
  exact heq_of_eq (hom_ext fun i => eq_of_heq (same i))

def identity (column : Column M n) : Hom column column where
  component i := C.id (column.diagram.obj i)
  natural arrow := (C.then_id (column.diagram.map arrow)).trans (C.id_then (column.diagram.map arrow)).symm

def thenDo (left : Hom first next) (right : Hom next last) : Hom first last where
  component i := C.thenDo (left.component i) (right.component i)
  natural {a b} arrow := by
    calc
      _ = C.thenDo (C.thenDo (first.diagram.map arrow) (left.component b)) (right.component b) :=
        (C.assoc (first.diagram.map arrow) (left.component b) (right.component b)).symm
      _ = C.thenDo (C.thenDo (left.component a) (next.diagram.map arrow)) (right.component b) :=
        congrArg (fun k => C.thenDo k (right.component b)) (left.natural arrow)
      _ = C.thenDo (left.component a) (C.thenDo (next.diagram.map arrow) (right.component b)) :=
        C.assoc (left.component a) (next.diagram.map arrow) (right.component b)
      _ = C.thenDo (left.component a) (C.thenDo (right.component a) (last.diagram.map arrow)) :=
        congrArg (C.thenDo (left.component a)) (right.natural arrow)
      _ = _ := (C.assoc (left.component a) (right.component a) (last.diagram.map arrow)).symm

/-- The degreewise category whose arrows are commuting horizontal
    columns. -/
def category (M : Marking C) (n : Nat) : SortCategory.{u,u} where
  Obj := Column M n
  Hom := Hom
  id := identity
  thenDo := thenDo
  id_then arrow := hom_ext fun i => C.id_then (arrow.component i)
  then_id arrow := hom_ext fun i => C.then_id (arrow.component i)
  assoc first next last := hom_ext fun i => C.assoc (first.component i) (next.component i) (last.component i)

/-- A backward horizontal column has marked components at every row. -/
def marking (M : Marking C) (n : Nat) : Marking (category M n) where
  weak arrow := ∀ i, M.weak (arrow.component i)
  identity column i := M.identity (column.diagram.obj i)
  compose first next i := M.compose (first i) (next i)

private theorem natural_of_identity {A B A' B' : C.Obj}
    (source : A = A') (target : B = B')
    {old : C.Hom A B} {new : C.Hom A' B'} {left : C.Hom A A'} {right : C.Hom B B'}
    (leftId : HEq left (C.id A)) (rightId : HEq right (C.id B))
    (square : C.thenDo old right = C.thenDo left new) : HEq old new := by
  cases source
  cases target
  have leftEq := eq_of_heq leftId
  have rightEq := eq_of_heq rightId
  exact heq_of_eq ((C.then_id old).symm.trans
    ((congrArg (C.thenDo old) rightEq.symm).trans
      (square.trans ((congrArg (fun arrow => C.thenDo arrow new) leftEq).trans (C.id_then new)))))

/-- A transformation with identity components through specified row
    endpoint equalities has identical marked endpoint diagrams. -/
theorem eq_of_identity_components (arrow : Hom first next)
    (endpoints : ∀ i, first.diagram.obj i = next.diagram.obj i)
    (same : ∀ i, HEq (arrow.component i) (C.id (first.diagram.obj i))) : first = next := by
  apply ext
  refine Functor.ext_pointwise (first := first.diagram) (next := next.diagram) endpoints ?_
  intro i j step
  exact natural_of_identity (endpoints i) (endpoints j) (same i) (same j) (arrow.natural step)

/-- After identifying its two columns, a transformation with identity
    components is the horizontal unit. -/
theorem heq_identity {arrow : Hom first next} (endpoints : first = next)
    (same : ∀ i, HEq (arrow.component i) (C.id (first.diagram.obj i))) :
    HEq arrow (identity first) :=
  hom_heq rfl endpoints.symm same

/-- The dependent name of an identity component records both its
    codomain and its arrow. Such names detect the horizontal unit. -/
theorem identity_of_named_components (arrow : Hom first next)
    (same : ∀ i, (⟨next.diagram.obj i, arrow.component i⟩ : Σ Y : C.Obj, C.Hom (first.diagram.obj i) Y) =
      ⟨first.diagram.obj i, C.id (first.diagram.obj i)⟩) :
    first = next ∧ HEq arrow (identity first) := by
  have endpoints (i : Fin (n+1)) : first.diagram.obj i = next.diagram.obj i :=
    (congrArg Sigma.fst (same i)).symm
  have values (i : Fin (n+1)) : HEq (arrow.component i) (C.id (first.diagram.obj i)) := by
    have value_heq (left right : Σ Y : C.Obj, C.Hom (first.diagram.obj i) Y)
        (eq : left = right) : HEq left.2 right.2 := by
      cases eq
      rfl
    exact value_heq _ _ (same i)
  have columns := eq_of_identity_components arrow endpoints values
  exact ⟨columns, heq_identity columns values⟩

section Restriction

variable {m l : Nat}

/-- Restrict along any ordinal map, including repetitions or skipped
    rows. The selected entries are the original marked arrows. -/
def restrict (column : Column M n) (a : Nerve.OrdinalMap m n) : Column M m :=
  ⟨Nerve.restrict column.diagram a, fun {_ _} step => column.marked (a.functor.map step)⟩

def restrictHom (arrow : Hom first next) (a : Nerve.OrdinalMap m n) :
    Hom (first.restrict a) (next.restrict a) :=
  Nerve.restrictTransformation arrow a

/-- Each ordinal restriction lifts to a literal functor of the
    degreewise column categories. -/
def restrictFunctor (M : Marking C) (a : Nerve.OrdinalMap m n) :
    Functor (category M n) (category M m) where
  obj column := column.restrict a
  map arrow := restrictHom arrow a
  map_id _ := hom_ext fun _ => rfl
  map_comp _ _ := hom_ext fun _ => rfl

theorem restrict_marked (a : Nerve.OrdinalMap m n) {arrow : Hom first next}
    (marked : (marking M n).weak arrow) : (marking M m).weak ((restrictFunctor M a).map arrow) :=
  fun i => marked (a.value i)

theorem restrictFunctor_id (M : Marking C) (n : Nat) :
    restrictFunctor M (Nerve.OrdinalMap.identity n) = Nerve.identity (category M n) := rfl

theorem restrictFunctor_comp (M : Marking C) (a : Nerve.OrdinalMap l m) (b : Nerve.OrdinalMap m n) :
    (restrictFunctor M b).comp (restrictFunctor M a) = restrictFunctor M (a.comp b) := rfl

end Restriction

/-- The outer columns at a fixed endpoint have only original
    identity substitutions in the vertical direction. -/
def constant (M : Marking C) (n : Nat) (X : C.Obj) : Column M n where
  diagram :=
    { obj := fun _ => X
      map := fun _ => C.id X
      map_id := fun _ => rfl
      map_comp := fun _ _ => (C.id_then (C.id X)).symm }
  marked _ := M.identity X

/-- A constant horizontal arrow is the same actual substitution
    at every row. -/
def constantHom (M : Marking C) (n : Nat) {X Y : C.Obj} (arrow : C.Hom X Y) :
    Hom (constant M n X) (constant M n Y) where
  component _ := arrow
  natural _ := (C.id_then arrow).trans (C.then_id arrow).symm

def constantFunctor (M : Marking C) (n : Nat) : Functor C (category M n) where
  obj := constant M n
  map := constantHom M n
  map_id _ := hom_ext fun _ => rfl
  map_comp _ _ := hom_ext fun _ => rfl

theorem constant_marked (M : Marking C) (n : Nat) {X Y : C.Obj} {arrow : C.Hom X Y} (marked : M.weak arrow) :
    (marking M n).weak (constantHom M n arrow) :=
  fun _ => marked

theorem restrict_constant (M : Marking C) {m n : Nat} (X : C.Obj) (a : Nerve.OrdinalMap m n) :
    (constant M n X).restrict a = constant M m X := rfl

theorem restrict_constantFunctor (M : Marking C) {m n : Nat} (a : Nerve.OrdinalMap m n) :
    (constantFunctor M n).comp (restrictFunctor M a) = constantFunctor M m := rfl

end Column
end SyntacticCwF.Hammock
