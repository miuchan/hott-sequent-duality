import SyntacticCwFHammockColumns
import SyntacticCwFHammockRoofWords
import SyntacticCwFHammockReducedCategory

namespace SyntacticCwF.Hammock.ZeroColumn

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

universe u v w

variable {C : SortCategory.{u,u}} (M : Marking C)

abbrev row : Functor (Column.category M 0) C := RoofWords.row M (n := 0) 0

abbrev constant : Functor C (Column.category M 0) := Column.constantFunctor M 0

private theorem row_is_zero (i : Fin 1) : i = 0 := Subsingleton.elim _ _

/-- The unique row determines the entire degree-zero marked column. -/
theorem constant_row_obj (column : Column M 0) : (constant M).obj ((row M).obj column) = column := by
  apply Column.ext
  apply Functor.ext_pointwise
  · intro i
    cases row_is_zero i
    rfl
  · intro i j arrow
    cases row_is_zero i
    cases row_is_zero j
    exact heq_of_eq ((column.diagram.map_id 0).symm.trans
      (congrArg column.diagram.map (Subsingleton.elim ((Nerve.ordinal 0).id 0) arrow)))

theorem constant_row_hom {first next : Column M 0} (arrow : Column.Hom first next) :
    HEq ((constant M).map ((row M).map arrow)) arrow := by
  apply Column.hom_heq (constant_row_obj M first) (constant_row_obj M next)
  intro i
  cases row_is_zero i
  rfl

@[simp] theorem row_constant (X : C.Obj) : (row M).obj ((constant M).obj X) = X := rfl

@[simp] theorem row_constant_hom {X Y : C.Obj} (arrow : C.Hom X Y) : (row M).map ((constant M).map arrow) = arrow := rfl

theorem row_then_constant : (row M).comp (constant M) = Nerve.identity (Column.category M 0) := by
  apply Functor.ext_pointwise (constant_row_obj M)
  intro _ _ arrow
  exact constant_row_hom M arrow

theorem constant_then_row : (constant M).comp (row M) = Nerve.identity C := rfl

theorem row_marked_iff {first next : Column M 0} (arrow : Column.Hom first next) :
    M.weak ((row M).map arrow) ↔ (Column.marking M 0).weak arrow := by
  constructor
  · intro marked i
    cases row_is_zero i
    exact marked
  · exact RoofWords.row_marked M 0 arrow

theorem constant_marked_iff {X Y : C.Obj} (arrow : C.Hom X Y) :
    (Column.marking M 0).weak ((constant M).map arrow) ↔ M.weak arrow :=
  ⟨fun weak => weak 0, Column.constant_marked M 0⟩

abbrev readWord {first next : Column M 0} (word : Word (Column.marking M 0) first next) :=
  word.map M (row M) (RoofWords.row_marked M 0)

abbrev writeWord {X Y : C.Obj} (word : Word M X Y) :=
  word.map (Column.marking M 0) (constant M) (fun _ => Column.constant_marked M 0)

private theorem map_functor_heq {A : SortCategory.{u,v}} {B : SortCategory.{w,w}}
    {source : Marking A} {target : Marking B} {F G : Functor A B} (equal : F = G)
    (preservesF : ∀ {X Y} (f : A.Hom X Y), source.weak f → target.weak (F.map f))
    (preservesG : ∀ {X Y} (f : A.Hom X Y), source.weak f → target.weak (G.map f))
    {X Y : A.Obj} (word : Word source X Y) : HEq (word.map target F preservesF) (word.map target G preservesG) := by
  cases equal
  rfl

@[simp] theorem read_write_word {X Y : C.Obj} (word : Word M X Y) : readWord M (writeWord M word) = word := by
  have composite := Word.map_comp (Column.marking M 0) M (constant M) (row M)
    (fun _ => Column.constant_marked M 0) (RoofWords.row_marked M 0) word
  exact composite.trans (Word.map_identity word)

/-- At arbitrary endpoint columns this equality uses the literal endpoint identifications
of the inverse functors. Both maps preserve the position and direction of every raw column. -/
theorem write_read_word_heq {first next : Column M 0} (word : Word (Column.marking M 0) first next) :
    HEq (writeWord M (readWord M word)) word := by
  have composite := Word.map_comp M (Column.marking M 0) (row M) (constant M)
    (RoofWords.row_marked M 0) (fun _ => Column.constant_marked M 0) word
  exact (heq_of_eq composite).trans
    ((map_functor_heq (row_then_constant M) (fun f weak => Column.constant_marked M 0 (RoofWords.row_marked M 0 f weak))
      (fun _ weak => weak) word).trans (heq_of_eq (Word.map_identity word)))

@[simp] theorem write_read_word {X Y : C.Obj}
    (word : Word (Column.marking M 0) (Column.constant M 0 X) (Column.constant M 0 Y)) :
    writeWord M (readWord M word) = word :=
  eq_of_heq (write_read_word_heq M word)

private theorem word_cases {X Y : C.Obj} (word : Word M X Y) :
    (X = Y ∧ HEq word (Word.nil (M := M) X)) ∨
      ∃ (Z : C.Obj) (direction : Direction) (arrow : Edge M direction X Z) (tail : Word M Z Y),
        word = .cons direction arrow tail := by
  cases word with
  | nil => exact .inl ⟨rfl, HEq.rfl⟩
  | cons direction arrow tail => exact .inr ⟨_, direction, arrow, tail, rfl⟩

/-- The first column of a nonempty degree-zero word is a constant original arrow in
its actual direction, followed by a strictly shorter word. -/
theorem nil_or_forward_or_backward {X Y : C.Obj}
    (word : Word (Column.marking M 0) (Column.constant M 0 X) (Column.constant M 0 Y)) :
    (X = Y ∧ HEq word (Word.nil (M := Column.marking M 0) (Column.constant M 0 X))) ∨
      (∃ (Z : C.Obj) (arrow : C.Hom X Z) (tail : Word (Column.marking M 0) (Column.constant M 0 Z) (Column.constant M 0 Y)),
        word = .cons .forward (Column.constantHom M 0 arrow) tail ∧ tail.length < word.length) ∨
      (∃ (Z : C.Obj) (arrow : C.Hom Z X) (weak : M.weak arrow)
        (tail : Word (Column.marking M 0) (Column.constant M 0 Z) (Column.constant M 0 Y)),
        word = .cons .backward ⟨Column.constantHom M 0 arrow, Column.constant_marked M 0 weak⟩ tail ∧ tail.length < word.length) := by
  rcases word_cases M (readWord M word) with ⟨same, empty⟩ | ⟨Z, direction, arrow, tail, begins⟩
  · have endpoints : X = Y := same
    subst Y
    exact .inl ⟨rfl, heq_of_eq ((write_read_word M word).symm.trans (congrArg (writeWord M) (eq_of_heq empty)))⟩
  · have head := (write_read_word M word).symm.trans (congrArg (writeWord M) begins)
    have smaller : (writeWord M tail).length < word.length := by
      rw [head]
      exact Nat.lt_succ_self _
    cases direction with
    | forward => exact .inr (.inl ⟨Z, arrow, writeWord M tail, head, smaller⟩)
    | backward => exact .inr (.inr ⟨Z, arrow.val, arrow.property, writeWord M tail, head, smaller⟩)

end SyntacticCwF.Hammock.ZeroColumn
