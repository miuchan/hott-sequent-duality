import SyntacticCwFHammockHorizontalReplacement
import SyntacticCwFHammockTimedColumns

namespace SyntacticCwF.Hammock.HorizontalReplacement

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open Reversals (WeakArrow)
open NatCubical.SimpleFunctions (ReductionPath)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) {V : Marks (C := C)}
  (setup : Setup M V) (sweep : Sweep M setup)

private def all : Marking (WeakArrow.category M) :=
  ⟨fun _ => True, fun _ => trivial, fun _ _ => trivial⟩

section Column

variable {n : Nat} {left right : Column M n}
  (arrow : Edge (Column.marking M n) .backward left right)

private def ordered : Column (all M) n :=
  ⟨rows M arrow, fun _ => trivial⟩

private abbrev timed (time : Nerve.OrdinalMap n 1) :=
  TimedColumns.column (all M) M (source M) setup.apex sweep.graph
    (fun s _ => s.sourceWeak) (fun s _ => setup.apexMarked s) sweep.graphMarked time (ordered M arrow)

private abbrev toLast (time : Nerve.OrdinalMap n 1) :=
  TimedColumns.toLast (all M) M (source M) setup.apex sweep.graph
    (fun s _ => s.sourceWeak) (fun s _ => setup.apexMarked s) sweep.graphMarked time (ordered M arrow)

/-- Replace the backward column along the given original marked
    graph sweep. At the initial time its extra forward leg is an
    identity. At the last time both chosen legs are present. -/
def timedBackward (time : Nerve.OrdinalMap n 1) : Word (Column.marking M n) left right :=
  .cons .backward
    ⟨Column.thenDo (toLast M setup sweep arrow time) (coverColumn M setup arrow),
      fun i => M.compose
        (TimedColumns.toLast_marked (all M) M (source M) setup.apex sweep.graph
          (fun s _ => s.sourceWeak) (fun s _ => setup.apexMarked s) sweep.graphMarked time (ordered M arrow) i)
        (setup.coverMarked ((rows M arrow).obj i))⟩
    (.cons .forward (Column.thenDo (toLast M setup sweep arrow time) (exitColumn M setup arrow)) (.nil _))

/-- If the selected original backward slot already carries the
    stronger marks, all times of its local graph sweep still carry
    those marks. The marked predicate is checked on each original row. -/
theorem timedBackward_strong (time : Nerve.OrdinalMap n 1)
    (original : ∀ i, V (arrow.val.component i)) :
    strongBackwards M (V := V) (timedBackward M setup sweep arrow time) := by
  refine ⟨fun i => ?_, trivial⟩
  exact TimedColumns.toLast_component_cases (all M) M (source M) setup.apex sweep.graph
    (fun s _ => s.sourceWeak) (fun s _ => setup.apexMarked s) sweep.graphMarked time (ordered M arrow) i
    (fun {_} m => V (C.thenDo m (setup.cover.component ((rows M arrow).obj i))))
    ((sweep.coverReads ((rows M arrow).obj i)).symm ▸ original i)
    ((C.id_then (setup.cover.component ((rows M arrow).obj i))).symm ▸ setup.coverIn ((rows M arrow).obj i))

theorem timedBackward_restrict {m : Nat} (time : Nerve.OrdinalMap n 1) (shape : Nerve.OrdinalMap m n) :
    (timedBackward M setup sweep arrow time).map (Column.marking M m) (Column.restrictFunctor M shape)
      (fun _ marked => Column.restrict_marked shape marked) =
    timedBackward M setup sweep
      (Edge.map (Column.marking M n) (Column.marking M m) (Column.restrictFunctor M shape)
        (fun _ marked => Column.restrict_marked shape marked) arrow) (shape.comp time) := rfl

private theorem wordHEq {n : Nat} {left first next right : Column M n}
    (apex : first = next) {a : Edge (Column.marking M n) .backward left first}
    {b : Edge (Column.marking M n) .backward left next}
    {p : Column.Hom first right} {q : Column.Hom next right}
    (cover : HEq a.val b.val) (exit : HEq p q) :
    Word.cons (M := Column.marking M n) .backward a (.cons .forward p (Word.nil (M := Column.marking M n) right)) =
      Word.cons (M := Column.marking M n) .backward b (.cons .forward q (Word.nil (M := Column.marking M n) right)) := by
  cases apex
  have aEq : a = b := Subtype.ext (eq_of_heq cover)
  cases aEq
  cases eq_of_heq exit
  rfl

private theorem atZero :
    timed M setup sweep arrow (Nerve.constantTime n false) = right :=
  Column.ext (Nerve.homotopy_zero sweep.graph (rows M arrow))

private theorem atOne :
    timed M setup sweep arrow (Nerve.constantTime n true) = apexColumn M setup arrow :=
  Column.ext (Nerve.homotopy_one sweep.graph (rows M arrow))

theorem timedBackward_zero :
    timedBackward M setup sweep arrow (Nerve.constantTime n false) =
      Word.cons (M := Column.marking M n) .backward arrow (.cons .forward (Column.identity right) (.nil _)) := by
  apply wordHEq M (atZero M setup sweep arrow)
  · exact Column.hom_heq (atZero M setup sweep arrow) rfl
      (fun i => heq_of_eq (sweep.coverReads ((rows M arrow).obj i)))
  · exact Column.hom_heq (atZero M setup sweep arrow) rfl
      (fun i => heq_of_eq (sweep.exitReads ((rows M arrow).obj i)))

theorem timedBackward_one :
    timedBackward M setup sweep arrow (Nerve.constantTime n true) =
      backwardColumns M setup arrow := by
  apply wordHEq M (atOne M setup sweep arrow)
  · exact Column.hom_heq (atOne M setup sweep arrow) rfl (fun _ => heq_of_eq (C.id_then _))
  · exact Column.hom_heq (atOne M setup sweep arrow) rfl (fun _ => heq_of_eq (C.id_then _))

end Column
section Words

variable {n : Nat}

/-- Sweep every backward slot at the same time in the same original
    ladder. Forward slots and both exterior columns are unchanged. -/
def timedExpand (time : Nerve.OrdinalMap n 1) :
    ∀ {A B : Column M n}, Word (Column.marking M n) A B → Word (Column.marking M n) A B
  | _, _, .nil A => .nil A
  | _, _, .cons .forward h tail => .cons .forward h (timedExpand time tail)
  | _, _, .cons .backward h tail => (timedBackward M setup sweep h time).append (timedExpand time tail)

theorem timedExpand_restrict {m : Nat} (time : Nerve.OrdinalMap n 1) (shape : Nerve.OrdinalMap m n) :
    ∀ {A B : Column M n} (word : Word (Column.marking M n) A B),
    (timedExpand M setup sweep time word).map (Column.marking M m) (Column.restrictFunctor M shape)
      (fun _ mark => Column.restrict_marked shape mark) =
    timedExpand M setup sweep (shape.comp time) (word.map (Column.marking M m) (Column.restrictFunctor M shape)
      (fun _ mark => Column.restrict_marked shape mark))
  | _, _, .nil _ => rfl
  | _, _, .cons .forward _ tail => congrArg (Word.cons .forward _) (timedExpand_restrict time shape tail)
  | _, _, .cons .backward arrow tail =>
    (Word.map_append (Column.marking M m) (Column.restrictFunctor M shape)
      (fun _ mark => Column.restrict_marked shape mark) _ _).trans
        ((congrArg (fun w => w.append ((timedExpand M setup sweep time tail).map
          (Column.marking M m) (Column.restrictFunctor M shape) (fun _ mark => Column.restrict_marked shape mark)))
          (timedBackward_restrict M setup sweep arrow time shape)).trans
            (congrArg (timedBackward M setup sweep
              (Edge.map (Column.marking M n) (Column.marking M m) (Column.restrictFunctor M shape)
                (fun _ mark => Column.restrict_marked shape mark) arrow) (shape.comp time)).append
              (timedExpand_restrict time shape tail)))

private theorem extend_reduced {A B D : Column M n} (head : Word (Column.marking M n) A B)
    {old next : Word (Column.marking M n) B D} (reads : Word.reduce old = Word.reduce next) :
    Word.reduce (head.append old) = Word.reduce (head.append next) :=
  (Word.reduce_append_right head old).symm.trans
    ((congrArg (fun word => Word.reduce (head.append word.val)) reads).trans
      (Word.reduce_append_right head next))

/-- The padded initial word reduces by literal deletions of the
    identity return columns, using every original input arrow. -/
theorem timedExpand_zero :
    ∀ {A B : Column M n} (word : Word (Column.marking M n) A B),
    Word.reduce (timedExpand M setup sweep (Nerve.constantTime n false) word) = Word.reduce word
  | _, _, .nil _ => rfl
  | _, _, .cons .forward f tail => extend_reduced M (.cons .forward f (.nil _)) (timedExpand_zero tail)
  | _, _, .cons .backward f tail =>
    (congrArg (fun word => Word.reduce (word.append (timedExpand M setup sweep (Nerve.constantTime n false) tail)))
      (timedBackward_zero M setup sweep f)).trans
      ((Word.reduce_eq_of_steps (.single (.inside f (.drop .forward _)))).trans
        (extend_reduced M (.cons .backward f (.nil _)) (timedExpand_zero tail)))

theorem timedExpand_one :
    ∀ {A B : Column M n} (word : Word (Column.marking M n) A B),
    timedExpand M setup sweep (Nerve.constantTime n true) word = expand M setup word
  | _, _, .nil _ => rfl
  | _, _, .cons .forward f tail => congrArg (Word.cons .forward f) (timedExpand_one tail)
  | _, _, .cons .backward f tail =>
      (congrArg (fun word => word.append (timedExpand M setup sweep (Nerve.constantTime n true) tail))
        (timedBackward_one M setup sweep f)).trans
        (congrArg (backwardColumns M setup f).append (timedExpand_one tail))

end Words

/-- The ordinary reduction of an unreduced marked hammock is
    homotopic to the reduction of its simultaneous stronger-label
    backward expansion, through actual original-width input ladders.
    No claim is made that intermediate words respect reduction
    relations on the input. -/
def expansionHomotopy (X Y : C.Obj) :
    Simplicial.Homotopy (normalization M X Y) ((expandRaw M setup X Y).thenMap (normalization M X Y)) where
  value word time := Word.reduce (timedExpand M setup sweep time word)
  zero word := timedExpand_zero M setup sweep word
  one word := congrArg Word.reduce (timedExpand_one M setup sweep word)
  natural shape word time :=
    (congrArg Word.reduce (timedExpand_restrict M setup sweep time shape word)).symm.trans
      (restrict_word M shape (timedExpand M setup sweep time word)).symm

end
end SyntacticCwF.Hammock.HorizontalReplacement
