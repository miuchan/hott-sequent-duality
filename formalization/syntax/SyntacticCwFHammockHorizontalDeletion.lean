import SyntacticCwFHammockHorizontalSubcomplex

namespace SyntacticCwF.Hammock.HorizontalDeletion

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.SimpleFunctions (ReductionPath)
open HorizontalReplacement

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M V : Marking C)
  (setup : Setup M V.weak) (sweep : Sweep M setup)
  (X Y : C.Obj)

/-- A word with a named internal cut. The middle column moves
    along the entire vertical ordinal, and is not assumed constant. -/
structure Context (n : Nat) where
  mid : Column M n
  before : Word (Column.marking M n) (Column.constant M n X) mid
  after : Word (Column.marking M n) mid (Column.constant M n Y)

private abbrev restriction {m n : Nat} (shape : Nerve.OrdinalMap m n)
    {A B : Column M n} (word : Word (Column.marking M n) A B) :=
  word.map (Column.marking M m) (Column.restrictFunctor M shape) (fun _ mark => Column.restrict_marked shape mark)

private def restrictContext {m n : Nat} (shape : Nerve.OrdinalMap m n) (c : Context M X Y n) :
    Context M X Y m :=
  ⟨c.mid.restrict shape, restriction M shape c.before, restriction M shape c.after⟩

private theorem context_ext {n : Nat} {a b : Context M X Y n} (mid : a.mid = b.mid)
    (before : HEq a.before b.before) (after : HEq a.after b.after) : a = b := by
  cases a
  cases b
  cases mid
  cases before
  cases after
  rfl

/-- The simplicial parameter space for deleting a named identity in
    any original moving context. -/
def contextSpace : Simplicial.{u} where
  grade n := Context M X Y n
  restrict := restrictContext M X Y
  ident c := context_ext M X Y rfl (heq_of_eq (Word.map_identity c.before)) (heq_of_eq (Word.map_identity c.after))
  comp first next c := context_ext M X Y rfl
    (heq_of_eq (Word.map_comp (Column.marking M _) (Column.marking M _)
      (Column.restrictFunctor M next) (Column.restrictFunctor M first)
      (fun _ mark => Column.restrict_marked next mark) (fun _ mark => Column.restrict_marked first mark) c.before))
    (heq_of_eq (Word.map_comp (Column.marking M _) (Column.marking M _)
      (Column.restrictFunctor M next) (Column.restrictFunctor M first)
      (fun _ mark => Column.restrict_marked next mark) (fun _ mark => Column.restrict_marked first mark) c.after))

theorem expand_append {n : Nat} :
    ∀ {A B D : Column M n} (before : Word (Column.marking M n) A B) (after : Word (Column.marking M n) B D),
    expand M setup (before.append after) = (expand M setup before).append (expand M setup after)
  | _, _, _, .nil _, _ => rfl
  | _, _, _, .cons .forward f tail, after => congrArg (Word.cons .forward f) (expand_append tail after)
  | _, _, _, .cons .backward f tail, after =>
    (congrArg (backwardColumns M setup f).append (expand_append tail after)).trans (Word.append_assoc _ _ _).symm

/-- Removing the indicated slot retains both surrounding original
    words and their common column. -/
def deleted : Simplicial.Map (contextSpace M X Y) (rawMappingSpace M X Y) where
  apply c := c.before.append c.after
  natural shape c := (Word.map_append (Column.marking M _) (Column.restrictFunctor M shape)
    (fun _ mark => Column.restrict_marked shape mark) c.before c.after).symm

/-- Insert exactly one backward identity column at the indicated
    moving cut. -/
def inserted : Simplicial.Map (contextSpace M X Y) (rawMappingSpace M X Y) where
  apply c := c.before.append (.cons .backward (Edge.identity (Column.marking M _) .backward c.mid) c.after)
  natural {m n} shape c := by
    let z := Edge.identity (Column.marking M n) .backward c.mid
    have identityRead := Edge.map_identity (Column.marking M n) (Column.marking M m) (Column.restrictFunctor M shape)
      (fun _ mark => Column.restrict_marked shape mark) .backward c.mid
    have mapped := Word.map_append (Column.marking M m) (Column.restrictFunctor M shape)
      (fun _ mark => Column.restrict_marked shape mark) c.before (.cons .backward z c.after)
    exact (mapped.trans (congrArg (restriction M shape c.before).append
      (congrArg (fun arrow => Word.cons .backward arrow (restriction M shape c.after)) identityRead))).symm

private def rawSweep {n : Nat} (c : Context M X Y n) (time : Nerve.OrdinalMap n 1) :
    (rawMappingSpace M X Y).grade n :=
  (expand M setup c.before).append
    ((timedBackward M setup sweep (Edge.identity (Column.marking M _) .backward c.mid) time).append (expand M setup c.after))

private theorem sweep_marks {n : Nat} (c : Context M X Y n) (time : Nerve.OrdinalMap n 1) :
    strongBackwards M (V := V.weak) (rawSweep M V setup sweep X Y c time) :=
  append_strong M V _ _ (expands_strong M setup c.before)
    (append_strong M V _ _ (timedBackward_strong M setup sweep (Edge.identity (Column.marking M _) .backward c.mid) time
      (fun i => V.identity (c.mid.diagram.obj i))) (expands_strong M setup c.after))

private theorem sweep_restrict {m n : Nat} (shape : Nerve.OrdinalMap m n) (c : Context M X Y n)
    (time : Nerve.OrdinalMap n 1) :
    restriction M shape (rawSweep M V setup sweep X Y c time) =
      rawSweep M V setup sweep X Y (restrictContext M X Y shape c) (shape.comp time) := by
  let before := expand M setup c.before
  let after := expand M setup c.after
  let middle := timedBackward M setup sweep (Edge.identity (Column.marking M n) .backward c.mid) time
  let F := Column.restrictFunctor M shape
  let N := Column.marking M m
  have whole := Word.map_append N F (fun _ mark => Column.restrict_marked shape mark) before (middle.append after)
  have inner := Word.map_append N F (fun _ mark => Column.restrict_marked shape mark) middle after
  have first := expand_restrict M setup shape c.before
  have last := expand_restrict M setup shape c.after
  have atMid := (timedBackward_restrict M setup sweep (Edge.identity (Column.marking M n) .backward c.mid) time shape).trans
    (congrArg (fun edge => timedBackward M setup sweep edge (shape.comp time))
      (Edge.map_identity _ N F (fun _ mark => Column.restrict_marked shape mark) .backward c.mid))
  exact whole.trans ((congrArg (fun w => w.append (restriction M shape (middle.append after))) first).trans
    (congrArg (expand M setup (restrictContext M X Y shape c).before).append
      (inner.trans ((congrArg (fun w => w.append (restriction M shape after)) atMid).trans
        (congrArg (timedBackward M setup sweep (Edge.identity N .backward (F.obj c.mid)) (shape.comp time)).append last)))))

private theorem sweep_zero {n : Nat} (c : Context M X Y n) :
    Word.reduce (rawSweep M V setup sweep X Y c (Nerve.constantTime n false)) =
      Word.reduce (expand M setup (c.before.append c.after)) := by
  rw [rawSweep, timedBackward_zero, expand_append]
  let before := expand M setup c.before
  let after := expand M setup c.after
  let back := Edge.identity (Column.marking M n) .backward c.mid
  have deletes :
      Word.Steps (before.append (.cons .backward back
        (.cons .forward (Edge.identity (Column.marking M n) .forward c.mid) after))) (before.append after) :=
    .more ((Word.Step.drop .backward _).append_left before) (.single ((Word.Step.drop .forward _).append_left before))
  exact Word.reduce_eq_of_steps deletes

private theorem sweep_one {n : Nat} (c : Context M X Y n) :
    rawSweep M V setup sweep X Y c (Nerve.constantTime n true) =
      expand M setup ((inserted M X Y).apply c) := by
  rw [rawSweep, timedBackward_one]
  exact (expand_append M V setup c.before (.cons .backward (Edge.identity (Column.marking M _) .backward c.mid) c.after)).symm

/-- Literal deletion of a backward identity descends through the
    horizontal expansion by a simplicial homotopy in the actual
    stronger-horizontal subcomplex, with arbitrary moving marked
    vertical columns and arbitrary fixed exterior endpoints. -/
def deletionHomotopy :
    Simplicial.Homotopy
      ((deleted M X Y).thenMap (expandedIntoSubcomplex M V setup X Y))
      ((inserted M X Y).thenMap (expandedIntoSubcomplex M V setup X Y)) where
  value c time := ⟨Word.reduce (rawSweep M V setup sweep X Y c time),
    reduce_strong M V _ (sweep_marks M V setup sweep X Y c time)⟩
  zero c := Subtype.ext (sweep_zero M V setup sweep X Y c)
  one c := Subtype.ext (congrArg Word.reduce (sweep_one M V setup sweep X Y c))
  natural shape c time := Subtype.ext ((congrArg Word.reduce
    (sweep_restrict M V setup sweep X Y shape c time)).symm.trans
      (restrict_word M shape (rawSweep M V setup sweep X Y c time)).symm)

end
end SyntacticCwF.Hammock.HorizontalDeletion
