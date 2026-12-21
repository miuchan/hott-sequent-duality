import SyntacticCwFHammockMovingRoofComparisons

namespace SyntacticCwF.Hammock.MovingFourColumns

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open RoofNerves
open SignatureSimplicialRealization (Simplicial)

universe u
noncomputable section

variable {J C : SortCategory.{u,u}} (K : Marking J) (M : Marking C)
local infixr:70 " ≫ " => C.thenDo

/-- A moving column with explicit control of the original vertical
    marking. -/
structure Station where
  family : Functor J C
  keeps : ∀ {a b} (s : J.Hom a b), K.weak s → M.weak (family.map s)

variable {K M}

structure Shift (A B : Station K M) where
  move : Transformation A.family B.family
  marked : ∀ i, M.weak (move.component i)

def stationary (A : Station K M) : Shift A A where
  move := ⟨fun i => C.id (A.family.obj i), fun _ => (C.then_id _).trans (C.id_then _).symm⟩
  marked i := M.identity (A.family.obj i)

variable (L R : Station K M)

/-- A backward, forward, backward, forward block with fixed moving
    exterior diagrams, and actual original marks on both backwards. -/
structure Row where
  first : Station K M
  seam : Station K M
  last : Station K M
  enter : Transformation first.family L.family
  across : Transformation first.family seam.family
  guard : Transformation last.family seam.family
  leave : Transformation last.family R.family
  enterMarked : ∀ i, M.weak (enter.component i)
  guardMarked : ∀ i, M.weak (guard.component i)

structure Motion (old new : Row L R) where
  first : Shift old.first new.first
  seam : Shift old.seam new.seam
  last : Shift old.last new.last
  enter : ∀ i, first.move.component i ≫ new.enter.component i = old.enter.component i
  across : ∀ i, first.move.component i ≫ new.across.component i = old.across.component i ≫ seam.move.component i
  guard : ∀ i, last.move.component i ≫ new.guard.component i = old.guard.component i ≫ seam.move.component i
  leave : ∀ i, last.move.component i ≫ new.leave.component i = old.leave.component i

variable {L R} {old new : Row L R} (shift : Motion L R old new)
  {n : Nat} (input : Column K n)

abbrev view {n : Nat} (s : Station K M) (input : Column K n) : Column M n :=
  Column.mapColumn (M := K) M s.family s.keeps input

private def sectionHom {a b : Station K M} (t : Transformation a.family b.family) :
    Column.Hom (view a input) (view b input) :=
  ⟨fun i => t.component (input.diagram.obj i), fun f => t.natural (input.diagram.map f)⟩

private abbrev timedColumn {a b : Station K M} (shift : Shift a b) (time : Nerve.OrdinalMap n 1) :=
  TimedColumns.column K M a.family b.family shift.move a.keeps b.keeps shift.marked time input

private abbrev returnColumn {a b : Station K M} (shift : Shift a b) (time : Nerve.OrdinalMap n 1) :=
  TimedColumns.toLast K M a.family b.family shift.move a.keeps b.keeps shift.marked time input

private abbrev betweenColumn {a b c d : Station K M} (p : Shift a b) (q : Shift c d) (time : Nerve.OrdinalMap n 1)
    (before : Transformation a.family c.family) (after : Transformation b.family d.family)
    (square : ∀ i, p.move.component i ≫ after.component i = before.component i ≫ q.move.component i) :=
  TimedColumns.between K M a.family b.family p.move a.keeps b.keeps p.marked time
    c.family d.family q.move c.keeps d.keeps q.marked before after square input

private def assemble {A B P Q D : Column M n}
    (left : Column.Hom P A) (ml : (Column.marking M n).weak left)
    (through : Column.Hom P B)
    (back : Column.Hom Q B) (mb : (Column.marking M n).weak back)
    (right : Column.Hom Q D) :
    Word (Column.marking M n) A D :=
  .cons .backward ⟨left, ml⟩
    (.cons .forward through (.cons .backward ⟨back, mb⟩ (.cons .forward right (.nil _))))

/-- The original row at either endpoint of the chosen transition. -/
def read (row : Row L R) : Word (Column.marking M n) (view L input) (view R input) :=
  assemble (sectionHom input row.enter) (fun i => row.enterMarked (input.diagram.obj i))
    (sectionHom input row.across) (sectionHom input row.guard) (fun i => row.guardMarked (input.diagram.obj i))
    (sectionHom input row.leave)

/-- Interpolate a genuine marked replacement of four moving columns.
    Each cross-time vertical component is actually originally marked. -/
def timed (time : Nerve.OrdinalMap n 1) : Word (Column.marking M n) (view L input) (view R input) :=
  assemble (Column.thenDo (returnColumn input shift.first time) (sectionHom input new.enter))
    (fun i => M.compose
      (TimedColumns.toLast_marked K M _ _ shift.first.move _ _ shift.first.marked time input i)
      (new.enterMarked (input.diagram.obj i)))
    (betweenColumn input shift.first shift.seam time old.across new.across shift.across)
    (betweenColumn input shift.last shift.seam time old.guard new.guard shift.guard)
    (fun i => TimedColumns.between_marked K M _ _ shift.last.move _ _ shift.last.marked time
      _ _ shift.seam.move _ _ shift.seam.marked old.guard new.guard shift.guard M input
      old.guardMarked new.guardMarked i)
    (Column.thenDo (returnColumn input shift.last time) (sectionHom input new.leave))

theorem timed_restrict {m : Nat} (shape : Nerve.OrdinalMap m n) (time : Nerve.OrdinalMap n 1) :
    (timed shift input time).map (Column.marking M m) (Column.restrictFunctor M shape)
      (fun _ h => Column.restrict_marked shape h) =
    timed shift (input.restrict shape) (shape.comp time) := rfl

theorem read_restrict {m : Nat} (shape : Nerve.OrdinalMap m n) (row : Row L R) :
    (read input row).map (Column.marking M m) (Column.restrictFunctor M shape)
      (fun _ h => Column.restrict_marked shape h) = read (input.restrict shape) row := rfl

private theorem assemble_heq {A B P Q D B' P' Q' : Column M n} (p : P = P') (b : B = B') (q : Q = Q')
    {left : Column.Hom P A} {left' : Column.Hom P' A} (ml : (Column.marking M n).weak left)
    (ml' : (Column.marking M n).weak left')
    {across : Column.Hom P B} {across' : Column.Hom P' B'}
    {guard : Column.Hom Q B} {guard' : Column.Hom Q' B'}
    (mg : (Column.marking M n).weak guard) (mg' : (Column.marking M n).weak guard')
    {right : Column.Hom Q D} {right' : Column.Hom Q' D}
    (e₁ : HEq left left') (e₂ : HEq across across') (e₃ : HEq guard guard') (e₄ : HEq right right') :
    assemble left ml across guard mg right = assemble left' ml' across' guard' mg' right' := by
  cases p
  cases b
  cases q
  cases eq_of_heq e₁
  cases eq_of_heq e₂
  cases eq_of_heq e₃
  cases eq_of_heq e₄
  rfl

theorem zero : timed shift input (Nerve.constantTime n false) = read input old := by
  let clock := Nerve.constantTime n false
  have p : timedColumn input shift.first clock = view old.first input :=
    Column.ext (Nerve.homotopy_zero shift.first.move input.diagram)
  have b : timedColumn input shift.seam clock = view old.seam input :=
    Column.ext (Nerve.homotopy_zero shift.seam.move input.diagram)
  have q : timedColumn input shift.last clock = view old.last input :=
    Column.ext (Nerve.homotopy_zero shift.last.move input.diagram)
  apply assemble_heq p b q
  · exact Column.hom_heq p rfl (fun i => heq_of_eq (shift.enter (input.diagram.obj i)))
  · exact Column.hom_heq p b (fun _ => HEq.rfl)
  · exact Column.hom_heq q b (fun _ => HEq.rfl)
  · exact Column.hom_heq q rfl (fun i => heq_of_eq (shift.leave (input.diagram.obj i)))

theorem one : timed shift input (Nerve.constantTime n true) = read input new := by
  let clock := Nerve.constantTime n true
  have p : timedColumn input shift.first clock = view new.first input :=
    Column.ext (Nerve.homotopy_one shift.first.move input.diagram)
  have b : timedColumn input shift.seam clock = view new.seam input :=
    Column.ext (Nerve.homotopy_one shift.seam.move input.diagram)
  have q : timedColumn input shift.last clock = view new.last input :=
    Column.ext (Nerve.homotopy_one shift.last.move input.diagram)
  apply assemble_heq p b q
  · exact Column.hom_heq p rfl (fun _ => heq_of_eq (C.id_then _))
  · exact Column.hom_heq p b (fun _ => HEq.rfl)
  · exact Column.hom_heq q b (fun _ => HEq.rfl)
  · exact Column.hom_heq q rfl (fun _ => heq_of_eq (C.id_then _))

/-- Pad a two-leg composite by the literal identity of the right
    internal column, keeping all original forward arrow occurrences. -/
def padded (A B : Station K M)
    (left : Transformation A.family L.family) (ml : ∀ i, M.weak (left.component i))
    (across : Transformation A.family B.family) (right : Transformation B.family R.family) : Row L R where
  first := A
  seam := B
  last := B
  enter := left
  across := across
  guard := (stationary B).move
  leave := right
  enterMarked := ml
  guardMarked := (stationary B).marked

/-- A two-leg roof with the given actual moving apex and original
    marked denominator. -/
def roofWord (input : Column K n) {A : Station K M}
    (left : Transformation A.family L.family) (ml : ∀ i, M.weak (left.component i))
    (right : Transformation A.family R.family) : Word (Column.marking M n) (view L input) (view R input) :=
  .cons .backward ⟨sectionHom input left, fun i => ml (input.diagram.obj i)⟩
    (.cons .forward (sectionHom input right) (.nil _))

/-- The padded row trims exactly by deleting its backward unit and
    fusing its original forward neighbors. -/
theorem padded_reduce (input : Column K n) (A B : Station K M)
    (left : Transformation A.family L.family) (ml : ∀ i, M.weak (left.component i))
    (across : Transformation A.family B.family) (right : Transformation B.family R.family) :
    Word.reduce (read input (padded A B left ml across right)) =
      Word.reduce (roofWord input left ml (GuardedCarrierReflection.LocalizedEquivalence.compose across right)) := by
  let h : Edge (Column.marking M n) .backward (view L input) (view A input) :=
    ⟨sectionHom input left, fun i => ml (input.diagram.obj i)⟩
  let f : Edge (Column.marking M n) .forward (view A input) (view B input) := sectionHom input across
  let g : Edge (Column.marking M n) .forward (view B input) (view R input) := sectionHom input right
  exact Word.reduce_eq_of_steps (.more (.inside h (.inside f (.drop .backward (.cons .forward g (.nil _)))))
    (.single (.inside h (.fuse f g (.nil _)))))

/-- A stationary padding of a single original moving roof. -/
def doubled (A : Station K M)
    (left : Transformation A.family L.family) (ml : ∀ i, M.weak (left.component i))
    (right : Transformation A.family R.family) : Row L R :=
  padded A A left ml (stationary A).move right

theorem doubled_reduce (input : Column K n) (A : Station K M)
    (left : Transformation A.family L.family) (ml : ∀ i, M.weak (left.component i))
    (right : Transformation A.family R.family) :
    Word.reduce (read input (doubled A left ml right)) = Word.reduce (roofWord input left ml right) := by
  let h : Edge (Column.marking M n) .backward (view L input) (view A input) :=
    ⟨sectionHom input left, fun i => ml (input.diagram.obj i)⟩
  let f : Edge (Column.marking M n) .forward (view A input) (view R input) := sectionHom input right
  exact Word.reduce_eq_of_steps (.more (.inside h (.drop .forward _))
    (.single (.inside h (.drop .backward (.cons .forward f (.nil _))))))

section Framed

variable (X Y : C.Obj)

abbrev frames := MovingRoofComparisons.contexts M L.family R.family K M L.keeps R.keeps X Y

private abbrev framedWord (x : (frames (L := L) (R := R) X Y).grade n) :=
  MovingRoofComparisons.framedWord M L.family R.family K M L.keeps R.keeps X Y x

/-- The reduced endpoint in each original exterior context. -/
def framedRead (row : Row L R) : Simplicial.Map (frames (L := L) (R := R) X Y) (mappingSpace M X Y) where
  apply x := Word.reduce (framedWord X Y x (read x.core row))
  natural shape x :=
    (congrArg Word.reduce (MovingRoofComparisons.framed_restrict M L.family R.family K M L.keeps R.keeps X Y
      shape x (read x.core row))).symm.trans (restrict_word M shape _).symm

/-- A literal simplicial homotopy on arbitrary marked exterior
    contexts, with both originally chosen ladders as its endpoints. -/
def framedHomotopy :
    Simplicial.Homotopy (framedRead X Y old) (framedRead X Y new) where
  value x time := Word.reduce (framedWord X Y x (timed shift x.core time))
  zero x := congrArg (fun w => Word.reduce (framedWord X Y x w)) (zero shift x.core)
  one x := congrArg (fun w => Word.reduce (framedWord X Y x w)) (one shift x.core)
  natural shape x time :=
    ((congrArg (fun w => Word.reduce (framedWord X Y ((frames (L := L) (R := R) X Y).restrict shape x) w))
      (timed_restrict shift x.core shape time)).symm).trans
      ((congrArg Word.reduce (MovingRoofComparisons.framed_restrict M L.family R.family K M L.keeps R.keeps X Y
        shape x (timed shift x.core time))).symm.trans (restrict_word M shape _).symm)

/-- Read two local endpoints as the same normalized hammock in every
    original exterior frame. -/
theorem framedRead_congr (first next : Row L R)
    (same : ∀ {n} (input : Column K n), Word.reduce (read input first) = Word.reduce (read input next)) :
    framedRead X Y first = framedRead X Y next := by
  apply Simplicial.Map.ext
  intro n x
  let a := read x.core first
  let b := read x.core next
  have inner := (Word.reduce_append_left a x.following).symm.trans
    ((congrArg (fun r => Word.reduce (r.val.append x.following)) (same x.core)).trans
      (Word.reduce_append_left b x.following))
  exact (Word.reduce_append_right x.preceding _).symm.trans
    ((congrArg (fun r => Word.reduce (x.preceding.append r.val)) inner).trans
      (Word.reduce_append_right x.preceding _))

end Framed

end
end SyntacticCwF.Hammock.MovingFourColumns
