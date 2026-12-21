import SyntacticCwFHammockMovingRoofComparisons

namespace SyntacticCwF.Hammock.MovingPairCancellation

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open HorizontalReplacement (strongBackwards)

universe u
noncomputable section

variable {J C : SortCategory.{u,u}} (K : Marking J) (M V : Marking C)
  (F G : Functor J C) (move : Transformation F G)
  (first : ∀ {X Y} (f : J.Hom X Y), K.weak f → M.weak (F.map f))
  (next : ∀ {X Y} (f : J.Hom X Y), K.weak f → M.weak (G.map f))
  (keep : ∀ {X Y} (f : C.Hom X Y), V.weak f → M.weak f)
  (strong : ∀ X, V.weak (move.component X))

section Columns
variable {n : Nat} (input : Column K n)

private abbrev start := Column.mapColumn M F first input
private abbrev finish := Column.mapColumn M G next input
private abbrev cross (X : J.Obj) := keep (move.component X) (strong X)

/-- Insert the indicated forward and backward copies of one column map. -/
def pairWord {n : Nat} {a b : Column M n} (arrow : Column.Hom a b)
    (marked : (Column.marking M n).weak arrow) : Word (Column.marking M n) a a :=
  Word.cons (M := Column.marking M n) (X := a) (Y := b) (Z := a) .forward arrow
    (Word.cons (M := Column.marking M n) (X := b) (Y := a) (Z := a) .backward
      ⟨arrow, marked⟩ (Word.nil (M := Column.marking M n) a))

private theorem pairEq {n : Nat} {a b d : Column M n}
    (arrow : Column.Hom a b) (marked : (Column.marking M n).weak arrow)
    (other : Column.Hom a d) (otherMarked : (Column.marking M n).weak other)
    (vert : b = d) (horizontal : HEq arrow other) :
    pairWord M arrow marked = pairWord M other otherMarked := by
  cases vert
  cases horizontal
  rfl

private def actual : Column.Hom (start K M F first input) (finish K M G next input) :=
  ⟨fun i => move.component (input.diagram.obj i), fun arrow => move.natural (input.diagram.map arrow)⟩

abbrev pair : Word (Column.marking M n) (start K M F first input) (start K M F first input) :=
  pairWord M (actual K M F G move first next input) (fun i => cross M V F G move keep strong (input.diagram.obj i))

def timedPair (time : Nerve.OrdinalMap n 1) :
    Word (Column.marking M n) (start K M F first input) (start K M F first input) :=
  let entrance := TimedColumns.fromFirst K M F G move first next (cross M V F G move keep strong) time input
  pairWord M entrance (fun i => TimedColumns.fromFirst_component_cases
    K M F G move first next (cross M V F G move keep strong) time input i
    (fun {_} g => M.weak g) (M.identity _) (cross M V F G move keep strong _))

theorem pair_strong : strongBackwards M (V := V.weak) (pair K M V F G move first next keep strong input) :=
  ⟨fun i => strong (input.diagram.obj i), trivial⟩

theorem timedPair_strong (time : Nerve.OrdinalMap n 1) :
    strongBackwards M (V := V.weak) (timedPair K M V F G move first next keep strong input time) :=
  ⟨fun i => TimedColumns.fromFirst_component_cases K M F G move first next (cross M V F G move keep strong) time input i
    (fun {_} g => V.weak g) (V.identity _) (strong _), trivial⟩

theorem timedPair_zero : timedPair K M V F G move first next keep strong input (Nerve.constantTime n false) =
    pairWord M (Column.identity (start K M F first input)) ((Column.marking M n).identity _) := by
  refine pairEq M _ _ _ _ ?_ ?_
  · exact Column.ext (Nerve.homotopy_zero move input.diagram)
  · exact TimedColumns.zero_fromFirst K M F G move first next (cross M V F G move keep strong) input

theorem timedPair_one : timedPair K M V F G move first next keep strong input (Nerve.constantTime n true) =
    pair K M V F G move first next keep strong input := by
  refine pairEq M _ _ _ _ ?_ ?_
  · exact Column.ext (Nerve.homotopy_one move input.diagram)
  · exact TimedColumns.one_fromFirst K M F G move first next (cross M V F G move keep strong) input

private abbrev restriction {m n : Nat} (shape : Nerve.OrdinalMap m n)
    {A B : Column M n} (w : Word (Column.marking M n) A B) :=
  w.map (Column.marking M m) (Column.restrictFunctor M shape) (fun _ mark => Column.restrict_marked shape mark)

theorem pair_restrict {m : Nat} (shape : Nerve.OrdinalMap m n) :
    restriction M shape (pair K M V F G move first next keep strong input) =
      pair K M V F G move first next keep strong (input.restrict shape) := rfl

theorem timedPair_restrict {m : Nat} (shape : Nerve.OrdinalMap m n) (time : Nerve.OrdinalMap n 1) :
    restriction M shape (timedPair K M V F G move first next keep strong input time) =
      timedPair K M V F G move first next keep strong (input.restrict shape) (shape.comp time) := rfl

end Columns

variable (X Y : C.Obj)

private abbrev Context (n : Nat) := MovingRoofComparisons.Context V F F K M first first X Y n
abbrev contexts := MovingRoofComparisons.contexts V F F K M first first X Y
private abbrev frame := @MovingRoofComparisons.framedWord J C V F F K M first first X Y

private def rendered {n : Nat} (c : Context K M V F first X Y n)
    (w : Word (Column.marking M n) (start K M F first c.core) (start K M F first c.core))
    (marked : strongBackwards M (V := V.weak) w) :
    (HorizontalReplacement.horizontalSubcomplex M V X Y).domain.grade n :=
  ⟨Word.reduce (frame K M V F first X Y c w), HorizontalReplacement.reduce_strong M V _
    (MovingRoofComparisons.framedStrong V F F K M first first X Y c marked)⟩

private theorem rendered_restrict {m n : Nat} (shape : Nerve.OrdinalMap m n)
    (c : Context K M V F first X Y n)
    (w : Word (Column.marking M n) (start K M F first c.core) (start K M F first c.core)) :
    Word.reduce (frame K M V F first X Y ((contexts K M V F first X Y).restrict shape c) (restriction M shape w)) =
    (mappingSpace M X Y).restrict shape (Word.reduce (frame K M V F first X Y c w)) :=
  ((congrArg Word.reduce (MovingRoofComparisons.framed_restrict V F F K M first first X Y shape c w)).symm.trans
    (restrict_word M shape (frame K M V F first X Y c w)).symm)

/-- Render the framed empty block. -/
def absent : Simplicial.Map (contexts K M V F first X Y)
    (HorizontalReplacement.horizontalSubcomplex M V X Y).domain where
  apply c := rendered K M V F first X Y c (.nil _) trivial
  natural shape c := Subtype.ext (rendered_restrict K M V F first X Y shape c (.nil _))

/-- Render the same frame containing the two opposite copies of the
    actual moving strong arrow. -/
def inserted : Simplicial.Map (contexts K M V F first X Y)
    (HorizontalReplacement.horizontalSubcomplex M V X Y).domain where
  apply c := rendered K M V F first X Y c (pair K M V F G move first next keep strong c.core)
    (pair_strong K M V F G move first next keep strong c.core)
  natural shape c := Subtype.ext (rendered_restrict K M V F first X Y shape c
    (pair K M V F G move first next keep strong c.core))

private theorem dropIdentities {n : Nat} (c : Context K M V F first X Y n) :
    Word.reduce (frame K M V F first X Y c
      (pairWord M (Column.identity (start K M F first c.core)) ((Column.marking M n).identity _))) =
    Word.reduce (frame K M V F first X Y c (.nil _)) :=
  Word.reduce_eq_of_steps (.more ((Word.Step.drop .forward _).append_left c.preceding)
    (.single ((Word.Step.drop .backward _).append_left c.preceding)))

/-- Two opposite copies of a moving strong column cancel by a
    simplicial homotopy inside the strong-horizontal subcomplex.
    The exterior frame and every ordinal restriction are literal. -/
def cancellation : Simplicial.Homotopy (absent K M V F first X Y)
    (inserted K M V F G move first next keep strong X Y) where
  value c time := rendered K M V F first X Y c (timedPair K M V F G move first next keep strong c.core time)
    (timedPair_strong K M V F G move first next keep strong c.core time)
  zero c := Subtype.ext ((congrArg (fun w => Word.reduce (frame K M V F first X Y c w))
      (timedPair_zero K M V F G move first next keep strong c.core)).trans
    (dropIdentities K M V F first X Y c))
  one c := Subtype.ext (congrArg (fun w => Word.reduce (frame K M V F first X Y c w))
    (timedPair_one K M V F G move first next keep strong c.core))
  natural shape c time := Subtype.ext ((congrArg (fun w => Word.reduce (frame K M V F first X Y
      ((contexts K M V F first X Y).restrict shape c) w))
      (timedPair_restrict K M V F G move first next keep strong c.core shape time).symm).trans
    (rendered_restrict K M V F first X Y shape c (timedPair K M V F G move first next keep strong c.core time)))

end
end SyntacticCwF.Hammock.MovingPairCancellation
