import SyntacticCwFHammockFramedRoofTriangles
import SyntacticCwFHammockDiagramEvaluationTwoPhases

namespace SyntacticCwF.Hammock.FramedRoofNerveEdge

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureBisimplicialSkeletalAttachment (representable)
open FramedRoofNerve (fromRefinement)

universe u
noncomputable section

variable {C J : SortCategory.{u,u}} (V M : Marking C) (K : Marking J) (A E : Functor J C)
  (keep : ∀ {X Y} (f : C.Hom X Y), V.weak f → M.weak f)
  (cancel : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z), M.weak g → M.weak (C.thenDo f g) → M.weak f)
  (markA : ∀ {X Y} (f : J.Hom X Y), K.weak f → M.weak (A.map f))
  (markE : ∀ {X Y} (f : J.Hom X Y), K.weak f → M.weak (E.map f))
  (first next : MovingRoofComparisons.Family V A E) (compare : MovingRoofComparisons.Refinement V A E first next)

private theorem two (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨i, bound⟩
  by_cases zero : i = 0
  · exact Or.inl (Fin.ext zero)
  · exact Or.inr (Fin.ext (show i = 1 by omega))

private theorem componentRead {I : Sort _} {T : I → Sort _} (f : (i : I) → T i) {i j : I} (same : i = j) : HEq (f i) (f j) := by
  cases same
  rfl

private theorem appendPoint {X X' Y Z : C.Obj} (same : X = X') {f : C.Hom X Y} {g : C.Hom X' Y}
    (maps : HEq f g) (tail : C.Hom Y Z) : HEq (C.thenDo f tail) (C.thenDo g tail) := by
  cases same
  cases maps
  rfl

private abbrev firstKeep {i j : J.Obj} (f : J.Hom i j) (h : K.weak f) :=
  MovingRoofComparisons.apexMarked V A E K M keep cancel markA first f h
private abbrev nextKeep {i j : J.Obj} (f : J.Hom i j) (h : K.weak f) :=
  MovingRoofComparisons.apexMarked V A E K M keep cancel markA next f h
include keep cancel in
private theorem crossing (i : J.Obj) : M.weak (compare.move.component i) :=
  cancel _ _ (keep _ (next.strong i)) ((compare.cover i).symm ▸ keep _ (first.strong i))

private abbrev side := FramedRoofTriangles.side (fromRefinement V A E compare)

variable {n : Nat} (input : Column K n) (time : Nerve.OrdinalMap n 1)
private abbrev phase := Nerve.restrict (side V A E first next compare) time
private abbrev timed := TimedColumns.column K M first.apex next.apex compare.move
  (firstKeep V M K A E keep cancel markA first) (nextKeep V M K A E keep cancel markA next)
  (crossing V M A E keep cancel first next compare) time input
private abbrev toNext := TimedColumns.toLast K M first.apex next.apex compare.move
  (firstKeep V M K A E keep cancel markA first) (nextKeep V M K A E keep cancel markA next)
  (crossing V M A E keep cancel first next compare) time input

private theorem moving_column : FramedRoofNerve.column V M K A E keep cancel markA input (phase V A E first next compare time) =
    timed V M K A E keep cancel markA first next compare input time :=
  Column.ext (DiagramEvaluationTwoPhases.reads (FramedRoofNerve.apex V A E) (side V A E first next compare) input.diagram time)

private theorem followed_zero {T : Column M n} (f : Column.Hom (Column.mapColumn M next.apex
    (nextKeep V M K A E keep cancel markA next) input) T) (i : Fin (n+1)) (atZero : time.value i = 0) :
    HEq ((Column.thenDo (toNext V M K A E keep cancel markA first next compare input time) f).component i)
      (C.thenDo (compare.move.component (input.diagram.obj i)) (f.component i)) := by
  have source : (timed V M K A E keep cancel markA first next compare input time).diagram.obj i = first.apex.obj (input.diagram.obj i) :=
    congrArg (fun k : Fin 2 => if (if k.val = 0 then false else true) then next.apex.obj (input.diagram.obj i)
      else first.apex.obj (input.diagram.obj i)) atZero
  exact appendPoint (f := (toNext V M K A E keep cancel markA first next compare input time).component i)
    (g := compare.move.component (input.diagram.obj i)) source
    (TimedColumns.toLast_zero K M first.apex next.apex compare.move
      (firstKeep V M K A E keep cancel markA first) (nextKeep V M K A E keep cancel markA next)
      (crossing V M A E keep cancel first next compare) time input i atZero) (f.component i)

private theorem followed_one {T : Column M n} (f : Column.Hom (Column.mapColumn M next.apex
    (nextKeep V M K A E keep cancel markA next) input) T) (i : Fin (n+1)) (atOne : time.value i = 1) :
    HEq ((Column.thenDo (toNext V M K A E keep cancel markA first next compare input time) f).component i) (f.component i) := by
  have source : (timed V M K A E keep cancel markA first next compare input time).diagram.obj i = next.apex.obj (input.diagram.obj i) :=
    congrArg (fun k : Fin 2 => if (if k.val = 0 then false else true) then next.apex.obj (input.diagram.obj i)
      else first.apex.obj (input.diagram.obj i)) atOne
  have reads := appendPoint (f := (toNext V M K A E keep cancel markA first next compare input time).component i)
    (g := C.id (next.apex.obj (input.diagram.obj i))) source
    (TimedColumns.toLast_one K M first.apex next.apex compare.move
      (firstKeep V M K A E keep cancel markA first) (nextKeep V M K A E keep cancel markA next)
      (crossing V M A E keep cancel first next compare) time input i atOne) (f.component i)
  exact reads.trans (heq_of_eq (C.id_then _))

private theorem cover_agrees : HEq
    (FramedRoofNerve.cover V M K A E keep cancel markA input (phase V A E first next compare time))
    (Column.thenDo (toNext V M K A E keep cancel markA first next compare input time)
      (MovingRoofComparisons.coverColumn V A E K M keep cancel markA input next)) := by
  apply Column.hom_heq (moving_column V M K A E keep cancel markA first next compare input time) rfl
  intro i
  have read (j : Fin 2) (same : time.value i = j) :=
    componentRead (fun j => ((side V A E first next compare).obj j).left.component (input.diagram.obj i)) same
  rcases two (time.value i) with atZero | atOne
  · exact (read 0 atZero).trans ((followed_zero V M K A E keep cancel markA first next compare input time
      (MovingRoofComparisons.coverColumn V A E K M keep cancel markA input next) i atZero).trans
        (heq_of_eq (compare.cover (input.diagram.obj i)))).symm
  · exact (read 1 atOne).trans (followed_one V M K A E keep cancel markA first next compare input time
      (MovingRoofComparisons.coverColumn V A E K M keep cancel markA input next) i atOne).symm

private theorem exit_agrees : HEq
    (FramedRoofNerve.exit V M K A E keep cancel markA markE input (phase V A E first next compare time))
    (Column.thenDo (toNext V M K A E keep cancel markA first next compare input time)
      (MovingRoofComparisons.exitColumn V A E K M keep cancel markA markE input next)) := by
  apply Column.hom_heq (moving_column V M K A E keep cancel markA first next compare input time) rfl
  intro i
  have read (j : Fin 2) (same : time.value i = j) :=
    componentRead (fun j => ((side V A E first next compare).obj j).right.component (input.diagram.obj i)) same
  rcases two (time.value i) with atZero | atOne
  · exact (read 0 atZero).trans ((followed_zero V M K A E keep cancel markA first next compare input time
      (MovingRoofComparisons.exitColumn V A E K M keep cancel markA markE input next) i atZero).trans
        (heq_of_eq (compare.exit (input.diagram.obj i)))).symm
  · exact (read 1 atOne).trans (followed_one V M K A E keep cancel markA first next compare input time
      (MovingRoofComparisons.exitColumn V A E K M keep cancel markA markE input next) i atOne).symm

private theorem wordEq {X P P' Y : Column M n}
    (f : Edge (Column.marking M n) .backward X P) (g : Column.Hom P Y)
    (f' : Edge (Column.marking M n) .backward X P') (g' : Column.Hom P' Y)
    (same : P = P') (left : HEq f.val f'.val) (right : HEq g g') :
    Word.cons (M := Column.marking M n) .backward f (.cons .forward g (Word.nil (M := Column.marking M n) Y)) =
      Word.cons (M := Column.marking M n) .backward f' (.cons .forward g' (Word.nil (M := Column.marking M n) Y)) := by
  cases same
  have firstEq : f = f' := Subtype.ext (eq_of_heq left)
  cases firstEq
  cases right
  rfl

/-- Rendering a phase edge of the framed roof nerve gives exactly
    the older refinement sweep as a raw word, in every mixed row. -/
theorem word_agrees : FramedRoofNerve.word V M K A E keep cancel markA markE input (phase V A E first next compare time) =
    MovingRoofComparisons.timedWord V A E K M keep cancel markA markE first next compare input time :=
  wordEq M _ _ _ _ (moving_column V M K A E keep cancel markA first next compare input time)
    (cover_agrees V M K A E keep cancel markA first next compare input time)
    (exit_agrees V M K A E keep cancel markA markE first next compare input time)

variable (X Y : C.Obj)
private abbrev F := MovingRoofComparisons.contexts V A E K M markA markE X Y

/-- Interpret the previous ordinary simplicial homotopy on the whole
    product with its actual interval. -/
def timedEdge : Simplicial.Map (simplicialProduct (F V M K A E markA markE X Y) (representable 1))
    (HorizontalReplacement.horizontalSubcomplex M V X Y).domain where
  apply x := (MovingRoofComparisons.framedComparison V A E K M keep cancel markA markE first next compare X Y).value x.1 x.2.down
  natural shape x := (MovingRoofComparisons.framedComparison V A E K M keep cancel markA markE first next compare X Y).natural shape x.1 x.2.down

/-- The phase edge of the framed roof nerve agrees strictly with the
    already used framed refinement homotopy. -/
theorem framed_agrees : FramedRoofTriangles.render (FramedRoofNerve.framed V M K A E keep cancel markA markE X Y)
    (side V A E first next compare) = timedEdge V M K A E keep cancel markA markE first next compare X Y := by
  apply Simplicial.Map.ext
  intro n x
  exact Subtype.ext (congrArg (fun w => Word.reduce (MovingRoofComparisons.framedWord V A E K M markA markE X Y x.1 w))
    (word_agrees V M K A E keep cancel markA markE first next compare x.1.core x.2.down))

end
end SyntacticCwF.Hammock.FramedRoofNerveEdge
