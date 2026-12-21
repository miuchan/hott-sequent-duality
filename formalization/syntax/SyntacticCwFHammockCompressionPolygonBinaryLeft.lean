import SyntacticCwFHammockCompressionPolygonSideReads
import SyntacticCwFHammockMovingBinaryCompression

namespace SyntacticCwF.Hammock.CompressionPolygonBinaryLeft

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open RoofNerves
open OperationalHypercovers (Cocycle HypercoverSystem)
open NatCubical.Glue.Sections.SignatureHypercoverSpanComposition (compose)
open MovingSixColumns (marks node Position part)
open TripleCompressionPolygon (stages)
open CompressionPolygonSideReads (data leftSide keepsPhase col timed_slot leftCompressed leftCenter idle2)

universe u
noncomputable section

variable {C J : SortCategory.{u,u}} (V M : Marking C) (K : Marking J)
  (covers : HypercoverSystem (D := C) V.weak) {A B D E : Functor J C}
private abbrev Selected := @(marks (J := J) V).weak
variable (a : Cocycle (Selected V) A B) (b : Cocycle (Selected V) B D) (c : Cocycle (Selected V) D E)
  (keep : ∀ {X Y} (f : C.Hom X Y), V.weak f → M.weak f)
  (keepsRow : ∀ (i : stages.{u}.Obj) (s : Position) {X Y}, (f : J.Hom X Y) → K.weak f →
    M.weak ((node V s ((data V covers a b c).obj i)).map f))
  (beforeMarked : ∀ {X Y} (f : J.Hom X Y), K.weak f → M.weak (A.map f))
  (afterMarked : ∀ {X Y} (f : J.Hom X Y), K.weak f → M.weak (E.map f))

private abbrev composed := compose (DiagramHypercovers.system V.weak covers) a b

include keepsRow beforeMarked afterMarked in
/-- The original marked rows, read at the already-composed first
    roof and the remaining third roof, feed the independent sweep. -/
theorem chosenMarks : MovingBinaryCompression.Keeps V M K covers (composed V covers a b) c where
  firstApex := keepsRow ⟨.collapsed12⟩ .first
  nextApex := keepsRow ⟨.fullLeft⟩ .third
  joint := keepsRow ⟨.fullLeft⟩ .first
  middle := keepsRow ⟨.collapsed12⟩ .secondSeam
  leftEnd := beforeMarked
  rightEnd := afterMarked

variable {n : Nat} (input : Column K n) (time : Nerve.OrdinalMap n 1)
private abbrev phase := Nerve.restrict leftSide time
private abbrev cell := input.diagram
private abbrev columnAt := col V covers a b c M K keep keepsRow input (phase time)
private abbrev sourceMark := chosenMarks V M K covers a b c keepsRow beforeMarked afterMarked

private theorem first_column : columnAt V M K covers a b c keep keepsRow input time .first =
    MovingBinaryCompression.firstColumn V M K covers (composed V covers a b) c keep
      (sourceMark V M K covers a b c keepsRow beforeMarked afterMarked) input time :=
  Column.ext (timed_slot V covers a b c (i := .fullLeft) (j := .collapsed12) rfl .first (cell K input) time)

private theorem middle_column : columnAt V M K covers a b c keep keepsRow input time .secondSeam =
    MovingBinaryCompression.middleColumn V M K covers (composed V covers a b) c keep
      (sourceMark V M K covers a b c keepsRow beforeMarked afterMarked) input time :=
  Column.ext (timed_slot V covers a b c (i := .fullLeft) (j := .collapsed12) rfl .secondSeam (cell K input) time)

private theorem tip_column : columnAt V M K covers a b c keep keepsRow input time .third =
    MovingBinaryCompression.tip V M K covers (composed V covers a b) c
      (sourceMark V M K covers a b c keepsRow beforeMarked afterMarked) input := by
  refine Column.ext ((timed_slot V covers a b c (i := .fullLeft) (j := .collapsed12) rfl .third (cell K input) time).trans ?_)
  exact Nerve.transformationHomotopy_fixed (Nerve.identity J) c.apex
    (DiagramEvaluationTwoPhases.transition (part V (data V covers a b c) .third) leftSide) rfl rfl
    (fun _ => HEq.rfl) input.diagram time

private theorem two (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨i, bound⟩
  by_cases zero : i = 0
  · exact Or.inl (Fin.ext zero)
  · exact Or.inr (Fin.ext (show i = 1 by omega))

private theorem dependent {I : Sort _} {T : I → Sort _} (f : (i : I) → T i) {i j : I} (same : i = j) : HEq (f i) (f j) := by
  cases same
  rfl

private abbrev leftLeg := (CompressionPolygonSideReads.before V covers a b c M K keep keepsRow input beforeMarked (phase time)).val
private abbrev backLeg := (idle2 V covers a b c M K keep keepsRow input (phase time)).val
private abbrev exitLeg := CompressionPolygonSideReads.after V covers a b c M K keep keepsRow input afterMarked (phase time)

private theorem left_read : HEq (leftLeg V M K covers a b c keep keepsRow beforeMarked input time)
    (MovingBinaryCompression.left V M K covers (composed V covers a b) c keep
      (sourceMark V M K covers a b c keepsRow beforeMarked afterMarked) input time) := by
  apply Column.hom_heq (first_column V M K covers a b c keep keepsRow beforeMarked afterMarked input time) rfl
  intro i
  have read (j : Fin 2) (t : time.value i = j) :=
    dependent (fun j => ((data V covers a b c).obj (leftSide.obj j)).before.component (input.diagram.obj i)) t
  rcases two (time.value i) with atZero | atOne
  · exact (read 0 atZero).trans (MovingBinaryCompression.left_zero V M K covers (composed V covers a b) c keep
      (sourceMark V M K covers a b c keepsRow beforeMarked afterMarked) input time i atZero).symm
  · exact (read 1 atOne).trans (MovingBinaryCompression.left_one V M K covers (composed V covers a b) c keep
      (sourceMark V M K covers a b c keepsRow beforeMarked afterMarked) input time i atOne).symm

private theorem back_read : HEq (backLeg V M K covers a b c keep keepsRow input time)
    (MovingBinaryCompression.back V M K covers (composed V covers a b) c keep
      (sourceMark V M K covers a b c keepsRow beforeMarked afterMarked) input time) := by
  apply Column.hom_heq (tip_column V M K covers a b c keep keepsRow beforeMarked afterMarked input time)
    (middle_column V M K covers a b c keep keepsRow beforeMarked afterMarked input time)
  intro i
  have read (j : Fin 2) (t : time.value i = j) :=
    dependent (fun j => ((data V covers a b c).obj (leftSide.obj j)).last.component (input.diagram.obj i)) t
  rcases two (time.value i) with atZero | atOne
  · exact (read 0 atZero).trans (MovingBinaryCompression.back_zero V M K covers (composed V covers a b) c keep
      (sourceMark V M K covers a b c keepsRow beforeMarked afterMarked) input time i atZero).symm
  · exact (read 1 atOne).trans (MovingBinaryCompression.back_one V M K covers (composed V covers a b) c keep
      (sourceMark V M K covers a b c keepsRow beforeMarked afterMarked) input time i atOne).symm

private theorem exit_read : HEq (exitLeg V M K covers a b c keep keepsRow afterMarked input time)
    (MovingBinaryCompression.exit V M K covers (composed V covers a b) c
      (sourceMark V M K covers a b c keepsRow beforeMarked afterMarked) input) := by
  apply Column.hom_heq (tip_column V M K covers a b c keep keepsRow beforeMarked afterMarked input time) rfl
  intro i
  have read (j : Fin 2) (t : time.value i = j) :=
    dependent (fun j => ((data V covers a b c).obj (leftSide.obj j)).after.component (input.diagram.obj i)) t
  rcases two (time.value i) with atZero | atOne
  · exact read 0 atZero
  · exact read 1 atOne

/-- After the literal backward identity deletion and forward fusion,
    the entire left polygon side is the independently constructed
    two-roof binary sweep as a raw word. This includes all four
    horizontal arrows and all five complete moving columns. -/
theorem compressed_word :
    leftCompressed V covers a b c M K keep keepsRow input time beforeMarked afterMarked =
      MovingBinaryCompression.word V M K covers (composed V covers a b) c keep
        (sourceMark V M K covers a b c keepsRow beforeMarked afterMarked) input time :=
  MovingBinaryCompression.four_eq M _ _ _ _ _ _ _ _
    (first_column V M K covers a b c keep keepsRow beforeMarked afterMarked input time)
    (middle_column V M K covers a b c keep keepsRow beforeMarked afterMarked input time)
    (tip_column V M K covers a b c keep keepsRow beforeMarked afterMarked input time)
    (left_read V M K covers a b c keep keepsRow beforeMarked afterMarked input time)
    (CompressionPolygonSideReads.left_center_binary V covers a b c M K keep keepsRow input time)
    (back_read V M K covers a b c keep keepsRow beforeMarked afterMarked input time)
    (exit_read V M K covers a b c keep keepsRow beforeMarked afterMarked input time)

/-- The original six-column left side and the independent binary
    compression have exactly the same reduced word at every degree
    and time. -/
theorem reduced_word : Word.reduce
    (MovingSixColumns.word V M K (data V covers a b c) keep (keepsPhase V covers a b c) keepsRow
      beforeMarked afterMarked input (phase time)) =
      Word.reduce (MovingBinaryCompression.word V M K covers (composed V covers a b) c keep
        (sourceMark V M K covers a b c keepsRow beforeMarked afterMarked) input time) :=
  (CompressionPolygonSideReads.left_reduces V covers a b c M K keep keepsRow input time beforeMarked afterMarked).trans
    (congrArg Word.reduce (compressed_word V M K covers a b c keep keepsRow beforeMarked afterMarked input time))

end
end SyntacticCwF.Hammock.CompressionPolygonBinaryLeft
