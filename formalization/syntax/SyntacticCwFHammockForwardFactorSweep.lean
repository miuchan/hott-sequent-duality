import SyntacticCwFHammockTimedColumns
import SyntacticCwFHammockMovingRoofs
import CubicalSignatureNativeFixedSpanMovingRoofReplacement

namespace SyntacticCwF.Hammock.ForwardFactorSweep

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation)
open RoofNerves
open NatCubical.SimpleFunctions (ReductionPath)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (V W : Marking C)

private abbrev Arrows := UnrestrictedArrowSquares.category W

/-- Square moves carry original marks on both vertical sides. The
    horizontal arrow may belong to a larger class. -/
def squares : Marking (Arrows W) where
  weak s := V.weak s.source ∧ V.weak s.target
  identity f := ⟨V.identity f.source, V.identity f.target⟩
  compose a b := ⟨V.compose a.1 b.1, V.compose a.2 b.2⟩

variable (F : MovingRoofs.Replacement V W)
  (keeps : ∀ {a b : (Arrows W).Obj} (q : (Arrows W).Hom a b), (squares V W).weak q → V.weak (F.selected.map q))
  {n : Nat} (input : Column (squares V W) n)

abbrev source := Column.mapColumn (M := squares V W) V (UnrestrictedArrowSquares.source W) (fun _ good => good.1) input
abbrev target := Column.mapColumn (M := squares V W) V (UnrestrictedArrowSquares.target W) (fun _ good => good.2) input
abbrev selected := Column.mapColumn V F.selected keeps input

private def depict {G H : RoofLocalization.Functor (Arrows W) C}
    {first : ∀ {a b} (f : (Arrows W).Hom a b), (squares V W).weak f → V.weak (G.map f)}
    {next : ∀ {a b} (f : (Arrows W).Hom a b), (squares V W).weak f → V.weak (H.map f)}
    (move : Transformation G H) :
    Column.Hom (Column.mapColumn V G first input) (Column.mapColumn V H next input) :=
  ⟨fun i => move.component (input.diagram.obj i), fun f => move.natural (input.diagram.map f)⟩

abbrev arrow : Column.Hom (source V W input) (target V W input) :=
  depict V W input (first := fun _ good => good.1) (next := fun _ good => good.2) (UnrestrictedArrowSquares.arrow W)

abbrev graph : Column.Hom (source V W input) (selected V W F keeps input) :=
  depict V W input (first := fun _ good => good.1) (next := keeps) F.graph

abbrev exit : Column.Hom (selected V W F keeps input) (source V W input) :=
  depict V W input (first := keeps) (next := fun _ good => good.1) F.exit

abbrev cover : Column.Hom (selected V W F keeps input) (target V W input) :=
  depict V W input (first := keeps) (next := fun _ good => good.2) F.cover

private abbrev timed (time : Nerve.OrdinalMap n 1) :=
  TimedColumns.column (squares V W) V F.selected (UnrestrictedArrowSquares.source W)
    F.exit keeps (fun _ good => good.1) F.exitMarked time input

private abbrev move (time : Nerve.OrdinalMap n 1) :=
  TimedColumns.fromFirst (squares V W) V F.selected (UnrestrictedArrowSquares.source W)
    F.exit keeps (fun _ good => good.1) F.exitMarked time input

private theorem moveMarked (time : Nerve.OrdinalMap n 1) : (Column.marking V n).weak (move V W F keeps input time) :=
  fun i => TimedColumns.fromFirst_component_cases (squares V W) V F.selected (UnrestrictedArrowSquares.source W)
    F.exit keeps (fun _ good => good.1) F.exitMarked time input i (fun m => V.weak m)
    (V.identity _) (F.exitMarked _)

private def padded {middle : Column V n}
    (z : Column.Hom (selected V W F keeps input) middle) (mark : (Column.marking V n).weak z) :
    Word (Column.marking V n) (source V W input) (target V W input) :=
  .cons .forward (graph V W F keeps input) (.cons .forward z
    (.cons .backward ⟨z, mark⟩ (.cons .forward (cover V W F keeps input) (.nil _))))

/-- Replace a moving forward edge using time along the marked return
    projection. The graph enters only horizontally. -/
def atTime (time : Nerve.OrdinalMap n 1) : Word (Column.marking V n) (source V W input) (target V W input) :=
  padded V W F keeps input (move V W F keeps input time) (moveMarked V W F keeps input time)

theorem atTime_restrict {m : Nat} (time : Nerve.OrdinalMap n 1) (shape : Nerve.OrdinalMap m n) :
    (atTime V W F keeps input time).map (Column.marking V m) (Column.restrictFunctor V shape)
      (fun _ mark => Column.restrict_marked shape mark) =
    atTime V W F keeps (input.restrict shape) (shape.comp time) := rfl

private theorem padded_congr {P Q : Column V n} (objects : P = Q)
    {p : Column.Hom (selected V W F keeps input) P} {q : Column.Hom (selected V W F keeps input) Q}
    (markedP : (Column.marking V n).weak p) (markedQ : (Column.marking V n).weak q)
    (arrows : HEq p q) : padded V W F keeps input p markedP = padded V W F keeps input q markedQ := by
  cases objects
  cases eq_of_heq arrows
  rfl

abbrev original : Word (Column.marking V n) (source V W input) (target V W input) :=
  .cons .forward (arrow V W input) (.nil _)

/-- Both horizontal legs at the final time are originally marked. -/
def roof : Word (Column.marking V n) (source V W input) (target V W input) :=
  .cons .backward ⟨exit V W F keeps input, fun i => F.exitMarked (input.diagram.obj i)⟩
    (.cons .forward (cover V W F keeps input) (.nil _))

theorem roof_forward_marked : (Column.marking V n).weak (cover V W F keeps input) :=
  fun i => F.coverMarked (input.diagram.obj i)

/-- At time zero the two inserted identity columns disappear and the
    original graph followed by the selected cover is exactly the old
    forward arrow, row by row. -/
theorem zero :
    Word.reduce (atTime V W F keeps input (Nerve.constantTime n false)) =
      Word.reduce (original V W input) := by
  have timedEq : timed V W F keeps input (Nerve.constantTime n false) = selected V W F keeps input :=
    Column.ext (Nerve.homotopy_zero F.exit input.diagram)
  have reads := padded_congr V W F keeps input timedEq (moveMarked V W F keeps input _)
    ((Column.marking V n).identity (selected V W F keeps input))
    (TimedColumns.zero_fromFirst (squares V W) V F.selected (UnrestrictedArrowSquares.source W) F.exit keeps (fun _ good => good.1) F.exitMarked input)
  have graph_cover : Column.thenDo (graph V W F keeps input) (cover V W F keeps input) = arrow V W input :=
    Column.hom_ext fun i => F.graph_cover (input.diagram.obj i)
  rw [atTime, reads]
  let g : Edge (Column.marking V n) .forward (source V W input) (selected V W F keeps input) := graph V W F keeps input
  let c : Edge (Column.marking V n) .forward (selected V W F keeps input) (target V W input) := cover V W F keeps input
  exact (Word.reduce_eq_of_steps (.single (.inside g (.drop .forward _)))).trans
    ((Word.reduce_eq_of_steps (.single (.inside g (.drop .backward _)))).trans
      ((Word.reduce_eq_of_steps (.single (.fuse g c _))).trans
        (congrArg Word.reduce (congrArg (fun f => Word.cons .forward f (.nil _)) graph_cover))))

/-- At time one the graph followed by the marked return is exactly the
    original source identity, leaving the actual two-legged roof. -/
theorem one :
    Word.reduce (atTime V W F keeps input (Nerve.constantTime n true)) =
      Word.reduce (roof V W F keeps input) := by
  have timedEq : timed V W F keeps input (Nerve.constantTime n true) = source V W input :=
    Column.ext (Nerve.homotopy_one F.exit input.diagram)
  have reads := padded_congr V W F keeps input timedEq (moveMarked V W F keeps input _)
    (fun i => F.exitMarked (input.diagram.obj i))
    (TimedColumns.one_fromFirst (squares V W) V F.selected (UnrestrictedArrowSquares.source W) F.exit keeps (fun _ good => good.1) F.exitMarked input)
  have graph_exit : Column.thenDo (graph V W F keeps input) (exit V W F keeps input) =
      Column.identity (source V W input) :=
    Column.hom_ext fun i => F.graph_exit (input.diagram.obj i)
  rw [atTime, reads]
  let g : Edge (Column.marking V n) .forward (source V W input) (selected V W F keeps input) := graph V W F keeps input
  let e : Edge (Column.marking V n) .forward (selected V W F keeps input) (source V W input) := exit V W F keeps input
  exact (Word.reduce_eq_of_steps (.single (.fuse g e _))).trans
    ((congrArg Word.reduce (congrArg (fun f => Word.cons .forward f (roof V W F keeps input)) graph_exit)).trans
      (Word.reduce_eq_of_steps (.single (.drop .forward _))))

end
end SyntacticCwF.Hammock.ForwardFactorSweep

namespace NatCubical.Glue.Sections.SignatureNativeFixedSpanForwardFactorSweep

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model)
open SyntacticCwF.Hammock

universe u
noncomputable section

variable {K : Context.{u}} (ends : Bool → Model K)

private abbrev V := SignatureNativeFixedSpanHammockEntrance.originalMarks ends
private abbrev W := SignatureNativeFixedSpanMappingPaths.allWeak ends
private abbrev F := SignatureNativeFixedSpanMovingRoofReplacement.replacement ends

/-- The actual fixed-span mapping-path replacement preserves the
    original vertical marking on any strict moving forward square. -/
theorem keeps {a b} (move : (UnrestrictedArrowSquares.category (W ends)).Hom a b)
    (marked : (ForwardFactorSweep.squares (V ends) (W ends)).weak move) :
    (V ends).weak ((F ends).selected.map move) :=
  SignatureNativeFixedSpanMovingRoofReplacement.action_marked move marked.1 marked.2

/-- Forward arrows between fixed Reedy spans sweep to their two
    original marked legs using the actual moving mapping path. -/
abbrev atTime {n : Nat} (input : Column (ForwardFactorSweep.squares (V ends) (W ends)) n) :=
  ForwardFactorSweep.atTime (V ends) (W ends) (F ends) (keeps ends) input

end
end NatCubical.Glue.Sections.SignatureNativeFixedSpanForwardFactorSweep
