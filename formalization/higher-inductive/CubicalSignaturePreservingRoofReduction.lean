import CubicalSignatureGraphRoofPostcomparisonWide

namespace NatCubical.Glue.Sections.SignaturePreservingRoofReduction

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open SignatureLocalizedGraphSquares (Squares)
open SignatureNativePullbackDescent (restricted forget)

universe u v

variable {C : SortCategory.{u,v}} (mark good : ∀ {A B}, C.Hom A B → Prop)

/-- Keep both strict refinements from a common marked roof. -/
structure Span {X Y : C.Obj} (first next : Cocycle mark X Y) where
  middle : Cocycle mark X Y
  toFirst : Cocycle.Refinement mark middle first
  toNext : Cocycle.Refinement mark middle next

variable (composeMark : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, mark f → mark g → mark (C.thenDo f g))
  {X Y : C.Obj} (roof : Cocycle mark X Y)

private def anchored {H : C.Obj} (anchor : C.Hom H roof.apex) (covered : mark anchor) : Cocycle mark X Y :=
  ⟨H, C.thenDo anchor roof.left, C.thenDo anchor roof.right, composeMark covered roof.cover⟩

section Denominator

variable {H V : C.Obj} (graph : Squares mark good (H := H) (V := V) roof.left)
  (rightMarked : mark graph.right)

/-- Replace the original marked denominator by the marked preserving
    right arrow of its exact graph factorization. -/
def denominator : Cocycle mark X Y :=
  ⟨V, graph.right, C.thenDo graph.left roof.right, rightMarked⟩

theorem denominator_keeps : good (denominator mark good roof graph rightMarked).left := graph.right_keeps

/-- Both strict triangles use the original anchored graph, with the
    original numerator carried along the two maps to the old apex. -/
def denominatorSpan : Span mark roof (denominator mark good roof graph rightMarked) where
  middle := anchored mark (@composeMark) roof graph.anchor graph.anchor_marked
  toFirst := ⟨graph.anchor, rfl, rfl⟩
  toNext := ⟨graph.bridge, graph.right_triangle,
    (C.assoc _ _ _).symm.trans (congrArg (fun map => C.thenDo map roof.right) graph.left_triangle)⟩

end Denominator

section Numerator

variable {H V : C.Obj} (graph : Squares mark good (H := H) (V := V) roof.right)

/-- Replace the right arrow and carry the marked left leg along the
    actual preserving marked denominator of this second graph. -/
def numerator : Cocycle mark X Y :=
  ⟨V, C.thenDo graph.left roof.left, graph.right, composeMark graph.left_marked roof.cover⟩

theorem numerator_keeps : good (numerator mark good (@composeMark) roof graph).right := graph.right_keeps

/-- This second span retains the literal left and right triangles. -/
def numeratorSpan : Span mark roof (numerator mark good (@composeMark) roof graph) where
  middle := anchored mark (@composeMark) roof graph.anchor graph.anchor_marked
  toFirst := ⟨graph.anchor, rfl, rfl⟩
  toNext := ⟨graph.bridge,
    (C.assoc _ _ _).symm.trans (congrArg (fun map => C.thenDo map roof.left) graph.left_triangle),
    graph.right_triangle⟩

end Numerator

/-- An original roof is joined by two strict refinement spans to a
    roof with both chosen-preserving legs. -/
structure Reduction where
  intermediate : Cocycle mark X Y
  left_keeps : good intermediate.left
  selected : Cocycle mark X Y
  selected_left_keeps : good selected.left
  selected_right_keeps : good selected.right
  first : Span mark roof intermediate
  next : Span mark intermediate selected

variable (composeGood : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, good f → good g → good (C.thenDo f g))
  (graph : ∀ {A B : C.Obj} (f : C.Hom A B), Σ H V : C.Obj, Squares mark good (H := H) (V := V) f)
  (keepsMark : ∀ {A B : C.Obj} (f : C.Hom A B), mark f → mark (graph f).2.2.right)

/-- Normalize the two legs successively, preserving the actual mark
    of the original denominator throughout the strict zigzag. -/
def reduce : Reduction mark good roof :=
  let head := (graph roof.left).2.2
  let markHead := keepsMark roof.left roof.cover
  let middleRoof := denominator mark good roof head markHead
  let finish := (graph middleRoof.right).2.2
  ⟨middleRoof, head.right_keeps, numerator mark good (@composeMark) middleRoof finish,
    composeGood finish.left_keeps head.right_keeps, finish.right_keeps,
    denominatorSpan mark good (@composeMark) roof head markHead,
    numeratorSpan mark good (@composeMark) middleRoof finish⟩

variable (identities : ∀ A, good (C.id A)) (data : Reduction mark good roof)

/-- The final roof is an actual cocycle in the subcategory whose
    arrows preserve the chosen operations. -/
def preservingRoof : Cocycle (D := restricted good identities (@composeGood)) (fun {_ _} f => mark f.val) X Y :=
  ⟨data.selected.apex, ⟨data.selected.left, data.selected_left_keeps⟩,
    ⟨data.selected.right, data.selected_right_keeps⟩, data.selected.cover⟩

/-- Returning to the full category retains precisely the final roof
    of the two strict refinement spans. -/
theorem preserving_read :
    ((SignatureGraphRoofPostcomparison.render (forget good identities (@composeGood)) (fun {_ _} f => mark f.val)
      mark (fun {_ _} _ covered => covered) X Y).obj (preservingRoof mark good roof (@composeGood) identities data)) = data.selected := rfl

end NatCubical.Glue.Sections.SignaturePreservingRoofReduction
