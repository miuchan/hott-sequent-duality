import CubicalCircleContextualInterpretation
import CubicalFreeChosenCircle

namespace NatCubical.Glue.Sections.FreeChosenCircle

open BoundSides (CubeSub Profile)
open SimpleFunctions (ChartImage)
open NatCubical.DependentVectors.RecursiveCircle
  (Expr SystemTyped ContextualEquation TypedEditPath typedEditPath_equation
    checkScopedContextualEq checkScopedContextualEq_iff)

theorem embed_contextual {first next : Expr d} {chart : Profile d}
    (left : SystemTyped first) (right : SystemTyped next)
    (same : ContextualEquation chart first next) (probe : CubeSub d e) (active : ChartImage probe chart []) :
    substitute (embed first left) probe = substitute (embed next right) probe := by
  apply ext
  intro algebra
  rw [observe_substitute, observe_substitute]
  exact algebra.interpreter.contextualEquation_sound same probe active

/-- The executable old contextual checker is sound as an equation in
the actual freely generated chosen-Kan circle. -/
theorem embed_checked_conversion {first next : Expr d} {chart : Profile d}
    (left : SystemTyped first) (right : SystemTyped next)
    (accepted : checkScopedContextualEq chart first next = true)
    (probe : CubeSub d e) (active : ChartImage probe chart []) :
    substitute (embed first left) probe = substitute (embed next right) probe :=
  embed_contextual left right ((checkScopedContextualEq_iff left right).mp accepted) probe active

theorem embed_typed_reduction {first next : Expr d} {chart : Profile d} {mode}
    (path : TypedEditPath mode chart first next) (left : SystemTyped first) (right : SystemTyped next)
    (probe : CubeSub d e) (active : ChartImage probe chart []) :
    substitute (embed first left) probe = substitute (embed next right) probe :=
  embed_contextual left right (typedEditPath_equation path left) probe active

/-- Applying the actual dependent section of the free object to a
checked conversion preserves the dependent value on the same probe. -/
theorem eliminate_checked_conversion {motive : Presheaf.{0}} {over : Map motive space}
    (methods : Methods over) (chosen : Kan Cofibrations.original over)
    {first next : Expr d} {chart : Profile d}
    (left : SystemTyped first) (right : SystemTyped next)
    (accepted : checkScopedContextualEq chart first next = true)
    (probe : CubeSub d e) (active : ChartImage probe chart []) :
    motive.restrict ((eliminate methods chosen).apply (embed first left)) probe =
      motive.restrict ((eliminate methods chosen).apply (embed next right)) probe := by
  let read := eliminate methods chosen
  exact (read.natural (embed first left) probe).trans
    ((congrArg read.apply (embed_checked_conversion left right accepted probe active)).trans
      (read.natural (embed next right) probe).symm)

end NatCubical.Glue.Sections.FreeChosenCircle
