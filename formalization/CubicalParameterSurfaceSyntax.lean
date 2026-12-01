import CubicalParameterSurfaceReading
import CubicalParameterConfluenceCriterion

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ParameterRaw (RawScope Operator)
open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open BoundSides (Dimension)

/-- Written constructors retain their binding and checking annotations.
Eliminations can omit the formation of their principal operand. Path
positions in the omitted-head syntax are scoped De Morgan expressions. -/
inductive SurfaceHead : RawScope → Type 1
  | annotated {scope : RawScope} (head : Operator scope) : SurfaceHead scope
  | apply (scope : RawScope) : SurfaceHead scope
  | first (scope : RawScope) : SurfaceHead scope
  | second (scope : RawScope) : SurfaceHead scope
  | pathApply {context : Presheaf.{0}} {scope : Telescope context count}
      (position : Dimension scope.dimensionCount) : SurfaceHead (.of scope)
  | unglue (scope : RawScope) : SurfaceHead scope

namespace SurfaceHead

abbrev arity : {scope : RawScope} → SurfaceHead scope → Nat
  | _, .annotated head => head.arity
  | _, .apply _ => 2
  | _, _ => 1

abbrev operandScope : {scope : RawScope} → (head : SurfaceHead scope) → Fin head.arity → RawScope
  | _, .annotated head, i => head.operandScope i
  | scope, _, _ => scope

abbrev Readings {scope : RawScope} (head : SurfaceHead scope) :=
  (index : Fin head.arity) → SurfaceReading (head.operandScope index).telescope

end SurfaceHead

/-- An independent finite source tree. Each child is written at its
own actual telescope, including a binder or a face-local Kan wall. -/
inductive SurfaceTerm : RawScope → Type 1
  | node {scope : RawScope} (head : SurfaceHead scope)
      (operands : (index : Fin head.arity) → SurfaceTerm (head.operandScope index)) : SurfaceTerm scope

namespace SurfaceTerm

def embed {context : Presheaf.{0}} {scope : Telescope context count} (term : ParameterRaw scope) :
    SurfaceTerm (.of scope) :=
  .node (.annotated term.layer.1) (fun i => embed (term.layer.2 i))
termination_by term.reductionSize
decreasing_by exact ParameterRaw.operand_reductionSize_lt term i

def apply {scope : RawScope} (function argument : SurfaceTerm scope) : SurfaceTerm scope :=
  .node (.apply scope) (Fin.cases function (fun _ => argument))

def first {scope : RawScope} (operand : SurfaceTerm scope) : SurfaceTerm scope :=
  .node (.first scope) (fun _ => operand)

def second {scope : RawScope} (operand : SurfaceTerm scope) : SurfaceTerm scope :=
  .node (.second scope) (fun _ => operand)

def pathApply {context : Presheaf.{0}} {scope : Telescope context count}
    (operand : SurfaceTerm (.of scope)) (position : Dimension scope.dimensionCount) : SurfaceTerm (.of scope) :=
  .node (.pathApply position) (fun _ => operand)

def unglue {scope : RawScope} (operand : SurfaceTerm scope) : SurfaceTerm scope :=
  .node (.unglue scope) (fun _ => operand)

end SurfaceTerm

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
