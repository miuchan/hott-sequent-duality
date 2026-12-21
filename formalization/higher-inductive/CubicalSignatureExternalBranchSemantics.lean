import CubicalSignatureExternalBranchAdaptiveReplay
import CubicalSignatureExternalBranchPresentationAlignment

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler

open DeclarativeRaw.Named (Names)
open Signature LedgerIteration ConstructorCharts
open Independent
open Independent.AppendConstruction.AdaptiveSequential (Compiled)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {body : Body (J := J) table}

private abbrev written (accepted : Compiled C sorts sortEq body) :=
  (AdaptiveGuards.Scoped.certify accepted.scope.directShape accepted.guards).lower

namespace ExternalBranchTransport

variable (moves : ∀ root, Change (table.declare root)) (accepted : Compiled C sorts sortEq body)
  {X : Diagram.{m,m,m} J}

private noncomputable abbrev forward := (forwardScopedAlignment moves accepted.headers).forward
private noncomputable abbrev backward := (backwardScopedAlignment moves accepted.headers).forward

local notation "Before" => written accepted
local notation "After" => written (transportCompiled moves accepted)
local notation "Move" => forward moves accepted
local notation "Back" => backward moves accepted

/-- Interpret both actual adaptive compiler outputs on the same
cubical carrier. Full models are preserved and reflected, with the
same rows at corresponding operation addresses. -/
theorem adaptive_full_models_iff
    (model : DemandInterpretation ((transportCompiled moves accepted).headers.signature.profile C) X) :
    (FullTarget ((Move).records model) ((Before).domains.templates C) ∧ (Before).RowsCompute ((Move).records model)) ↔
      (FullTarget model ((After).domains.templates C) ∧ (After).RowsCompute model) := by
  have alignment := (forwardScopedAlignment moves accepted.headers).adaptive_presentation_alignment accepted.scope accepted.guards
  exact alignment.full_models_iff model (fun op => ⟨(Back).operation op, forward_backward_typed moves accepted.headers op⟩)

/-- The relative free models of the two actual checker outputs agree
over every assigned seed table. The comparison keeps the original
carrier maps and the strict equations of the transported rows. -/
theorem adaptive_compare_free
    (seed : DemandInterpretation ((transportCompiled moves accepted).headers.signature.profile C) X) :
    Nonempty (CheckedOperationTransport.FreeComparison Move Before After seed) := by
  have alignment := (forwardScopedAlignment moves accepted.headers).adaptive_presentation_alignment accepted.scope accepted.guards
  have typedBefore : ConsequentLaws.Typed (C := C) Before :=
    (AdaptiveGuards.Scoped.certify accepted.scope.directShape accepted.guards).typed
  let moved := transportCompiled moves accepted
  have typedAfter : ConsequentLaws.Typed (C := C) After :=
    (AdaptiveGuards.Scoped.certify moved.scope.directShape moved.guards).typed
  exact (Move).compare_free Before After seed Back (backward_forward_typed moves accepted.headers)
    (forward_backward_typed moves accepted.headers) alignment typedBefore typedAfter

end ExternalBranchTransport

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler
