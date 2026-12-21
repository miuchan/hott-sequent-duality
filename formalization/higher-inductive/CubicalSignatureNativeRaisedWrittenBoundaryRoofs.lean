import CubicalSignatureNativeRaisedRawBoundaryDescent
import CubicalSignatureNativeRaisedStructuralRecursiveKan
import CubicalSignatureNativeIndexedWrittenFreeModels

namespace NatCubical.Glue.Sections.SignatureNativeRaisedWrittenBoundaryRoofs

open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanSmallness (raised)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativeRaisedGeneratedSupport (Promotion)
open SignatureNativeRaisedStructuralCharts (carrier)
open SignatureNativeRaisedStructuralGuards (ComparisonMatch ParameterMatch faceUp guardChart)
open SignatureNativeRaisedRawBoundaryDescent
  (assembleRule Disjoint overlap_disjoint raise_disjoint restrictTerm restrictTerm_reads restrictTerm_overlap)
open SignatureNativeRaisedStructuralRule (Rule nameInput)
open SignatureNativeRaisedStructuralRecursiveKan
  (selected selectedKan selectedOutgoing originalAttachment originalSeed attachment_seed attachment_cell attachment_result)
open SignatureNativeIndexedWrittenFreeModels (CheckedRule)
open SignatureNativeCompiledAttachmentTower (FirstStageChart rawSeed rawAttached rawInclusion rawBoundary seedLeg cellLeg)
open SignatureNativePrefixResolutionDescent (enter)
open SignatureNativePrefixRawArityMonos (Comparison variableArity)
open SignatureNativePrefixRecursiveFixedGuards (Parameter guard)
open SignatureNativeRawBoundaryDescent (Overlap)
open SignatureNativeWrittenRawBoundaryCompiler (firstChart)
open SignatureNativeRawValueReads (face_agrees)
open SignatureNativeRecursiveKanTower (constructorAlgebra)

universe u v

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D}
  {motion : Motions entry} {X : P.models.Obj}

/-- Keep the actual independently checked original faces of the
written rule. Only the promoted semantic readings of those original
pieces and their required higher overlap tests are recorded. -/
structure PromotedWritten (motion : Motions entry) (X : P.models.Obj) where
  checked : CheckedRule.{u,v} (motion := motion) X
  arity : Promotion checked.recipe
  parameter : Parameter arity.upper (raised checked.scope.base)
  parameterReads : ParameterMatch arity.chart checked.parameter parameter
  pieces : ∀ i : checked.labels, Comparison
    (guard arity.upper parameter (faceUp (checked.presentation.clauses i).face)) (variableArity (raised (D.space X)))
  reads : ∀ i : checked.labels, ComparisonMatch
    (guardChart arity.chart checked.parameter parameter parameterReads (checked.presentation.clauses i).face)
    (carrier (D.space X)) (checked.faces i).expression (pieces i)
  overlap : Overlap parameter pieces

namespace PromotedWritten

variable (source : PromotedWritten.{u,v} motion X)

/-- The original native compiler's covered raw boundary is used
literally, together with its established original overlap witness. -/
def rule : Rule (D.space X) :=
  assembleRule source.arity source.checked.parameter source.parameter source.parameterReads source.checked.presentation.cover
    (fun i => (source.checked.faces i).expression) source.pieces source.reads source.checked.overlap source.overlap

def originalChart : FirstStageChart source.checked.rule X source.rule.original :=
  firstChart source.checked.presentation X source.checked.parameter source.checked.chart
    (fun i => (source.checked.faces i).expression) source.checked.overlap source.checked.recipe
    (face_agrees X source.checked.presentation source.checked.parameter source.checked.chart source.checked.faces)

/-- A disjoint original written cover eliminates the separate higher
overlap test for the actual checked pieces. -/
def ofDisjoint (checked : CheckedRule.{u,v} (motion := motion) X) (arity : Promotion checked.recipe)
    (parameter : Parameter arity.upper (raised checked.scope.base))
    (parameterReads : ParameterMatch arity.chart checked.parameter parameter)
    (pieces : ∀ i : checked.labels, Comparison
      (guard arity.upper parameter (faceUp (checked.presentation.clauses i).face)) (variableArity (raised (D.space X))))
    (reads : ∀ i : checked.labels, ComparisonMatch
      (guardChart arity.chart checked.parameter parameter parameterReads (checked.presentation.clauses i).face)
      (carrier (D.space X)) (checked.faces i).expression (pieces i))
    (disjoint : Disjoint fun i => (checked.presentation.clauses i).face) : PromotedWritten.{u,v} motion X :=
  ⟨checked, arity, parameter, parameterReads, pieces, reads,
    overlap_disjoint parameter pieces (raise_disjoint disjoint)⟩

/-- When the independently checked faces are restrictions of one
original expression, read its promoted expression once. No face-wise
higher readings or higher overlap equation need be supplied. -/
def ofGlobal (checked : CheckedRule.{u,v} (motion := motion) X) (arity : Promotion checked.recipe)
    (parameter : Parameter arity.upper (raised checked.scope.base))
    (parameterReads : ParameterMatch arity.chart checked.parameter parameter)
    (original : Comparison checked.input (variableArity (D.space X)))
    (upper : Comparison arity.upper (variableArity (raised (D.space X))))
    (reads : ComparisonMatch arity.chart (carrier (D.space X)) original upper)
    (faces : ∀ i : checked.labels, (checked.faces i).expression =
      restrictTerm checked.parameter original (checked.presentation.clauses i).face) :
    PromotedWritten.{u,v} motion X :=
  ⟨checked, arity, parameter, parameterReads,
    fun i => restrictTerm parameter upper (faceUp (checked.presentation.clauses i).face),
    fun i => (faces i).symm ▸ restrictTerm_reads checked.parameter original parameter parameterReads
      (checked.presentation.clauses i).face reads,
    restrictTerm_overlap parameter upper⟩

end PromotedWritten

variable {I : Type (u+1)} (written : I → PromotedWritten.{u,v} motion X)

abbrev rules := fun i => (written i).rule
private abbrev seed := rawSeed (entry := entry) X

abbrev completed := selected (rules written) (seed (entry := entry) (X := X))
def kan := selectedKan (rules written) (seed (entry := entry) (X := X))
def markedRoofs := selectedOutgoing (rules written) (seed (entry := entry) (X := X))

/-- Interpret the original compiled written attachment by its actual
checked first-stage chart in the joint promoted recursive Kan model. -/
def compiledAttachment (i : I) : Map (rawAttached (written i).checked.rule X).total
    (completed written).algebra.carrier.total :=
  (written i).originalChart.enter.val.thenMap (originalAttachment (rules written) (seed (entry := entry) (X := X)) i)

theorem compiled_seed (i : I) :
    (seedLeg (written i).checked.rule X).val.thenMap (compiledAttachment written i) =
      originalSeed (rules written) (seed (entry := entry) (X := X)) :=
  (congrArg (fun chart => chart.val.thenMap (originalAttachment (rules written) (seed (entry := entry) (X := X)) i))
    (written i).originalChart.enter_seed).trans (attachment_seed (rules written) (seed (entry := entry) (X := X)) i)

theorem compiled_cell (i : I) :
    (cellLeg (written i).checked.rule X).val.thenMap (compiledAttachment written i) =
      ((written i).originalChart.cellMove.val.thenMap (nameInput (written i).rule (seed (entry := entry) (X := X)))).thenMap
        ((constructorAlgebra (SignatureNativeRaisedStructuralRecursiveKan.operations (rules written))
          (completed written).algebra ⟨i⟩).evaluate (completed written).stage.before).val :=
  (congrArg (fun chart => chart.val.thenMap (originalAttachment (rules written) (seed (entry := entry) (X := X)) i))
    (written i).originalChart.enter_cell).trans
    (congrArg (written i).originalChart.cellMove.val.thenMap (attachment_cell (rules written) (seed (entry := entry) (X := X)) i))

theorem compiled_result (i : I) :
    (compiledAttachment written i).thenMap (completed written).algebra.carrier.project =
      (rawAttached (written i).checked.rule X).project.thenMap
        (⟨ULift.up, fun _ _ => rfl⟩ : Map (D.space X) (raised (D.space X))) :=
  (congrArg (written i).originalChart.enter.val.thenMap (attachment_result (rules written) (seed (entry := entry) (X := X)) i)).trans
    (congrArg (fun map => map.thenMap (⟨ULift.up, fun _ _ => rfl⟩ : Map (D.space X) (raised (D.space X))))
      (written i).originalChart.enter.property)

/-- The guarded cell in the promoted completion still reads each
independently selected original checked face term on its exact locus. -/
theorem reads_face (i : I) (face : (written i).checked.labels) :
    let checked := (written i).checked
    let inclusion := (enter checked.site.parameter checked.presentation.cover face).map X
    let added := compiledAttachment written i
    let start := originalSeed (rules written) (seed (entry := entry) (X := X))
    (inclusion.thenMap (rawInclusion checked.rule X).val).thenMap ((cellLeg checked.rule X).val.thenMap added) =
      ((checked.presentation.clauses face).read.native.map X).thenMap start := by
  let checked := (written i).checked
  let includeFace := (enter checked.site.parameter checked.presentation.cover face).map X
  let added := compiledAttachment written i
  let start := originalSeed (rules written) (seed (entry := entry) (X := X))
  have glue := SignatureNativePrefixCellAttachment.glue (rawInclusion checked.rule X).val (rawBoundary checked.rule X).val
  have selected := SignatureNativePrefixCheckedBoundaryCech.reads checked.presentation.clauses checked.full
    checked.presentation.cover checked.presentation.recheck checked.presentation.corners face
  exact (congrArg (fun map => includeFace.thenMap (map.thenMap added)) glue.symm).trans
    ((congrArg (fun map => includeFace.thenMap ((rawBoundary checked.rule X).val.thenMap map))
      (compiled_seed written i)).trans (congrArg (fun map => (map.map X).thenMap start) selected))

end
end NatCubical.Glue.Sections.SignatureNativeRaisedWrittenBoundaryRoofs
