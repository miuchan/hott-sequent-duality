import CubicalSignatureNativeWrittenCubicalFreeModels
import CubicalSignatureNativeIndexedCompiledInitiality
import CubicalSignatureNativeGeneratedBoundaryPresentation

namespace NatCubical.Glue.Sections.SignatureNativeIndexedWrittenFreeModels

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCheckedEndpointBoundaries (Target Clause)
open SignatureNativePrefixResolutionDescent (Guard Cover enter)
open SignatureNativeCompiledBoundaryComparison (Presentation)
open SignatureNativePrefixRecursiveCellTower (Endofunctor Algebra)
open SignatureNativePrefixRecursiveFixedGuards (Parameter)
open SignatureNativePrefixRawArityMonos (Comparison variableArity)
open SignatureNativeGeneratedRawArities (Generated)
open SignatureNativeGeneratedCompiledTower (ArityChart)
open SignatureNativeRawAritySmallSupport (Supported)
open SignatureNativeRawBoundaryDescent (Overlap)
open SignatureNativeRawValueReads (face_agrees)
open SignatureNativeWrittenRawBoundaryCompiler (compiledBoundary boundary_reads)
open SignatureNativeIndexedGeneratedTower (GeneratedRule)
open SignatureNativeIndexedCompiledInitiality (testInitial)
open SignatureNativeIndexedCompiledTower (originalCell reads_original_boundary)
open SignatureNativeCompiledAttachmentTower (rawSeed rawInclusion rawBoundary)
open SignatureNativePrefixTestArities (Tests)

universe u v

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  (X : P.models.Obj)

/-- Each accepted written constructor carries its own original lexical
    site, checked clauses, and the raw reads of those clauses. -/
structure CheckedRule where
  host : Host.{u}
  scope : Scope.{u}
  site : Site P.paths scope
  written : RawTerm
  target : Target entry host site written
  full : Guard scope.base
  labels : Type v
  presentation : Presentation (motion := motion) target full labels
  input : Endofunctor (D.space X)
  parameter : Parameter input scope.base
  chart : ArityChart presentation.rule X parameter
  faces : ∀ i, SignatureNativeRawValueReads.Face X presentation parameter chart i
  overlap : Overlap parameter (fun i => (faces i).expression)
  recipe : Generated input

namespace CheckedRule

variable {X} (checked : CheckedRule (motion := motion) X)

abbrev rule := checked.presentation.rule

private abbrev raw (i : checked.labels) := (checked.faces i).expression

/-- The existing written compiler glues the original expressions and
    derives naturality and the whole boundary equation from their face reads. -/
def compile : GeneratedRule checked.rule X where
  input := checked.input
  arity := checked.recipe
  parameter := checked.parameter
  chart := checked.chart
  boundary := (compiledBoundary checked.presentation X checked.parameter checked.raw checked.overlap).value
  natural f :=
    (congrArg Subtype.val ((compiledBoundary checked.presentation X checked.parameter checked.raw checked.overlap).natural f)).symm
  reads := boundary_reads checked.presentation X checked.parameter checked.chart checked.raw checked.overlap
    (face_agrees X checked.presentation checked.parameter checked.chart checked.faces)

section Rechecked

open SignatureNativeLexicalCechDescent (Checked)
open SignatureNativeGlobalCrossReplay (Rechecks FaceAgreement)
open SignatureNativeGeneratedBoundaryPresentation (generate)

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {declared written : RawTerm}
  {target : Target entry host site declared}
  (original : Checked host scope written target.code.name) (rechecker : Rechecks original)
  {I : Type v} (clauses : I → Clause target motion) (full : Guard scope.base)
  (cover : Cover full (fun i => (clauses i).face)) (agrees : ∀ i, FaceAgreement original (clauses i))

private abbrev rechecked := generate original rechecker clauses full cover agrees

/-- Obtain the accepted presentation and its corners from the original
    checked term and the checker replay, retaining the actual lexical site. -/
def ofRechecks {F : Endofunctor (D.space X)} (parameter : Parameter F scope.base)
    (chart : ArityChart (rechecked original rechecker clauses full cover agrees).rule X parameter)
    (faces : ∀ i, SignatureNativeRawValueReads.Face X (rechecked original rechecker clauses full cover agrees) parameter chart i)
    (overlap : Overlap parameter (fun i => (faces i).expression)) (recipe : Generated F) :
    CheckedRule (motion := motion) X :=
  ⟨host, scope, site, declared, target, full, I, rechecked original rechecker clauses full cover agrees,
    F, parameter, chart, faces, overlap, recipe⟩

open SignatureNativeRawBoundaryExpressions (thenMap fromGuard)
open SignatureLexicalChartReindex (observeMember)

variable {F : Endofunctor (D.space X)} (parameter : Parameter F scope.base)
  (chart : ArityChart (rechecked original rechecker clauses full cover agrees).rule X parameter)
  (recipe : Generated F) (expression : Comparison F (variableArity (D.space X)))
  (observed : (chart.cells.forward.thenMap (expression.value (rawSeed (entry := entry) X)).val).thenMap
    (Russell.classifyTotal (entry.family X)).value = (site.chart X).thenMap (observeMember original.member))

private abbrev localExpression (i : I) := thenMap (fromGuard parameter (clauses i).face) expression

private def restrictRead (i : I) :
    SignatureNativeRawValueReads.Face X (rechecked original rechecker clauses full cover agrees) parameter chart i := by
  let this := rechecked original rechecker clauses full cover agrees
  refine ⟨localExpression clauses parameter expression i, (SignatureNativeWrittenRawBoundaryCompiler.face_agrees
    this X parameter chart (localExpression clauses parameter expression) i ?_).symm⟩
  intro d point
  have named := congrArg (fun map => map.apply point.val) (site.over X)
  have active : ((clauses i).face).Holds (scope.parameters.apply ((site.chart X).apply point.val)) :=
    (congrArg (fun value => (clauses i).face.Holds value) named).mpr point.property
  exact (congrArg (fun map => map.apply point.val) observed).trans (agrees i _ active)

/-- One raw interpretation of the original checked term supplies all
    local reads by restriction. On raw overlaps both reads compute on
    the same input, so no extra overlap equations are required. -/
def ofExpression : CheckedRule (motion := motion) X :=
  ofRechecks original rechecker clauses full cover agrees parameter chart
    (restrictRead original rechecker clauses full cover agrees parameter chart expression observed)
    (fun _ _ _ _ _ _ _ => rfl) recipe

end Rechecked
end CheckedRule

variable {I : Type (u+1)} {X} (checked : I → CheckedRule (motion := motion) X)

abbrev rules := fun i => (checked i).rule
abbrev compiled := fun i => (checked i).compile

abbrev originalTheories := SignatureNativeIndexedGeneratedTower.theories (rules checked) (compiled checked)
abbrev originalCharts := SignatureNativeIndexedGeneratedTower.charts (rules checked) (compiled checked)

variable {Support : Type u} (supported : ∀ i, Supported Support (checked i).recipe)

abbrev completion := SignatureNativeIndexedGeneratedTower.completedStage (rules checked) (compiled checked) supported

abbrev free := SignatureNativeIndexedCompiledInitiality.free (rules checked) X (originalTheories checked)
  (originalCharts checked) (completion checked supported)

/-- A family of actual accepted written rules on the same result
    family has an initial model in ordinary localization at the carrier tests. -/
def initial (test : Tests.{u}) := testInitial (rules checked) X (compiled checked) supported test

/-- On each original checked face of each constructor, the new model's
    original cell reads that very face term through the seed map. -/
theorem reads_face (i : I) (face : (checked i).labels) :
    (((enter (checked i).site.parameter (checked i).presentation.cover face).map X).thenMap
      (rawInclusion (rules checked i) X).val).thenMap
      ((originalCell (rules checked) X i).val.thenMap (free checked supported).attachment.val) =
      (((checked i).presentation.clauses face).read.native.map X).thenMap (free checked supported).seed.val := by
  let faceMap := (enter (checked i).site.parameter (checked i).presentation.cover face).map X
  let model := free checked supported
  have raw := congrArg (fun map => faceMap.thenMap (map.thenMap model.attachment.val))
    (reads_original_boundary (rules checked) X i)
  have seed := congrArg (fun move => faceMap.thenMap ((rawBoundary (rules checked i) X).val.thenMap move.val))
    model.readsSeed
  have selected := SignatureNativePrefixCheckedBoundaryCech.reads (checked i).presentation.clauses (checked i).full
    (checked i).presentation.cover (checked i).presentation.recheck (checked i).presentation.corners face
  exact raw.trans (seed.trans (congrArg (fun map => (map.map X).thenMap model.seed.val) selected))

end
end NatCubical.Glue.Sections.SignatureNativeIndexedWrittenFreeModels
