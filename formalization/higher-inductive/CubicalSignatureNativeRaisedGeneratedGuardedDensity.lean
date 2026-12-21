import CubicalSignatureNativeRaisedGeneratedDensity
import CubicalSignatureNativeRaisedStructuralRecursiveKan
import CubicalSignatureNativeIndexedWrittenFreeModels
import CubicalSignatureNativeRaisedRawBoundaryDescent

namespace NatCubical.Glue.Sections.SignatureNativeRaisedGeneratedGuardedDensity

open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanSmallness (raised)
open SignatureNativeRaisedGeneratedDensity (interpret Interpreted)
open SignatureNativeRaisedGeneratedSupport (Promotion)
open SignatureNativeRaisedStructuralRule (Rule nameInput)
open SignatureNativeRaisedStructuralRecursiveKan
  (selected selectedKan selectedOutgoing originalAttachment originalSeed attachment_seed attachment_cell attachment_result)
open SignatureNativePrefixRecursiveCellTower (Endofunctor)
open SignatureNativePrefixRecursiveFixedGuards (Parameter guard)
open SignatureNativePrefixRawArityMonos (Comparison variableArity)
open SignatureNativeGeneratedRawArities (Generated)
open SignatureNativeRawBoundaryDescent (assemble Overlap)

universe u v

noncomputable section

variable {A K : Context.{u}} {F : Endofunctor A}

/-- A genuinely generated original guarded recursive rule needs no
supplied higher parameter or boundary. Both are natural comparisons
from old presented arities and receive their unique extensions. -/
def guardedRule (recipe : Generated F) (parameter : Parameter F K)
    (face : CofibrantParameterFace Cofibrations.original K)
    (boundary : Comparison (guard F parameter face) (variableArity A)) : Rule A :=
  let base := interpret recipe
  let guarded := base.restrict parameter face
  { input := F
    generated := recipe
    promote := base.lift
    profile := K
    parameter := parameter
    nextParameter := base.parameter parameter
    parameterReads := base.parameter_reads parameter
    face := face
    boundary := boundary
    nextBoundary := guarded.comparison (Promotion.carrier A) boundary
    boundaryReads := guarded.comparison_reads (Promotion.carrier A) boundary }

section Written

open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativeIndexedWrittenFreeModels (CheckedRule)
open SignatureNativeCompiledAttachmentTower (FirstStageChart rawSeed rawAttached rawInclusion rawBoundary seedLeg cellLeg)
open SignatureNativeWrittenRawBoundaryCompiler (firstChart)
open SignatureNativeRawValueReads (face_agrees)
open SignatureNativePrefixResolutionDescent (enter)
open SignatureNativeRecursiveKanTower (constructorAlgebra)

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D}
  {motion : Motions entry} {X : P.models.Obj}

/-- Promote the actual checked covered rule. The earlier compiler's
original assembled boundary is interpreted as a whole; no independently
supplied higher face readings or overlap equations are needed. -/
def writtenRule (checked : CheckedRule.{u,v} (motion := motion) X) : Rule (D.space X) :=
  guardedRule checked.recipe checked.parameter checked.full
    (assemble checked.parameter (fun i => (checked.faces i).expression) checked.presentation.cover checked.overlap)

/-- The original compiled guarded attachment uses the very same
original small first-stage chart before any universe raising. -/
def writtenChart (checked : CheckedRule.{u,v} (motion := motion) X) :
    FirstStageChart checked.rule X (writtenRule checked).original :=
  firstChart checked.presentation X checked.parameter checked.chart
    (fun i => (checked.faces i).expression) checked.overlap checked.recipe
    (face_agrees X checked.presentation checked.parameter checked.chart checked.faces)

section UpperClauses

open SignatureNativeRaisedStructuralGuards (faceUp)
open SignatureNativeRaisedRawBoundaryDescent (raiseCover)
open SignatureNativeRawBoundaryExpressions (thenMap)
open SignatureNativeRaisedRawBoundarySubstitution (then_reads)

variable (checked : CheckedRule.{u,v} (motion := motion) X)

private abbrev body := interpret checked.recipe
private abbrev originalFace (i : checked.labels) := (checked.presentation.clauses i).face
private abbrev coveredFace (face : CofibrantParameterFace Cofibrations.original checked.scope.base) :=
  (body checked).restrict checked.parameter face

/-- Independently promote the actual semantic expression of each
original written clause at its own exact guard. -/
def upperClause (i : checked.labels) : Comparison
    (guard (body checked).lift.upper ((body checked).parameter checked.parameter) (faceUp (originalFace checked i)))
    (variableArity (raised (D.space X))) :=
  (coveredFace checked (originalFace checked i)).comparison (Promotion.carrier (D.space X)) (checked.faces i).expression

/-- The assembled higher boundary really reads every independently
promoted clause on every upper carrier, including the new recursive
cells. Uniqueness of presented comparison supplies the entire equation. -/
theorem upper_reads_face (i : checked.labels) :
    thenMap (SignatureNativeRawBoundaryDescent.enter ((body checked).parameter checked.parameter)
      (raiseCover checked.presentation.cover) i) (writtenRule checked).nextBoundary = upperClause checked i := by
  let branch := coveredFace checked (originalFace checked i)
  let entire := coveredFace checked checked.full
  apply branch.comparison_unique (Promotion.carrier (D.space X)) (checked.faces i).expression
  have enters : SignatureNativeRaisedStructuralGuards.ComparisonMatch branch.lift.chart entire.lift.chart
      (SignatureNativeRawBoundaryDescent.enter checked.parameter checked.presentation.cover i)
      (SignatureNativeRawBoundaryDescent.enter ((body checked).parameter checked.parameter)
        (raiseCover checked.presentation.cover) i) := fun _ => rfl
  have promoted := then_reads enters (writtenRule checked).boundaryReads
  have original := SignatureNativeRawBoundaryDescent.reads_face checked.parameter
    (fun i => (checked.faces i).expression) checked.presentation.cover checked.overlap i
  exact original ▸ promoted

/-- Every original checked overlap persists in the upper assembled
rule without an additional semantic check on upper carriers. -/
theorem upper_overlap : Overlap ((body checked).parameter checked.parameter) (upperClause checked) := by
  intro i j Y d point first next
  have readsFirst := congrArg (fun term => (term.value Y).val.apply ⟨point, first⟩) (upper_reads_face checked i)
  have readsNext := congrArg (fun term => (term.value Y).val.apply ⟨point, next⟩) (upper_reads_face checked j)
  exact readsFirst.symm.trans readsNext

/-- Promoting the whole checked boundary and independently promoting
and assembling all of its original clauses strictly agree. -/
theorem upper_assembled :
    (writtenRule checked).nextBoundary =
      assemble ((body checked).parameter checked.parameter) (upperClause checked) (raiseCover checked.presentation.cover)
        (upper_overlap checked) := by
  apply SignatureNativeRawSubstitutionExpressions.comparison_ext
  intro Y
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  obtain ⟨i, active⟩ := ((raiseCover checked.presentation.cover).visible
    (((body checked).parameter checked.parameter).map Y |>.apply point.val)).mp point.property
  have one := congrArg (fun term => (term.value Y).val.apply ⟨point.val, active⟩) (upper_reads_face checked i)
  have two := congrArg (fun term => (term.value Y).val.apply ⟨point.val, active⟩)
    (SignatureNativeRawBoundaryDescent.reads_face ((body checked).parameter checked.parameter) (upperClause checked)
      (raiseCover checked.presentation.cover) (upper_overlap checked) i)
  exact one.trans two.symm

end UpperClauses

variable {I : Type (u+1)} (written : I → CheckedRule.{u,v} (motion := motion) X)

abbrev rules := fun i => writtenRule (written i)
private abbrev seed := rawSeed (entry := entry) X

/-- An arbitrary labelled family of original checked generated rules
has a joint promoted recursive Kan model under its original seed. -/
abbrev completed := selected (rules written) (seed (entry := entry) (X := X))
def kan := selectedKan (rules written) (seed (entry := entry) (X := X))
def markedRoofs := selectedOutgoing (rules written) (seed (entry := entry) (X := X))

/-- Read the exact native compiler's original attachment in the
joint promoted carrier. -/
def compiledAttachment (i : I) : Map (rawAttached (written i).rule X).total (completed written).algebra.carrier.total :=
  (writtenChart (written i)).enter.val.thenMap (originalAttachment (rules written) (seed (entry := entry) (X := X)) i)

theorem compiled_seed (i : I) :
    (seedLeg (written i).rule X).val.thenMap (compiledAttachment written i) =
      originalSeed (rules written) (seed (entry := entry) (X := X)) :=
  (congrArg (fun chart => chart.val.thenMap (originalAttachment (rules written) (seed (entry := entry) (X := X)) i))
    (writtenChart (written i)).enter_seed).trans (attachment_seed (rules written) (seed (entry := entry) (X := X)) i)

theorem compiled_cell (i : I) :
    (cellLeg (written i).rule X).val.thenMap (compiledAttachment written i) =
      (((writtenChart (written i)).cellMove.val).thenMap (nameInput (rules written i) (seed (entry := entry) (X := X)))).thenMap
        ((constructorAlgebra (SignatureNativeRaisedStructuralRecursiveKan.operations (rules written))
          (completed written).algebra ⟨i⟩).evaluate (completed written).stage.before).val :=
  (congrArg (fun chart => chart.val.thenMap (originalAttachment (rules written) (seed (entry := entry) (X := X)) i))
    (writtenChart (written i)).enter_cell).trans
    (congrArg (writtenChart (written i)).cellMove.val.thenMap (attachment_cell (rules written) (seed (entry := entry) (X := X)) i))

theorem compiled_result (i : I) :
    (compiledAttachment written i).thenMap (completed written).algebra.carrier.project =
      (rawAttached (written i).rule X).project.thenMap
        (⟨ULift.up, fun _ _ => rfl⟩ : Map (D.space X) (raised (D.space X))) :=
  (congrArg (writtenChart (written i)).enter.val.thenMap (attachment_result (rules written) (seed (entry := entry) (X := X)) i)).trans
    (congrArg (fun map => map.thenMap (⟨ULift.up, fun _ _ => rfl⟩ : Map (D.space X) (raised (D.space X))))
      (writtenChart (written i)).enter.property)

/-- The original independently selected face term continues to
compute on its complete original written guard. -/
theorem reads_face (i : I) (face : (written i).labels) :
    let checked := written i
    let inclusion := (enter checked.site.parameter checked.presentation.cover face).map X
    let added := compiledAttachment written i
    let start := originalSeed (rules written) (seed (entry := entry) (X := X))
    (inclusion.thenMap (rawInclusion checked.rule X).val).thenMap ((cellLeg checked.rule X).val.thenMap added) =
      ((checked.presentation.clauses face).read.native.map X).thenMap start := by
  let checked := written i
  let includeFace := (enter checked.site.parameter checked.presentation.cover face).map X
  let added := compiledAttachment written i
  let start := originalSeed (rules written) (seed (entry := entry) (X := X))
  have glue := SignatureNativePrefixCellAttachment.glue (rawInclusion checked.rule X).val (rawBoundary checked.rule X).val
  have selected := SignatureNativePrefixCheckedBoundaryCech.reads checked.presentation.clauses checked.full
    checked.presentation.cover checked.presentation.recheck checked.presentation.corners face
  exact (congrArg (fun map => includeFace.thenMap (map.thenMap added)) glue.symm).trans
    ((congrArg (fun map => includeFace.thenMap ((rawBoundary checked.rule X).val.thenMap map))
      (compiled_seed written i)).trans (congrArg (fun map => (map.map X).thenMap start) selected))

end Written
end
end NatCubical.Glue.Sections.SignatureNativeRaisedGeneratedGuardedDensity
