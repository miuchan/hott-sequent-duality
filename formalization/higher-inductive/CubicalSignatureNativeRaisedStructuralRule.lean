import CubicalSignatureNativeRaisedStructuralComparisons

namespace NatCubical.Glue.Sections.SignatureNativeRaisedStructuralRule

open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanSmallness (raised)
open SignatureNativeRaisedTableSupport (raiseObject)
open SignatureNativeRaisedStructuralCharts (Chart carrier)
open SignatureNativeRaisedStructuralGuards (ParameterMatch ComparisonMatch faceUp guardChart)
open SignatureNativeRaisedStructuralComparisons (inclusion_reads)
open SignatureNativeRaisedGeneratedSupport (Promotion)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor Signature first)
open SignatureNativePrefixRawArityMonos (Comparison variableArity)
open SignatureNativePrefixRecursiveFixedGuards (Parameter guard signature)
open SignatureNativeGeneratedRawArities (Generated)
open SignatureNativeIndexedSupportedCompletion (SupportedRule)
open SignatureNativePrefixCellAttachment (Identify)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

/-- A promoted rule keeps its actual old generated arity, fixed profile,
written face, and natural boundary. The only semantic extension data
are the exact higher readings of its parameter and boundary. -/
structure Rule (A : Context.{u}) where
  input : Endofunctor A
  generated : Generated input
  promote : Promotion generated
  profile : Context.{u}
  parameter : Parameter input profile
  nextParameter : Parameter promote.upper (raised profile)
  parameterReads : ParameterMatch promote.chart parameter nextParameter
  face : CofibrantParameterFace Cofibrations.original profile
  boundary : Comparison (guard input parameter face) (variableArity A)
  nextBoundary : Comparison (guard promote.upper nextParameter (faceUp face)) (variableArity (raised A))
  boundaryReads : ComparisonMatch (guardChart promote.chart parameter nextParameter parameterReads face)
    (carrier A) boundary nextBoundary

namespace Rule

variable {A : Context.{u}} (rule : Rule A)

abbrev promotedGuard := rule.promote.restrict rule.parameter rule.nextParameter rule.parameterReads rule.face

abbrev original : Signature A :=
  signature rule.input rule.parameter rule.face rule.boundary.value
    (fun move => (congrArg Subtype.val (rule.boundary.natural move)).symm) rule.generated.mono

abbrev raisedRule : Signature (raised A) :=
  signature rule.promote.upper rule.nextParameter (faceUp rule.face) rule.nextBoundary.value
    (fun move => (congrArg Subtype.val (rule.nextBoundary.natural move)).symm) rule.promote.generated.mono

/-- The guard reuses the actual input support rather than imposing a
second size hypothesis on the written body. -/
def supported : SupportedRule rule.promote.support rule.raisedRule :=
  ⟨rule.promote.generated, rule.promotedGuard.generated, rule.promote.supported, rule.promotedGuard.supported⟩

end Rule

variable {A : Context.{u}} (rule : Rule A) (X : Object A)

private abbrev up (K : Context.{u}) : Map K (raised K) := ⟨ULift.up, fun _ _ => rfl⟩
private abbrev down (K : Context.{u}) : Map (raised K) K := ⟨ULift.down, fun _ _ => rfl⟩

private abbrev name {F : Endofunctor A} {G : Endofunctor (raised A)} (chart : Chart F G) :
    Map (F.obj X).total (G.obj (raiseObject X)).total := (up (F.obj X).total).thenMap (chart.name X).val

private abbrev read {F : Endofunctor A} {G : Endofunctor (raised A)} (chart : Chart F G) :
    Map (G.obj (raiseObject X)).total (F.obj X).total := (chart.read X).val.thenMap (down (F.obj X).total)

abbrev nameInput := name X rule.promote.chart
abbrev readInput := read X rule.promote.chart
abbrev nameGuard := name X rule.promotedGuard.chart
abbrev readGuard := read X rule.promotedGuard.chart

/-- The exact original guard is included at its actual promoted input,
on every generalized raw cube. -/
theorem name_inclusion :
    (nameGuard rule X).thenMap (rule.raisedRule.includeGuard (raiseObject X)).val =
      (rule.original.includeGuard X).val.thenMap (nameInput rule X) :=
  Map.equal_of_apply_eq fun point => congrArg (fun m => m.val.apply ⟨point⟩)
    (inclusion_reads rule.promote.chart rule.parameter rule.nextParameter rule.parameterReads rule.face X)

/-- Evaluating the promoted boundary agrees with the original map on
the entire guard, not merely on its vertices. -/
theorem name_boundary :
    (nameGuard rule X).thenMap (rule.raisedRule.boundary (raiseObject X)).val =
      (rule.original.boundary X).val.thenMap (up X.total) :=
  Map.equal_of_apply_eq fun point => congrArg (fun m => m.val.apply ⟨point⟩) (rule.boundaryReads X)

private theorem read_inclusion :
    (readGuard rule X).thenMap (rule.original.includeGuard X).val =
      (rule.raisedRule.includeGuard (raiseObject X)).val.thenMap (readInput rule X) := by
  apply Map.equal_of_apply_eq
  intro d point
  let before := (readGuard rule X).apply point
  have onto : (nameGuard rule X).apply before = point := rule.promotedGuard.chart.read_name_at X point
  have agrees := congrArg (fun m => (readInput rule X).apply (m.apply before)) (name_inclusion rule X)
  exact (congrArg ULift.down (rule.promote.chart.name_read_at X ⟨(rule.original.includeGuard X).val.apply before⟩)).symm.trans
    (agrees.symm.trans (congrArg (fun value => (readInput rule X).apply ((rule.raisedRule.includeGuard (raiseObject X)).val.apply value)) onto))

private theorem read_boundary :
    (readGuard rule X).thenMap (rule.original.boundary X).val =
      (rule.raisedRule.boundary (raiseObject X)).val.thenMap (down X.total) := by
  apply Map.equal_of_apply_eq
  intro d point
  let before := (readGuard rule X).apply point
  exact (congrArg (fun m => (m.apply before).down) (name_boundary rule X)).symm.trans
    (congrArg (fun value => ((rule.raisedRule.boundary (raiseObject X)).val.apply value).down)
      (rule.promotedGuard.chart.read_name_at X point))

abbrev originalStage := first rule.original X
abbrev raisedStage := first rule.raisedRule (raiseObject X)

/-- The original first pushout embeds by re-encoding exactly its two
original classes of generators and the same written relation. -/
def nameStage : Map (originalStage rule X).after.total (raisedStage rule X).after.total where
  apply point := Quot.lift (fun cell => match cell with
    | .inl seed => (raisedStage rule X).inclusion.val.apply ⟨seed⟩
    | .inr input => (raisedStage rule X).operation.val.apply ((nameInput rule X).apply input))
    (fun _ _ same => by
      cases same with
      | guard guard =>
        have boundary := congrArg (fun m => (raisedStage rule X).inclusion.val.apply (m.apply guard)) (name_boundary rule X)
        have incoming := congrArg (fun m => (raisedStage rule X).operation.val.apply (m.apply guard)) (name_inclusion rule X)
        exact boundary.symm.trans ((Quot.sound (Identify.guard ((nameGuard rule X).apply guard))).trans incoming)) point
  natural point sub := by
    induction point using Quot.ind with
    | mk value =>
      cases value with
      | inl seed => rfl
      | inr input => exact congrArg (raisedStage rule X).operation.val.apply ((nameInput rule X).natural input sub)

def readStage : Map (raisedStage rule X).after.total (originalStage rule X).after.total where
  apply point := Quot.lift (fun cell => match cell with
    | .inl seed => (originalStage rule X).inclusion.val.apply seed.down
    | .inr input => (originalStage rule X).operation.val.apply ((readInput rule X).apply input))
    (fun _ _ same => by
      cases same with
      | guard guard =>
        have boundary := congrArg (fun m => (originalStage rule X).inclusion.val.apply (m.apply guard)) (read_boundary rule X)
        have incoming := congrArg (fun m => (originalStage rule X).operation.val.apply (m.apply guard)) (read_inclusion rule X)
        exact boundary.symm.trans ((Quot.sound (Identify.guard ((readGuard rule X).apply guard))).trans incoming)) point
  natural point sub := by
    induction point using Quot.ind with
    | mk value =>
      cases value with
      | inl seed => rfl
      | inr input => exact congrArg (originalStage rule X).operation.val.apply ((readInput rule X).natural input sub)

/-- The comparison between the original and promoted partial stages
is a strict isomorphism preserving original seed and constructor. -/
def stageIso : Iso (originalStage rule X).after.total (raisedStage rule X).after.total where
  forward := nameStage rule X
  backward := readStage rule X
  backward_forward point := by
    induction point using Quot.ind with
    | mk value =>
      cases value with
      | inl seed => rfl
      | inr input =>
        exact congrArg (originalStage rule X).operation.val.apply
          (congrArg ULift.down (rule.promote.chart.name_read_at X ⟨input⟩))
  forward_backward point := by
    induction point using Quot.ind with
    | mk value =>
      cases value with
      | inl seed => rfl
      | inr input => exact congrArg (raisedStage rule X).operation.val.apply (rule.promote.chart.read_name_at X input)

theorem stage_seed : (originalStage rule X).inclusion.val.thenMap (nameStage rule X) =
    (up X.total).thenMap (raisedStage rule X).inclusion.val := rfl

theorem stage_cell : (originalStage rule X).operation.val.thenMap (nameStage rule X) =
    (nameInput rule X).thenMap (raisedStage rule X).operation.val := rfl

theorem stage_result : (nameStage rule X).thenMap (raisedStage rule X).after.project =
    (originalStage rule X).after.project.thenMap (up A) := by
  apply Map.equal_of_apply_eq
  intro d point
  induction point using Quot.ind with
  | mk value =>
    cases value with
    | inl seed => rfl
    | inr input => exact congrArg (fun m => m.apply ⟨input⟩) (rule.promote.chart.name X).property

end
end NatCubical.Glue.Sections.SignatureNativeRaisedStructuralRule
