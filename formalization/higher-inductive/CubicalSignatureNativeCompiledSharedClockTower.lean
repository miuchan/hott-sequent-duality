import CubicalSignatureNativeCompiledClockSliceCharts

namespace NatCubical.Glue.Sections.SignatureNativeCompiledSharedClockTower

open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model)
open SignatureNativeCompiledVerticalTower (paths entry motion)
open SignatureNativeCompiledClockSliceCharts (FramePart stamp sharedInput sharedChart sharedRaw sharedRecipe sharedBounds
  shared_clock row seed index)
open SignatureNativePrefixExpressions (Morphism external)
open SignatureNativePrefixArityLimits (left right)
open SignatureNativePrefixEndpointTotals (total projection)
open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativePrefixRuleCompilation (guardShape guardInclusion)
open SignatureNativePathInputRule (Clock clockGuard)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open SignatureNativePrefixRecursiveFixedGuards (Parameter guard)
open SignatureNativePrefixVerticalPathTower (withClocks ClockBoundary)
open SignatureNativeSliceShapeCharts (SliceShapeChart compatibleResult)
open SignatureNativeGeneratedCompiledTower (ArityChart)
open SignatureNativeCompiledAttachmentTower (FirstStageChart)
open PrincipalMatching (OrdinalShape)

universe u

noncomputable section

variable (B : Context.{u})

private abbrev single := SignatureNativeCompiledVerticalTower.rule B

abbrev first : Morphism (sharedInput B) (SignatureNativeCompiledVerticalTower.input B) :=
  left (stamp B) (stamp B)

abbrev second : Morphism (sharedInput B) (SignatureNativeCompiledVerticalTower.input B) :=
  right (stamp B) (stamp B)

abbrev parameter : Morphism (sharedInput B) (external (paths B) Clock) :=
  (first B).thenMap (SignatureNativeCompiledVerticalTower.parameter B)

abbrev result := compatibleResult (stamp B) (stamp B) (SignatureNativeCompiledVerticalTower.result B)

private abbrev guarded := guardShape (sharedInput B) (parameter B) clockGuard

/-- The original first-path boundary uses the shared clock and the
    first actual proof cube. -/
def firstGuard : Morphism (guarded B) (single B).guard where
  map X := ⟨fun point => ⟨point.val.val.1, point.property⟩,
    fun point sub => Subtype.ext (((first B).map X).natural point.val sub)⟩
  natural f := Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun map => map.apply point.val) ((first B).natural f))
  preserves f := Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun map => map.apply point.val) ((first B).preserves f))

def boundary : Morphism (guarded B) (total (entry B) (motion B)) :=
  (firstGuard B).thenMap (single B).boundary

private theorem boundary_over :
    (boundary B).thenMap (projection (entry B) (motion B)) =
      (guardInclusion (sharedInput B) (parameter B) clockGuard).thenMap (result B) := by
  apply Morphism.ext
  funext X
  exact congrArg ((firstGuard B).map X).thenMap
    (congrArg (fun map => map.map X) (single B).describes)

/-- Both actual vertical paths are compared on their full result and
    clock frame before the shared signed guard is evaluated. -/
def rule : Rule (entry B) (motion B) where
  profile := Clock
  input := sharedInput B
  parameter := parameter B
  face := clockGuard
  result := result B
  boundary := boundary B
  describes := boundary_over B

variable {B} (X : Model B)

theorem compiled_clock {d : Nat} (point : ((rule B).input.space X).At d) :
    ((rule B).parameter.map X).apply point =
      ((SignatureNativeCompiledVerticalTower.parameter B).map X).apply point.val.2 :=
  shared_clock X point

/-- The clock equality is still the original field of the raw
    compatibility witness at any stage, independently of fibrancy. -/
theorem raw_clock {T : Object (index X)} {d : Nat} (point : ((sharedRaw X).obj T).total.At d) :
    point.val.1.2 = point.val.2.2 :=
  (congrFun point.property FramePart.clock).symm

theorem raw_result {T : Object (index X)} {d : Nat} (point : ((sharedRaw X).obj T).total.At d) :
    ((row X).obj T).project.apply point.val.1 = ((row X).obj T).project.apply point.val.2 :=
  (congrFun point.property FramePart.result).symm

def rawParameter : Parameter (sharedRaw X) Clock where
  map _ := ⟨fun point => point.val.1.2, fun _ _ => rfl⟩
  natural _ := rfl

abbrev rawGuard := guard (sharedRaw X) (rawParameter X) clockGuard

def rawFirstGuard (T : Object (index X)) : Move ((rawGuard X).obj T) ((withClocks ClockBoundary).obj T) :=
  ⟨⟨fun point => (point.val.val.1.1, ⟨point.val.val.1.2, point.property⟩), fun _ _ => rfl⟩, rfl⟩

def rawBoundary (T : Object (index X)) : Move ((rawGuard X).obj T) T :=
  (rawFirstGuard X T).thenDo (SignatureNativePrefixVerticalPathTower.boundary T)

theorem rawBoundary_natural {T U : Object (index X)} (f : Move T U) :
    ((rawGuard X).map f).val.thenMap (rawBoundary X U).val = (rawBoundary X T).val.thenMap f.val :=
  Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply ((rawFirstGuard X T).val.apply point))
      (SignatureNativePrefixVerticalPathTower.boundary_natural f)

def arityChart : ArityChart (rule B) X (rawParameter X) :=
  SliceShapeChart.toArityChart (rule B) (rawParameter X) (sharedChart X) rfl

private abbrev guards :=
  SignatureNativeGeneratedCompiledTower.guardIso (rule B) X (rawParameter X) (arityChart X)

private abbrev original := SignatureNativeCompiledVerticalTower.firstChart X

private theorem first_guard_reads {d : Nat}
    (point : (SignatureNativeCompiledAttachmentTower.rawGuard (rule B) X).total.At d) :
    (original X).guards.forward.apply (((firstGuard B).map X).apply point) =
      (rawFirstGuard X (seed X)).val.apply ((guards X).forward.apply point) := by
  let selected := ((firstGuard B).map X).apply point
  have named : ((SignatureNativeCompiledVerticalTower.theory X).includeGuard (seed X)).val.apply
        ((original X).guards.forward.apply selected) = ((arityChart X).cells.forward.apply point.val).val.1 :=
    (congrArg (fun map => map.apply selected) (original X).onGuard).symm
  exact Prod.ext (congrArg (fun pair : ((row X).obj (seed X)).total.At d => pair.1) named)
    (Subtype.ext (congrArg (fun pair : ((row X).obj (seed X)).total.At d => pair.2) named))

theorem boundary_reads :
    (rule B).boundary.map X = (guards X).forward.thenMap (rawBoundary X (seed X)).val := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (fun map => map.apply (((firstGuard B).map X).apply point)) (original X).onBoundary).trans
    (congrArg (SignatureNativePrefixVerticalPathTower.boundary (seed X)).val.apply (first_guard_reads X point))

abbrev theory := SignatureNativeGeneratedCompiledTower.theory (rule B) X (rawParameter X)
  (sharedRecipe X) (rawBoundary X) (rawBoundary_natural X)

def firstChart : FirstStageChart (rule B) X (theory X) :=
  SignatureNativeGeneratedCompiledTower.firstChart (rule B) X (rawParameter X) (arityChart X)
    (sharedRecipe X) (rawBoundary X) (rawBoundary_natural X) (boundary_reads X)

variable {O : OrdinalShape.{u}} (start : O.Index) (noLast : ∀ i, ∃ j, O.before i j)

abbrev history := SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.history
  (O := O) (theory X) (firstChart X).stage start

/-- Complete the actual compiled shared-clock tower. Its original
    two continuity conditions use the generated compatibility recipe
    over the full result and clock frame. -/
def completion : (history X start).Complete :=
  SignatureNativeGeneratedCompiledTower.completion (rule B) X (rawParameter X) (arityChart X)
    (sharedRecipe X) (rawBoundary X) (rawBoundary_natural X) (boundary_reads X)
    start noLast (sharedBounds X)

end
end NatCubical.Glue.Sections.SignatureNativeCompiledSharedClockTower
