import CubicalSignatureNativeGeneratedCompiledTower
import CubicalSignatureNativeCompiledVerticalTower

namespace NatCubical.Glue.Sections.SignatureNativeCompiledPairedVerticalTower

open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model)
open SignatureNativeCompiledVerticalTower (paths entry motion)
open SignatureNativePrefixExpressions (Shape Morphism external indices)
open SignatureNativePrefixArityLimits (pullback left right)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (total projection)
open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativePrefixRuleCompilation (guardShape guardInclusion)
open SignatureNativePathInputRule (Clock clockGuard)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor Algebra)
open SignatureNativePrefixRecursiveFixedGuards (Parameter guard)
open SignatureNativePrefixRawArityMonos (vertical parameterArity constantArity Comparison compatible)
open SignatureNativeGeneratedRawArities (Generated)
open SignatureNativeGeneratedCompiledTower (ArityChart)
open SignatureNativeCompiledAttachmentTower (FirstStageChart rawSeed rawCell rawAttached seedLeg cellLeg)
open SignatureNativePrefixVerticalPathTower (withClocks ClockBoundary)
open SignatureNativeGuardRelativeAlgebraMaps (GuardedAction)
open SignatureNativeRecursiveAlgebraMapSpaces (StrictMaps)
open PrincipalMatching (OrdinalShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable (B : Context.{u})

private abbrev verticalResult := SignatureNativeCompiledVerticalTower.result B

/-- The two written vertical paths retain both entire cubes and both
    clocks, with one common value in the declared result index. -/
abbrev input : Shape (paths B) := pullback (verticalResult B) (verticalResult B)

abbrev first : Morphism (input B) (SignatureNativeCompiledVerticalTower.input B) :=
  left (verticalResult B) (verticalResult B)

abbrev second : Morphism (input B) (SignatureNativeCompiledVerticalTower.input B) :=
  right (verticalResult B) (verticalResult B)

abbrev parameter : Morphism (input B) (external (paths B) Clock) :=
  (first B).thenMap (SignatureNativeCompiledVerticalTower.parameter B)

abbrev result : Morphism (input B) (indices (paths B)) :=
  (first B).thenMap (verticalResult B)

private abbrev single := SignatureNativeCompiledVerticalTower.rule B
private abbrev guarded := guardShape (input B) (parameter B) clockGuard

/-- The first clock governs the boundary. Projecting the guarded pair
    preserves the actual first path and all its signed restrictions. -/
def firstGuard : Morphism (guarded B) (single B).guard where
  map X := ⟨fun point => ⟨point.val.val.1, point.property⟩,
    fun point sub => Subtype.ext ((first B).map X |>.natural point.val sub)⟩
  natural f := Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun map => map.apply point.val) ((first B).natural f))
  preserves f := Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun map => map.apply point.val) ((first B).preserves f))

def boundary : Morphism (guarded B) (total (entry B) (motion B)) :=
  (firstGuard B).thenMap (single B).boundary

private theorem boundary_over :
    (boundary B).thenMap (projection (entry B) (motion B)) =
      (guardInclusion (input B) (parameter B) clockGuard).thenMap (result B) := by
  apply Morphism.ext
  funext X
  exact congrArg ((firstGuard B).map X).thenMap (congrArg (fun map => map.map X) (single B).describes)

def rule : Rule (entry B) (motion B) where
  profile := Clock
  input := input B
  parameter := parameter B
  face := clockGuard
  result := result B
  boundary := boundary B
  describes := boundary_over B

section Raw

variable (A : Context.{u})

private abbrev indexObject : Object A := ⟨A, Map.identityMap A⟩
abbrev row : Endofunctor A := parameterArity vertical Clock

def toIndex : Comparison (row A) (constantArity (indexObject A)) where
  value X := ⟨(row A).obj X |>.project, rfl⟩
  natural f := Subtype.ext ((row A).map f).property.symm

abbrev rawInput : Endofunctor A := compatible (toIndex A) (toIndex A)

def rawParameter : Parameter (rawInput A) Clock where
  map _ := ⟨fun point => point.val.1.2, fun _ _ => rfl⟩
  natural _ := rfl

abbrev rawGuard := guard (rawInput A) (rawParameter A) clockGuard

def rawFirstGuard (T : Object A) : Move ((rawGuard A).obj T) ((withClocks ClockBoundary).obj T) :=
  ⟨⟨fun point => (point.val.val.1.1, ⟨point.val.val.1.2, point.property⟩), fun _ _ => rfl⟩, rfl⟩

def rawBoundary (T : Object A) : Move ((rawGuard A).obj T) T :=
  (rawFirstGuard A T).thenDo (SignatureNativePrefixVerticalPathTower.boundary T)

theorem rawBoundary_natural {T U : Object A} (f : Move T U) :
    ((rawGuard A).map f).val.thenMap (rawBoundary A U).val = (rawBoundary A T).val.thenMap f.val :=
  Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply ((rawFirstGuard A T).val.apply point))
      (SignatureNativePrefixVerticalPathTower.boundary_natural f)

def generated : Generated (rawInput A) :=
  .compare (toIndex A) (toIndex A) (.parameter .path Clock) (.parameter .path Clock) (.fixed (indexObject A))

theorem bounds {I : PrincipalMatching.DirectedStages.{u}} : (generated A).Bounds I :=
  ⟨True.intro, True.intro, True.intro⟩

end Raw

section FirstChart

variable {B} (X : Model B)

private abbrev seed := rawSeed (entry := entry B) X
private abbrev original := SignatureNativeCompiledVerticalTower.firstChart X
abbrev index := X.index.family.total

private theorem named_result {d : Nat} (point : ((SignatureNativeCompiledVerticalTower.input B).space X).At d) :
    ((row (index X)).obj (seed X)).project.apply ((original X).cells.forward.apply point) =
      ((verticalResult B).map X).apply point :=
  congrArg (fun map => map.apply point) (original X).result

private theorem read_result {d : Nat} (point : ((row (index X)).obj (seed X)).total.At d) :
    ((verticalResult B).map X).apply ((original X).cells.backward.apply point) =
      ((row (index X)).obj (seed X)).project.apply point :=
  (named_result X ((original X).cells.backward.apply point)).symm.trans
    (congrArg ((row (index X)).obj (seed X)).project.apply ((original X).cells.forward_backward point))

/-- Compare the actual typed compatibility with the generated raw
    comparison, using the original two complete vertical cell reads. -/
def cells : Iso (rawCell (rule B) X).total ((rawInput (index X)).obj (seed X)).total where
  forward := ⟨fun point => ⟨((original X).cells.forward.apply point.val.1, (original X).cells.forward.apply point.val.2),
    (named_result X point.val.2).trans (point.property.trans (named_result X point.val.1).symm)⟩,
    fun point sub => Subtype.ext (Prod.ext ((original X).cells.forward.natural point.val.1 sub)
      ((original X).cells.forward.natural point.val.2 sub))⟩
  backward := ⟨fun point => ⟨((original X).cells.backward.apply point.val.1, (original X).cells.backward.apply point.val.2),
    (read_result X point.val.2).trans (point.property.trans (read_result X point.val.1).symm)⟩,
    fun point sub => Subtype.ext (Prod.ext ((original X).cells.backward.natural point.val.1 sub)
      ((original X).cells.backward.natural point.val.2 sub))⟩
  backward_forward point := Subtype.ext (Prod.ext ((original X).cells.backward_forward point.val.1)
    ((original X).cells.backward_forward point.val.2))
  forward_backward point := Subtype.ext (Prod.ext ((original X).cells.forward_backward point.val.1)
    ((original X).cells.forward_backward point.val.2))

/-- Each coordinate retains its own external clock in the generated
    raw chart. The guard later uses the first clock only. -/
theorem clocks_read {d : Nat} (point : (rawCell (rule B) X).total.At d) :
    ((cells X).forward.apply point).val.1.2 = ((SignatureNativeCompiledVerticalTower.parameter B).map X).apply point.val.1 ∧
      ((cells X).forward.apply point).val.2.2 = ((SignatureNativeCompiledVerticalTower.parameter B).map X).apply point.val.2 :=
  ⟨rfl, rfl⟩

def arityChart : ArityChart (rule B) X (rawParameter (index X)) where
  cells := cells X
  result := Map.equal_of_apply_eq fun point => named_result X point.val.1
  profile := rfl

private abbrev guards :=
  SignatureNativeGeneratedCompiledTower.guardIso (rule B) X (rawParameter (index X)) (arityChart X)

private theorem first_guard_reads {d : Nat} (point : (SignatureNativeCompiledAttachmentTower.rawGuard (rule B) X).total.At d) :
    (original X).guards.forward.apply ((firstGuard B).map X |>.apply point) =
      (rawFirstGuard (index X) (seed X)).val.apply ((guards X).forward.apply point) := by
  let first := ((firstGuard B).map X).apply point
  have reads : ((SignatureNativeCompiledVerticalTower.theory X).includeGuard (seed X)).val.apply
        ((original X).guards.forward.apply first) = ((cells X).forward.apply point.val).val.1 :=
    (congrArg (fun map => map.apply first) (original X).onGuard).symm
  exact Prod.ext (congrArg (fun pair : ((row (index X)).obj (seed X)).total.At d => pair.1) reads)
    (Subtype.ext (congrArg (fun pair : ((row (index X)).obj (seed X)).total.At d => pair.2) reads))

theorem boundary_reads :
    (rule B).boundary.map X = (guards X).forward.thenMap (rawBoundary (index X) (seed X)).val := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (fun map => map.apply ((firstGuard B).map X |>.apply point)) (original X).onBoundary).trans
    (congrArg (SignatureNativePrefixVerticalPathTower.boundary (seed X)).val.apply (first_guard_reads X point))

abbrev theory := SignatureNativeGeneratedCompiledTower.theory (rule B) X (rawParameter (index X))
  (generated (index X)) (rawBoundary (index X)) (rawBoundary_natural (index X))

/-- The paired written rule generates its own result, clock, guard and
    first boundary chart at the original seed. -/
def firstChart : FirstStageChart (rule B) X (theory X) :=
  SignatureNativeGeneratedCompiledTower.firstChart (rule B) X (rawParameter (index X)) (arityChart X)
    (generated (index X)) (rawBoundary (index X)) (rawBoundary_natural (index X)) (boundary_reads X)

variable {O : OrdinalShape.{u}} (start : O.Index) (noLast : ∀ i, ∃ j, O.before i j)

abbrev history := SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.history
  (O := O) (theory X) (firstChart X).stage start

/-- The generated comparison supplies both continuity conditions for the
    actual paired-path tower. Its bounds are automatic. -/
def completion : (history X start).Complete :=
  SignatureNativeGeneratedCompiledTower.completion (rule B) X (rawParameter (index X)) (arityChart X)
    (generated (index X)) (rawBoundary (index X)) (rawBoundary_natural (index X)) (boundary_reads X)
    start noLast (bounds (index X))

end FirstChart

end
end NatCubical.Glue.Sections.SignatureNativeCompiledPairedVerticalTower
