import CubicalSignatureNativeWrittenRawBoundaryCompiler
import CubicalSignatureNativeCompiledPairedVerticalMaps
import CubicalSignatureNativeRawCubicalArityActions

namespace NatCubical.Glue.Sections.SignatureNativeSignedPairedVerticalBoundary

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model)
open SignatureNativeCompiledPairedVerticalTower (rule rawInput rawParameter rawBoundary arityChart index generated toIndex bounds)
open SignatureNativePrefixSignedClockSystems (single single_holds)
open SignatureNativeClockEndpoints (clockGuard_iff readSign readSign_end)
open SignatureNativePathInputRule (Clock clockGuard)
open SignatureNativePathInputExactness (verticalEndpoint)
open SignatureNativePrefixRecursiveCellTower (Object)
open SignatureNativePrefixRecursiveFixedGuards (guard signature)
open SignatureNativeGuardRelativeAlgebraMaps (GuardedAction)
open SignatureNativeRecursiveAlgebraMapSpaces (StrictMaps)
open SignatureNativeRecursiveAlgebraMapSpaces (ArityAction variableAction verticalAction parameterAction)
open SignatureNativePrefixRawArityMonos (Comparison variableArity vertical)
open SignatureNativePrefixResolutionDescent (Cover)
open SignatureNativeRawBoundaryExpressions (thenMap fromGuard compatibleLeft withoutParameter endpoint)
open SignatureNativeRawBoundaryDescent (Overlap assemble)
open SignatureNativeRawCubicalBoundaryActions (Respects Stable guardAction guardedAction respects_composite)
open SignatureNativeRawCubicalArityActions (compatibleAction compatibleLeft_respects result_respects
  fromGuard_respects withoutParameter_respects endpoint_respects)
open SignatureNativeGeneratedCompiledTower (guardIso)
open SignatureNativeCompiledVerticalTower (entry)
open SignatureNativeCompiledAttachmentTower (rawSeed)
open PrincipalMatching (OrdinalShape)
open RelativeMapHomotopy (endPosition)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

private theorem cover : Cover clockGuard.{u} single.{u} :=
  ⟨fun {_} (clock : Clock.{u}.At _) => (clockGuard_iff.{u} clock.down).trans
    ⟨fun ⟨side, reads⟩ => ⟨side, (single_holds.{u} side clock).mpr reads⟩,
      fun ⟨side, active⟩ => ⟨side, (single_holds.{u} side clock).mp active⟩⟩⟩

variable (A : Context.{u})

/-- Each written face uses just the first original input's selected
    endpoint. Its raw naturality comes from these typed projections. -/
def sideExpr (side : Bool) : Comparison (guard (rawInput A) (rawParameter A) (single side)) (variableArity A) :=
  thenMap (fromGuard (rawParameter A) (single side))
    (thenMap (compatibleLeft (toIndex A) (toIndex A)) (thenMap (withoutParameter vertical Clock) (endpoint side)))

private theorem disjoint_or_same : Overlap (rawParameter A) (sideExpr A) := by
  intro left right X d point first second
  let clock := point.val.1.2
  have exactEnds : endPosition (e := d) left = endPosition (e := d) right :=
    ((single_holds left clock).mp first).symm.trans ((single_holds right clock).mp second)
  have same := (readSign_end left).symm.trans ((congrArg readSign exactEnds).trans (readSign_end right))
  cases same
  rfl

abbrev assembled := assemble (rawParameter A) (sideExpr A) cover (disjoint_or_same A)

private theorem natural_boundary (X : Object A) : (assembled A).value X = rawBoundary A X := by
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  let clock := point.val.val.1.2
  obtain ⟨side, selected⟩ := (cover.visible clock).mp point.property
  let read : ((guard (rawInput A) (rawParameter A) (single side)).obj X).total.At d := ⟨point.val, selected⟩
  have reads := congrArg (fun map => (map.value X).val.apply read)
    (SignatureNativeRawBoundaryDescent.reads_face (rawParameter A) (sideExpr A) cover (disjoint_or_same A) side)
  have named := (single_holds side clock).mp selected
  have sign : readSign clock.down = side := (congrArg readSign named).trans (readSign_end side)
  exact reads.trans (congrArg (fun which => (verticalEndpoint X.project which).apply point.val.val.1.1) sign.symm)

variable {B : Context.{u}} (X : Model B)

private abbrev output := (index X)

private theorem assembled_natural {R : Context.{u}} {T U : Object R}
    (move : SignatureNativePrefixRecursiveCellTower.Move T U) :
    ((guard (rawInput R) (rawParameter R) clockGuard).map move).val.thenMap
      ((assembled R).value U).val = ((assembled R).value T).val.thenMap move.val :=
  (congrArg Subtype.val ((assembled R).natural move)).symm

/-- Both original signed clauses give the exact compiled boundary,
    checked as two separate raw expressions and glued over their cover. -/
theorem compiled_reads : (rule B).boundary.map X =
    (guardIso (rule B) X (rawParameter (output X)) (arityChart X)).forward.thenMap
      ((assembled (output X)).value (rawSeed (entry := entry B) X)).val :=
  (SignatureNativeCompiledPairedVerticalTower.boundary_reads X).trans
    (congrArg (fun move => (guardIso (rule B) X (rawParameter (output X)) (arityChart X)).forward.thenMap move.val)
      (natural_boundary (output X) (rawSeed (entry := entry B) X)).symm)

abbrev theory := SignatureNativeGeneratedCompiledTower.theory (rule B) X (rawParameter (output X))
  (generated (output X)) (assembled (output X)).value assembled_natural

private theorem change_boundary (R : Context.{u}) {first next : ∀ T,
    SignatureNativePrefixRecursiveCellTower.Move ((guard (rawInput R) (rawParameter R) clockGuard).obj T) T}
    (firstNatural : ∀ {T U : Object R} (move : SignatureNativePrefixRecursiveCellTower.Move T U),
      ((guard (rawInput R) (rawParameter R) clockGuard).map move).val.thenMap (first U).val = (first T).val.thenMap move.val)
    (nextNatural : ∀ {T U : Object R} (move : SignatureNativePrefixRecursiveCellTower.Move T U),
      ((guard (rawInput R) (rawParameter R) clockGuard).map move).val.thenMap (next U).val = (next T).val.thenMap move.val)
    (same : first = next) :
    signature (rawInput R) (rawParameter R) clockGuard first firstNatural (generated R).mono =
      signature (rawInput R) (rawParameter R) clockGuard next nextNatural (generated R).mono := by
  cases same
  rfl

theorem theory_eq : theory X = SignatureNativeCompiledPairedVerticalTower.theory X :=
  change_boundary (output X) assembled_natural (SignatureNativeCompiledPairedVerticalTower.rawBoundary_natural (output X))
    (funext (natural_boundary (output X)))

private abbrev rowAction {R : Context.{u}} := parameterAction (verticalAction (A := R)) Clock

private def pairAction (R : Context.{u}) : ArityAction (rawInput R) :=
  compatibleAction (toIndex R) (toIndex R) rowAction rowAction (result_respects rowAction) (result_respects rowAction)

private theorem pair_stable (R : Context.{u}) : Stable (rawParameter R) (pairAction R) := by
  intro T U d cube e point clock
  rfl

private theorem checked_side (R : Context.{u}) (side : Bool) :
    Respects (sideExpr R side) (guardAction (pairAction R) (rawParameter R) (pair_stable R) (single side)) variableAction :=
  respects_composite (fromGuard_respects (pairAction R) (rawParameter R) (single side) (pair_stable R))
    (respects_composite (compatibleLeft_respects (toIndex R) (toIndex R) rowAction rowAction
      (result_respects rowAction) (result_respects rowAction))
      (respects_composite (withoutParameter_respects verticalAction) (endpoint_respects side)))

/-- Both signed expressions generate the guarded mapping action by
    their own projections, endpoints, and the original overlap. -/
def action : GuardedAction (theory X) :=
  guardedAction (pairAction (output X)) (rawParameter (output X)) (pair_stable (output X)) cover
    (sideExpr (output X)) (disjoint_or_same (output X)) (generated (output X)).mono (checked_side (output X))

variable {O : OrdinalShape.{u}} (start : O.Index) (noLast : ∀ i, ∃ j, O.before i j)

/-- Complete the actual checked paired rule from its two typed face
    expressions, using their generated natural raw boundary. -/
def completion := SignatureNativeGeneratedCompiledTower.completion (rule B) X (rawParameter (output X)) (arityChart X)
  (generated (output X)) (assembled (output X)).value assembled_natural (compiled_reads X) start noLast (bounds (output X))

variable {start} (least : ∀ stage, O.atOrBefore start stage)

def mappingIso (target : SignatureNativePrefixRecursiveCellTower.Algebra (theory X)) :
    Iso (StrictMaps (action X).input (completion X start noLast).algebra target)
      ((SignatureNativeGeneratedCompiledTower.firstChart (rule B) X (rawParameter (output X)) (arityChart X)
        (generated (output X)) (assembled (output X)).value assembled_natural (compiled_reads X)).AttachmentCubes (action X) target) :=
  SignatureNativeGeneratedCompiledTower.mappingIso (rule B) X (rawParameter (output X)) (arityChart X)
    (generated (output X)) (assembled (output X)).value assembled_natural (compiled_reads X)
    start noLast (bounds (output X)) least (action X) target

end
end NatCubical.Glue.Sections.SignatureNativeSignedPairedVerticalBoundary
