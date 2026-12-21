import CubicalSignatureNativeIndexedGeneratedTower
import CubicalSignatureNativeRawGuardedBoundaryFrontend
import CubicalSignatureNativeRawValueReads
import CubicalSignatureNativeWrittenBinderCharts
import CubicalSignatureNativeRawCubicalBoundaryActions

namespace NatCubical.Glue.Sections.SignatureNativeAcceptedExpressionGuards

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCheckedEndpointBoundaries (Target Clause Evidence Available LexicalAgree cover same_written ValueRead)
open SignatureNativePrefixResolutionDescent (Guard enter)
open SignatureNativePrefixRuleCompilation (guardInclusion)
open SignatureNativeRawGuardedBoundaryFrontend (WrittenFace AtFace FaceResolver checkFace_replays checkFaces Compiled Origins)
open SignatureNativeRawValueReads (Realization)
open SignatureNativeWrittenBinderCharts (SiteChart)
open SignatureNativeGeneratedCompiledTower (ArityChart guardIso)
open SignatureNativeIndexedGeneratedTower (GeneratedRule)
open SignatureNativeCompiledAttachmentTower (rawSeed rawBoundary)
open SignatureNativeRawBoundaryExpressions (thenMap fromGuard)
open SignatureNativeRecursiveAlgebraMapSpaces (ArityAction variableAction)
open SignatureNativeGuardRelativeAlgebraMaps (GuardedAction)
open SignatureNativeRawCubicalBoundaryActions (Respects Stable guardAction)
open SignatureKaposiKovacsDisplayedReflexiveMethodSource.MethodSource (instDecidableEqRawTerm)

universe u

noncomputable section

attribute [local instance] instDecidableEqRawTerm

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {declared source : RawTerm}
  (target : Target entry host site declared) (value : ValueRead motion host site source) (index : value.index = target.index)

def written (source : RawTerm) (guards : List (Guard scope.base)) : List (WrittenFace scope.base) :=
  guards.map fun guard => ⟨guard, source⟩

private abbrev restricted (guard : Guard scope.base) : AtFace (motion := motion) target ⟨guard, source⟩ where
  read := {
    lexical := value.lexical
    checked := value.checked
    code := value.code
    member := value.member
    erased := value.erased
    native := (guardInclusion site.input site.parameter guard).thenMap value.native
    observes X := congrArg ((guardInclusion site.input site.parameter guard).map X).thenMap (value.observes X) }
  index := congrArg (guardInclusion site.input site.parameter guard).thenMap index

/-- Query the actual checked expression at the original guard and
    reject any spelling besides the original raw term. -/
def lookup : FaceResolver (motion := motion) target := fun face =>
  if h : face.value = source then
    some (show AtFace (motion := motion) target face from by
      rcases face with ⟨guard, word⟩
      cases h
      exact restricted target value index guard)
  else none

private theorem lookup_reads (guard : Guard scope.base) :
    lookup target value index ⟨guard, source⟩ = some (restricted target value index guard) := by
  simp only [lookup, ↓reduceDIte]

private def corners (first next : Clause target motion) : Option (Evidence first next) := none

variable (admitted : host.identity.converts value.code target.code.name)

private def chosen (guard : Guard scope.base) : Clause target motion :=
  Clause.ofRead guard (restricted target value index guard).read admitted (restricted target value index guard).index

private abbrev clauses (guards : List (Guard scope.base)) := guards.map (chosen target value index admitted)

private theorem origins (guards : List (Guard scope.base)) :
    Origins target motion (written source guards) (clauses target value index admitted guards) := by
  induction guards with
  | nil => exact .nil
  | cons _ _ tail => exact .cons ⟨rfl, rfl⟩ tail

private theorem selected (guards : List (Guard scope.base)) :
    checkFaces target (lookup target value index) (written source guards) =
      some ⟨clauses target value index admitted guards, origins target value index admitted guards⟩ := by
  induction guards with
  | nil => rfl
  | cons guard rest tail =>
    change checkFaces target (lookup target value index) (⟨guard, source⟩ :: written source rest) = _
    simp only [checkFaces, lookup_reads, Option.bind_eq_bind, Option.bind_some,
      checkFace_replays target _ (restricted target value index guard) admitted, tail]
    rfl

private theorem clause_source (guards : List (Guard scope.base)) (i : Fin (clauses target value index admitted guards).length) :
    ((clauses target value index admitted guards).get i).written = source := by
  simp only [clauses, List.get_eq_getElem, List.getElem_map]
  rfl

private theorem shared_spelling (guards : List (Guard scope.base)) (i j : Fin (clauses target value index admitted guards).length) :
    ((clauses target value index admitted guards).get i).written = ((clauses target value index admitted guards).get j).written :=
  (clause_source target value index admitted guards i).trans (clause_source target value index admitted guards j).symm

/-- The actual finite result, obtained by rechecking the original term
    at each written face. Shared original spelling supplies the overlap. -/
def compiled (guards : List (Guard scope.base)) : Compiled (motion := motion) target (written source guards) where
  checked := clauses target value index admitted guards
  origins := origins target value index admitted guards
  overlap := List.pairwise_iff_getElem.mpr fun i j first next _ =>
    same_written _ _ (shared_spelling target value index admitted guards ⟨i, first⟩ ⟨j, next⟩)

theorem compile_exact (guards : List (Guard scope.base)) :
    SignatureNativeRawGuardedBoundaryFrontend.compile target (lookup target value index) (corners target) (written source guards) =
      some (compiled target value index admitted guards) :=
  SignatureNativeRawGuardedBoundaryFrontend.compile_replays target (lookup target value index) (corners target)
    (compiled target value index admitted guards) (selected target value index admitted guards)
    (List.pairwise_iff_getElem.mpr fun i j first next _ =>
      Or.inl (shared_spelling target value index admitted guards ⟨i, first⟩ ⟨j, next⟩))

variable (guards : List (Guard scope.base))

abbrev rule := (compiled target value index admitted guards).native

def originalLabel (i : Fin (compiled target value index admitted guards).checked.length) : Fin guards.length :=
  ⟨i.val, ((compiled target value index admitted guards).origins.length.trans (List.length_map _)) ▸ i.isLt⟩

/-- The exact guard label and original expression survive the actual
    checker, including either operand of an original application. -/
theorem original (i : Fin (compiled target value index admitted guards).checked.length) :
    ((compiled target value index admitted guards).checked.get i).face = guards.get (originalLabel target value index admitted guards i) ∧
      ((compiled target value index admitted guards).checked.get i).written = source := by
  have read := (compiled target value index admitted guards).original i
  simpa only [written, originalLabel, List.get_eq_getElem, List.getElem_map] using read

private theorem clause_native (i : Fin (compiled target value index admitted guards).checked.length) :
    let piece := (compiled target value index admitted guards).checked.get i
    piece.read.native = (guardInclusion site.input site.parameter piece.face).thenMap value.native := by
  let valid (piece : Clause target motion) :=
    piece.read.native = (guardInclusion site.input site.parameter piece.face).thenMap value.native
  change valid ((clauses target value index admitted guards).get i)
  obtain ⟨guard, _, found⟩ := List.mem_map.mp (List.get_mem (clauses target value index admitted guards) i)
  rw [← found]
  rfl

/-- The actual installed boundary at every original label is the
    restriction of the expression selected by the source checker. -/
theorem reads_value (i : Fin (compiled target value index admitted guards).checked.length) :
    (enter site.parameter (cover (compiled target value index admitted guards).checked) i).thenMap
        (rule target value index admitted guards).boundary =
      (guardInclusion site.input site.parameter ((compiled target value index admitted guards).checked.get i).face).thenMap value.native :=
  ((compiled target value index admitted guards).reads i).trans (clause_native target value index admitted guards i)

variable (X : P.models.Obj) (arity : SiteChart site target.index (rawSeed (entry := entry) X))
  (interpreted : Realization X value arity.comparison.cells.forward)

private def arityChart : ArityChart (rule target value index admitted guards) X arity.parameter :=
  ⟨arity.comparison.cells, arity.comparison.result, arity.profile⟩

private abbrev raw := thenMap (fromGuard arity.parameter (rule target value index admitted guards).face) interpreted.expression

private theorem boundary_reads :
    (rawBoundary (rule target value index admitted guards) X).val =
      (guardIso (rule target value index admitted guards) X arity.parameter (arityChart target value index admitted guards X arity)).forward.thenMap
        ((raw target value index admitted guards X arity interpreted).value (rawSeed (entry := entry) X)).val := by
  apply Map.equal_of_apply_eq
  intro d point
  let result := compiled target value index admitted guards
  obtain ⟨i, active⟩ := ((cover result.checked).visible ((site.parameter.map X).apply point.val)).mp point.property
  have selected := congrArg (fun map => (map.map X).apply ⟨point.val, active⟩) (result.reads i)
  have actual := congrArg (fun map => (map.map X).apply ⟨point.val, active⟩) (clause_native target value index admitted guards i)
  exact selected.trans (actual.trans (congrArg (fun map => map.apply point.val) interpreted.agrees).symm)

/-- Pass the original compiled rule directly to the indexed completion.
    Each guarded value is the restriction of the original whole raw
    interpretation, including for application terms. -/
def generated : GeneratedRule (rule target value index admitted guards) X where
  input := arity.arity
  arity := arity.generated
  parameter := arity.parameter
  chart := arityChart target value index admitted guards X arity
  boundary := (raw target value index admitted guards X arity interpreted).value
  natural f := (congrArg Subtype.val ((raw target value index admitted guards X arity interpreted).natural f)).symm
  reads := boundary_reads target value index admitted guards X arity interpreted

/-- A cubically natural interpretation of the original whole term
    induces the guarded action for the actual compiled rule. -/
def action (input : ArityAction arity.arity) (stable : Stable arity.parameter input)
    (checked : Respects interpreted.expression input variableAction) :
    GuardedAction (generated target value index admitted guards X arity interpreted).theory where
  input := input
  guard := guardAction input arity.parameter stable (rule target value index admitted guards).face
  include_natural _ := rfl
  boundary_natural cube := Subtype.ext (Map.equal_of_apply_eq fun point => checked cube point.1.val point.2)

end
end NatCubical.Glue.Sections.SignatureNativeAcceptedExpressionGuards
