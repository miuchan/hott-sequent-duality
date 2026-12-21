import CubicalSignatureNativeLocalBoundaryPresentation
import CubicalSignatureNativePrefixGuardedEndpointSource

namespace NatCubical.Glue.Sections.SignatureNativeRawGuardedBoundaryFrontend

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions projection)
open SignatureNativePrefixCheckedBoundaries (onFace)
open SignatureNativePrefixCheckedEndpointBoundaries
  (Target ValueRead Clause Evidence Available LexicalAgree full faces cover rule source_reads)
open SignatureNativePrefixResolutionDescent (Guard enter)
open SignatureNativePrefixRuleCompilation (guardInclusion)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixGuardedEndpointSource (Boundary)
open SignatureLexicalChartReindex (observeMember)
open SignatureNativePrefixCheckedBoundaryCech (FaceCheck)
open SignatureNativeGlobalCrossReplay (Rechecks)
open SignatureNativeCompiledBoundaryComparison (Presentation)

universe u

noncomputable section

/-- A written clause keeps its actual guard and original unannotated
    member syntax. -/
structure WrittenFace (K : Context.{u}) where
  guard : Guard K
  value : RawTerm

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {declared : RawTerm}
  (target : Target entry host site declared)

/-- The semantic read is queried at the original written guard. Its
    required fibre index is the declared result at that original input. -/
structure AtFace (source : WrittenFace scope.base) where
  read : ValueRead motion host (onFace site source.guard) source.value
  index : read.index = (guardInclusion site.input site.parameter source.guard).thenMap target.index

/-- Use the host's original conversion test on the actual erased code
    found at the written face. The selected component keeps its spelling. -/
def checkFace (source : WrittenFace scope.base) (actual : AtFace (motion := motion) target source) :
    Option {clause : Clause target motion // clause.face = source.guard ∧ clause.written = source.value} :=
  letI := host.identity.decide actual.read.code target.code.name
  if accepted : host.identity.converts actual.read.code target.code.name then
    some ⟨Clause.ofRead (target := target) source.guard actual.read accepted actual.index, rfl, rfl⟩
  else none

theorem checkFace_exact (source : WrittenFace scope.base) (actual : AtFace (motion := motion) target source) :
    (checkFace target source actual).isSome ↔ host.identity.converts actual.read.code target.code.name := by
  unfold checkFace
  split <;> simp_all

theorem checkFace_replays (source : WrittenFace scope.base) (actual : AtFace (motion := motion) target source)
    (accepted : host.identity.converts actual.read.code target.code.name) :
    checkFace target source actual = some ⟨Clause.ofRead (target := target) source.guard actual.read accepted actual.index, rfl, rfl⟩ := by
  unfold checkFace
  split
  · rfl
  · contradiction

abbrev FaceResolver := ∀ source : WrittenFace scope.base, Option (AtFace (motion := motion) target source)

abbrev Origin (source : WrittenFace scope.base) (clause : Clause target motion) : Prop :=
  clause.face = source.guard ∧ clause.written = source.value

inductive Origins (target : Target entry host site declared) (motion : Motions entry) :
    List (WrittenFace scope.base) → List (Clause target motion) → Prop where
  | nil : Origins target motion [] []
  | cons {source clause written checked} : Origin target source clause → Origins target motion written checked →
      Origins target motion (source :: written) (clause :: checked)

namespace Origins

variable {target} {written : List (WrittenFace scope.base)} {checked : List (Clause target motion)}
  (links : Origins target motion written checked)

include links in
theorem length : checked.length = written.length := by
  induction links with
  | nil => rfl
  | cons _ _ next => exact congrArg Nat.succ next

theorem get (i : Fin checked.length) :
    Origin target (written.get ⟨i.val, links.length ▸ i.isLt⟩) (checked.get i) := by
  induction links with
  | nil => exact Fin.elim0 i
  | cons head tail ih =>
    cases i using Fin.cases with
    | zero => exact head
    | succ index => exact ih index

end Origins

variable (lookup : FaceResolver (motion := motion) target)

/-- Visit the original clauses in order and keep the exact correspondence
    between every emitted native clause and its written argument. -/
def checkFaces : (written : List (WrittenFace scope.base)) →
    Option {checked : List (Clause target motion) // Origins target motion written checked}
  | [] => some ⟨[], .nil⟩
  | source :: rest => do
    let actual ← lookup source
    let head ← checkFace target source actual
    let tail ← checkFaces rest
    return ⟨head.val :: tail.val, .cons head.property tail.property⟩

theorem checkFaces_length {written : List (WrittenFace scope.base)}
    (result : {checked : List (Clause target motion) // Origins target motion written checked}) :
    result.val.length = written.length := result.property.length

variable (corners : ∀ left right : Clause target motion, Option (Evidence left right))

structure Compiled (written : List (WrittenFace scope.base)) where
  checked : List (Clause target motion)
  origins : Origins target motion written checked
  overlap : checked.Pairwise LexicalAgree

/-- Check faces and their actual intersections before installing the
    finite guard union. No whole boundary map is supplied to the checker. -/
def compile (written : List (WrittenFace scope.base)) : Option (Compiled (motion := motion) target written) := do
  let result ← checkFaces target lookup written
  match SignatureNativePrefixCheckedEndpointBoundaries.check corners result.val with
  | none => none
  | some overlap => some ⟨result.val, result.property, overlap.down⟩

theorem compile_exact (written : List (WrittenFace scope.base)) :
    (compile target lookup corners written).isSome ↔
      ∃ result, checkFaces target lookup written = some result ∧ result.val.Pairwise (Available corners) := by
  unfold compile
  cases found : checkFaces target lookup written with
  | none => simp
  | some result =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq, exists_eq_left']
    rw [← SignatureNativePrefixCheckedEndpointBoundaries.check_exact corners result.val]
    cases SignatureNativePrefixCheckedEndpointBoundaries.check corners result.val <;> rfl

theorem compile_replays {written : List (WrittenFace scope.base)} (compiled : Compiled (motion := motion) target written)
    (selected : checkFaces target lookup written = some ⟨compiled.checked, compiled.origins⟩)
    (available : compiled.checked.Pairwise (Available corners)) :
    compile target lookup corners written = some compiled := by
  have checked := (SignatureNativePrefixCheckedEndpointBoundaries.check_exact corners compiled.checked).mpr available
  obtain ⟨found, same⟩ := Option.isSome_iff_exists.mp checked
  rw [compile, selected, Option.bind_eq_bind, Option.bind_some, same]

namespace Compiled

variable {target} {written : List (WrittenFace scope.base)} (result : Compiled (motion := motion) target written)

abbrev native := rule result.checked result.overlap

theorem reads (i : Fin result.checked.length) :
    (enter site.parameter (cover result.checked) i).thenMap result.native.boundary = (result.checked.get i).read.native :=
  source_reads result.checked result.overlap i

theorem original (i : Fin result.checked.length) :
    let j : Fin written.length := ⟨i.val, result.origins.length ▸ i.isLt⟩
    (result.checked.get i).face = (written.get j).guard ∧ (result.checked.get i).written = (written.get j).value :=
  result.origins.get i

private theorem overlap_at (i j : Fin result.checked.length) : LexicalAgree (result.checked.get i) (result.checked.get j) := by
  have checked := List.pairwise_iff_getElem.mp result.overlap
  rcases Nat.lt_trichotomy i.val j.val with earlier | equal | later
  · intro d point first next
    exact checked i.val j.val i.isLt j.isLt earlier point first next
  · cases Fin.ext equal
    intro d point first next
    rfl
  · intro d point first next
    exact (checked j.val i.val j.isLt i.isLt later point next first).symm

variable (rechecks : ∀ i : Fin result.checked.length, Rechecks (FaceCheck.originalRead (result.checked.get i)))

/-- Independent rechecks on the original guards and corners supply a
    presentation of the very rule returned by the finite checker. -/
def presentation : Presentation (motion := motion) target (full result.checked) (Fin result.checked.length) :=
  SignatureNativeLocalBoundaryPresentation.generateOfLexical (fun i => result.checked.get i) rechecks _
    (cover result.checked) result.overlap_at

theorem presentation_boundary : (result.presentation rechecks).rule.boundary = result.native.boundary := by
  let presented := result.presentation rechecks
  apply SignatureNativePrefixResolutionDescent.ext site.parameter presented.cover
  intro i
  exact (SignatureNativePrefixCheckedBoundaryCech.reads presented.clauses (full result.checked)
    presented.cover presented.recheck presented.corners i).trans (result.reads i).symm

end Compiled

section Installation

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {site : Site P.paths scope} {code : RawTerm} (meaning : Meaning host site code) (motion : Motions meaning.endpoint)

def formedTarget : Target meaning.endpoint host site code where
  code := meaning.code
  checked := meaning.checked
  index := Morphism.id site.input
  names _ := (Russell.classify_decodeFibrant _).symm

/-- The same already interpreted section can be read on any actual
    written face, retaining its original whole motion and lexical name. -/
def sectionOnFace {source : RawTerm} (guard : Guard scope.base) (value : ValueRead motion host site source)
    (sectionAt : value.index = Morphism.id site.input) :
    AtFace (motion := motion) (formedTarget meaning) ⟨guard, source⟩ where
  read := {
    lexical := value.lexical
    checked := value.checked
    code := value.code
    member := value.member
    erased := value.erased
    native := (guardInclusion site.input site.parameter guard).thenMap value.native
    observes X := congrArg ((guardInclusion site.input site.parameter guard).map X).thenMap (value.observes X) }
  index := congrArg (guardInclusion site.input site.parameter guard).thenMap sectionAt

variable {written : List (WrittenFace scope.base)}
  (checked : Compiled (motion := motion) (formedTarget meaning) written)

/-- Install the union guard of the checked clauses on the actual
    declared result family, using the original input projection. -/
def boundary : Boundary meaning motion where
  profile := scope.base
  parameter := site.parameter
  face := checked.native.face
  value := checked.native.boundary
  over := checked.native.describes.trans (Morphism.ext rfl)

theorem boundary_reads (i : Fin checked.checked.length) :
    (enter site.parameter (cover checked.checked) i).thenMap (boundary meaning motion checked).value =
      (checked.checked.get i).read.native := checked.reads i

end Installation

end
end NatCubical.Glue.Sections.SignatureNativeRawGuardedBoundaryFrontend
