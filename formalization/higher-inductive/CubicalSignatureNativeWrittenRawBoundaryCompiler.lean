import CubicalSignatureNativeRawBoundaryDescent
import CubicalSignatureNativeGeneratedCompiledTower
import CubicalSignatureNativeCompiledBoundaryComparison

namespace NatCubical.Glue.Sections.SignatureNativeWrittenRawBoundaryCompiler

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativePrefixCheckedEndpointBoundaries (Target Clause)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativeCompiledBoundaryComparison (Presentation)
open SignatureNativeCompiledAttachmentTower (FirstStageChart rawSeed rawGuard rawBoundary)
open SignatureNativeGeneratedCompiledTower (ArityChart guardIso)
open SignatureNativeGeneratedRawArities (Generated)
open SignatureNativePrefixRecursiveCellTower (Endofunctor)
open SignatureNativePrefixRecursiveFixedGuards (Parameter guard)
open SignatureNativePrefixRecursiveCellTower (Algebra)
open SignatureNativeRecursiveAlgebraMapSpaces (StrictMaps)
open SignatureNativeGuardRelativeAlgebraMaps (GuardedAction)
open PrincipalMatching (OrdinalShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)
open SignatureNativePrefixRawArityMonos (Comparison variableArity)
open SignatureNativeRawBoundaryDescent (Overlap assemble reads_face)
open SignatureLexicalChartReindex (observeMember)

universe u v

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {source : RawTerm}
  {target : Target entry host site source} {full : Guard scope.base} {I : Type v}
  (presentation : Presentation (motion := motion) target full I) (X : P.models.Obj)
  {F : Endofunctor (D.space X)} (parameter : Parameter F scope.base) (arityChart : ArityChart presentation.rule X parameter)

abbrev original := rawSeed (entry := entry) X

/-- Keep the original compiled arity and result while looking at the
    independently checked morphism on one written face. -/
private def faceRule (i : I) : Rule entry motion where
  profile := scope.base
  input := site.input
  parameter := site.parameter
  face := (presentation.clauses i).face
  result := target.index
  boundary := (presentation.clauses i).read.native
  describes := (presentation.clauses i).atIndex

private def faceChart (i : I) : ArityChart (faceRule presentation i) X parameter :=
  ⟨arityChart.cells, arityChart.result, arityChart.profile⟩

abbrev faceRead (i : I) := (guardIso (faceRule presentation i) X parameter (faceChart presentation X parameter arityChart i)).forward

variable (raw : ∀ i, Comparison (guard F parameter (presentation.clauses i).face) (variableArity (D.space X)))

/-- The raw expression output on a particular original written face. -/
def rawValue (i : I) : Map (rawGuard (faceRule presentation i) X).total (entry.family X).family.total :=
  (faceRead presentation X parameter arityChart i).thenMap ((raw i).value (original (entry := entry) X)).val

/-- At the original declared result, the independent lexical observation
    suffices to certify the raw expression as the actual compiled face. -/
theorem face_agrees (i : I)
    (checked : ∀ {d} (point : (rawGuard (faceRule presentation i) X).total.At d),
      (Russell.classifyTotal (entry.family X)).value.apply ((rawValue presentation X parameter arityChart raw i).apply point) =
        (observeMember (presentation.clauses i).selected).apply ((site.chart X).apply point.val)) :
    (presentation.clauses i).read.native.map X = rawValue presentation X parameter arityChart raw i := by
  apply Map.equal_of_apply_eq
  intro d point
  apply (Russell.classifyLift (entry.family X)).ext
  · have index := congrArg (fun map => (map.map X).apply point) (presentation.clauses i).atIndex
    have rawOver := congrArg (fun map => map.apply ((faceRead presentation X parameter arityChart i).apply point))
      ((raw i).value (original (entry := entry) X)).property
    exact index.trans (((congrArg (fun map => map.apply point.val) arityChart.result).symm).trans rawOver.symm)
  · exact ((presentation.clauses i).observes X point.val point.property).trans (checked point).symm

variable (overlap : Overlap parameter raw)

abbrev compiledBoundary := assemble parameter raw presentation.cover overlap

/-- Glue the checked raw clauses at the actual seed. The final boundary
    comparison follows from the original individual face maps, including
    the exact transport of their guard probes. -/
theorem boundary_reads
    (facesAgree : ∀ i, (presentation.clauses i).read.native.map X = rawValue presentation X parameter arityChart raw i) :
    (rawBoundary presentation.rule X).val = (guardIso presentation.rule X parameter arityChart).forward.thenMap
      ((compiledBoundary presentation X parameter raw overlap).value (original (entry := entry) X)).val := by
  apply SignatureNativeGeneratedCompiledTower.boundary_of_faces presentation.rule X parameter arityChart
    (compiledBoundary presentation X parameter raw overlap).value presentation.cover
  intro i
  have nativeRead := congrArg (fun move => move.map X)
    (SignatureNativePrefixCheckedBoundaryCech.reads presentation.clauses full presentation.cover presentation.recheck
      presentation.corners i)
  have rawRead := congrArg (fun compare => (compare.value (original (entry := entry) X)).val)
    (reads_face parameter raw presentation.cover overlap i)
  exact nativeRead.trans ((facesAgree i).trans (congrArg (faceRead presentation X parameter arityChart i).thenMap rawRead.symm))

variable (recipe : Generated F)

private theorem boundary_natural {T U : SignatureNativePrefixRecursiveCellTower.Object (D.space X)}
    (f : SignatureNativePrefixRecursiveCellTower.Move T U) :
    ((guard F parameter full).map f).val.thenMap ((compiledBoundary presentation X parameter raw overlap).value U).val =
      ((compiledBoundary presentation X parameter raw overlap).value T).val.thenMap f.val :=
  (congrArg Subtype.val ((compiledBoundary presentation X parameter raw overlap).natural f)).symm

abbrev theory := SignatureNativeGeneratedCompiledTower.theory presentation.rule X parameter recipe
  (compiledBoundary presentation X parameter raw overlap).value (boundary_natural presentation X parameter raw overlap)

/-- Obtain the exact carried first stage of a checked written boundary
    from its local expressions and their original face checks. -/
def firstChart
    (facesAgree : ∀ i, (presentation.clauses i).read.native.map X = rawValue presentation X parameter arityChart raw i) :
    FirstStageChart presentation.rule X (theory presentation X parameter raw overlap recipe) :=
  SignatureNativeGeneratedCompiledTower.firstChart presentation.rule X parameter arityChart recipe
    (compiledBoundary presentation X parameter raw overlap).value (boundary_natural presentation X parameter raw overlap)
    (boundary_reads presentation X parameter arityChart raw overlap facesAgree)

variable (facesAgree : ∀ i, (presentation.clauses i).read.native.map X = rawValue presentation X parameter arityChart raw i)
    {O : OrdinalShape.{u}} (start : O.Index) (noLast : ∀ i, ∃ j, O.before i j)

/-- Complete the actual compiled rule from its generated raw arity and
    independently checked faces. Both final continuity proofs are derived. -/
def complete (bounds : recipe.Bounds (O.directed start)) :=
  SignatureNativeGeneratedCompiledTower.completion presentation.rule X parameter arityChart recipe
    (compiledBoundary presentation X parameter raw overlap).value (boundary_natural presentation X parameter raw overlap)
    (boundary_reads presentation X parameter arityChart raw overlap facesAgree) start noLast bounds

def mappingIso (bounds : recipe.Bounds (O.directed start)) (least : ∀ i, O.atOrBefore start i)
    (action : GuardedAction (theory presentation X parameter raw overlap recipe))
    (target : Algebra (theory presentation X parameter raw overlap recipe)) :
    Iso (StrictMaps action.input (complete presentation X parameter arityChart raw overlap recipe facesAgree start noLast bounds).algebra target)
      ((firstChart presentation X parameter arityChart raw overlap recipe facesAgree).AttachmentCubes action target) :=
  (firstChart presentation X parameter arityChart raw overlap recipe facesAgree).completionIso action target least
    (complete presentation X parameter arityChart raw overlap recipe facesAgree start noLast bounds)

end
end NatCubical.Glue.Sections.SignatureNativeWrittenRawBoundaryCompiler
