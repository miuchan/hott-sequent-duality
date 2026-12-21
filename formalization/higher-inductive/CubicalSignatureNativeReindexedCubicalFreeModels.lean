import CubicalSignatureNativeCompiledBoundaryReindex
import CubicalSignatureNativeRawCubicalBoundaryReindex
import CubicalSignatureNativeWrittenCubicalFreeModels

namespace NatCubical.Glue.Sections.SignatureNativeReindexedCubicalFreeModels

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCheckedEndpointBoundaries (Target)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativeCompiledBoundaryComparison (Presentation)
open SignatureNativePrefixCheckedBoundaryCech (FaceCheck)
open SignatureNativeGlobalCrossReplay (Rechecks)
open SignatureNativeWrittenBoundarySubstitution (SiteChange WrittenAlong)
open SignatureNativePrefixRecursiveCellTower (Endofunctor Object Algebra)
open SignatureNativePrefixRecursiveFixedGuards (Parameter)
open SignatureNativePrefixRawArityMonos (Comparison)
open SignatureNativeGeneratedCompiledTower (ArityChart)
open SignatureNativeGeneratedRawArities (Generated)
open SignatureNativeRawAritySmallSupport (Supported)
open SignatureNativeRawValueReads (seed)
open SignatureNativeRawBoundaryDescent (Overlap)
open SignatureNativeRawCubicalBoundaryActions (Respects Stable guardAction)
open SignatureNativeRawCubicalBoundaryReindex (pulled_respects)
open SignatureNativeRecursiveAlgebraMapSpaces (ArityAction variableAction)
open SignatureNativeCompiledBoundaryReindex (movedFace movedOverlap)
open SignatureNativeWrittenCubicalFreeModels (theory)

universe u v

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  {old next : Scope.{u}} {firstSite : Site P.paths old} {nextSite : Site P.paths next}
  {move : ScopeChange old next} {sites : SiteChange move firstSite nextSite}
  {oldHost nextHost : Host.{u}} {declared : RawTerm} {target : Target entry oldHost firstSite declared}
  {I : Type v} {full : Guard old.base} {system : Presentation (motion := motion) target full I}
  (written : WrittenAlong (target := nextHost) sites system)
  (checks : ∀ i, Rechecks (FaceCheck.originalRead (written.clauses i)))
  (X : P.models.Obj) {F G : Endofunctor (D.space X)}
  (before : Parameter F next.base) (after : Parameter G old.base)
  (original : ArityChart system.rule X after) (moved : ArityChart (written.presentation checks).rule X before)
  (cut : Comparison F G)
  (profile : ∀ T : Object (D.space X), (cut.value T).val.thenMap (after.map T) = (before.map T).thenMap move.base)
  (arity : moved.cells.forward.thenMap (cut.value (seed (entry := entry) X)).val =
    (sites.arity.map X).thenMap original.cells.forward)
  (faces : ∀ i, SignatureNativeRawValueReads.Face X system after original i)
  (overlap : Overlap after (fun i => (faces i).expression)) (recipe : Generated F)

abbrev clauses := movedFace written checks X before after original moved cut profile arity faces
abbrev corners := movedOverlap X before after original cut profile faces overlap

variable {Support : Type u} (supported : Supported Support recipe)

/-- Complete the rechecked presentation at its original result family.
    The exact first stage and continuity come from the transported faces
    and the specified generated requests for the new arity. -/
def complete := SignatureNativeWrittenCubicalFreeModels.complete (written.presentation checks) X before moved
  (clauses written checks X before after original moved cut profile arity faces)
  (corners X before after original cut profile faces overlap) recipe supported

variable (sourceAction : ArityAction F) (targetAction : ArityAction G)
  (sourceStable : Stable before sourceAction) (targetStable : Stable after targetAction)
  (cutRespects : Respects cut sourceAction targetAction)
  (checked : ∀ i, Respects (faces i).expression (guardAction targetAction after targetStable (system.clauses i).face) variableAction)

/-- The all-rank mapping comparison after external reindexing uses the
    original face checks, transported through the parameterized cut.
    It compares the new free model with the actual rechecked attachment. -/
def mappingIso (target : Algebra (theory (written.presentation checks) X before moved
    (clauses written checks X before after original moved cut profile arity faces)
    (corners X before after original cut profile faces overlap) recipe)) :=
  SignatureNativeWrittenCubicalFreeModels.mappingIso (written.presentation checks) X before moved
    (clauses written checks X before after original moved cut profile arity faces)
    (corners X before after original cut profile faces overlap) recipe sourceAction sourceStable
    (pulled_respects cut before after move.base profile sourceAction targetAction sourceStable targetStable
      cutRespects (fun i => (faces i).expression) checked) supported target

end
end NatCubical.Glue.Sections.SignatureNativeReindexedCubicalFreeModels
