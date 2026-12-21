import CubicalSignatureNativeRawValueReads
import CubicalSignatureNativeRawBoundaryReindex
import CubicalSignatureNativeWrittenBoundarySubstitution

namespace NatCubical.Glue.Sections.SignatureNativeCompiledBoundaryReindex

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
open SignatureNativePrefixRecursiveCellTower (Endofunctor Object)
open SignatureNativePrefixRecursiveFixedGuards (Parameter guard)
open SignatureNativePrefixRawArityMonos (Comparison)
open SignatureNativeGeneratedCompiledTower (ArityChart guardIso)
open SignatureNativeRawValueReads (seed)
open SignatureNativeCompiledAttachmentTower (rawBoundary)
open SignatureNativeRawBoundaryReindex (guardCut pullPieces pullOverlap)
open SignatureNativeRawBoundaryDescent (Overlap)
open SignatureNativeWrittenRawBoundaryCompiler (compiledBoundary boundary_reads faceRead)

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

local notation "Seed" => seed (entry := entry) X

include arity in
/-- The whole native and raw guard lifts use the same underlying input
    comparison. The only change in a face point is its guard proof. -/
theorem guard_square :
    (guardIso (written.presentation checks).rule X before moved).forward.thenMap
      ((guardCut cut before after move.base profile full).value Seed).val =
      ((sites.onGuard full).map X).thenMap (guardIso system.rule X after original).forward :=
  Map.equal_of_apply_eq fun point => Subtype.ext (congrArg (fun map => map.apply point.val) arity)

variable (faces : ∀ i, SignatureNativeRawValueReads.Face X system after original i)

abbrev movedRaw := pullPieces cut before after move.base profile (fun i => (faces i).expression)

/-- Each rechecked written face is realized by pulling its original raw
    expression through the actual external cut. -/
def movedFace (i : I) : SignatureNativeRawValueReads.Face X (written.presentation checks) before moved i where
  expression := movedRaw X before after original cut profile faces i
  agrees := by
    apply Map.equal_of_apply_eq
    intro d point
    let originalPoint := ((sites.onGuard (system.clauses i).face).map X).apply point
    let rawPoint := (faceRead (written.presentation checks) X before moved i).apply point
    have reached : ((guardCut cut before after move.base profile (system.clauses i).face).value Seed).val.apply rawPoint =
        (faceRead system X after original i).apply originalPoint :=
      Subtype.ext (congrArg (fun map => map.apply point.val) arity)
    have reads := congrArg (fun map => map.apply originalPoint) (faces i).agrees
    have rewrote := congrArg (fun map => (map.map X).apply point) (written.reads i).native
    exact (congrArg ((faces i).expression.value Seed).val.apply reached).trans
      (reads.trans rewrote.symm)

variable (overlap : Overlap after (fun i => (faces i).expression))

include overlap in
theorem movedOverlap : Overlap before (movedRaw X before after original cut profile faces) :=
  pullOverlap cut before after move.base profile (fun i => (faces i).expression) overlap

include arity overlap in
/-- The regenerated native boundary and the assembled natural raw
    boundary still agree after external substitution. This is the
    comparison required by the recursive attachment compiler. -/
theorem boundary_compiles : (rawBoundary (written.presentation checks).rule X).val =
    (guardIso (written.presentation checks).rule X before moved).forward.thenMap
      ((compiledBoundary (written.presentation checks) X before (movedRaw X before after original cut profile faces)
        (movedOverlap X before after original cut profile faces overlap)).value Seed).val :=
  boundary_reads (written.presentation checks) X before moved (movedRaw X before after original cut profile faces)
    (movedOverlap X before after original cut profile faces overlap)
    (fun i => (movedFace written checks X before after original moved cut profile arity faces i).agrees.symm)

/-- The complete raw boundary itself is the original natural raw
    boundary after the cut, at every carrier. -/
theorem assembled_cut : SignatureNativeRawBoundaryExpressions.thenMap (guardCut cut before after move.base profile full)
    (compiledBoundary system X after (fun i => (faces i).expression) overlap) =
    compiledBoundary (written.presentation checks) X before (movedRaw X before after original cut profile faces)
      (movedOverlap X before after original cut profile faces overlap) :=
  SignatureNativeRawBoundaryReindex.assemble_natural cut before after move.base profile
    (fun i => (faces i).expression) system.cover overlap

end
end NatCubical.Glue.Sections.SignatureNativeCompiledBoundaryReindex
