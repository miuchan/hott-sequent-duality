import CubicalSignatureNativeRawCubicalBoundaryActions
import CubicalSignatureNativeRawValueReads

namespace NatCubical.Glue.Sections.SignatureNativeWrittenCubicalFreeModels

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCheckedEndpointBoundaries (Target)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativeCompiledBoundaryComparison (Presentation)
open SignatureNativePrefixRecursiveCellTower (Endofunctor Algebra)
open SignatureNativePrefixRecursiveFixedGuards (Parameter)
open SignatureNativeGeneratedRawArities (Generated)
open SignatureNativeGeneratedCompiledTower (ArityChart)
open SignatureNativeRawAritySmallSupport (Supported canonical_bounds)
open SignatureNativeRawBoundaryDescent (Overlap)
open SignatureNativeRawValueReads (face_agrees)
open SignatureNativeRawCubicalBoundaryActions (Stable Respects guardAction guardedAction)
open SignatureNativeRecursiveAlgebraMapSpaces (ArityAction StrictMaps variableAction)
open SignatureNativeGuardRelativeAlgebraMaps (GuardedAction)
open PrincipalMatching
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u v

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {written : RawTerm}
  {target : Target entry host site written} {full : Guard scope.base} {I : Type v}
  (presentation : Presentation (motion := motion) target full I) (X : P.models.Obj)
  {F : Endofunctor (D.space X)} (parameter : Parameter F scope.base) (chart : ArityChart presentation.rule X parameter)
  (faces : ∀ i, SignatureNativeRawValueReads.Face X presentation parameter chart i)
  (overlap : Overlap parameter (fun i => (faces i).expression)) (recipe : Generated F)

abbrev theory := SignatureNativeWrittenRawBoundaryCompiler.theory presentation X parameter (fun i => (faces i).expression) overlap recipe

abbrev firstChart := SignatureNativeWrittenRawBoundaryCompiler.firstChart presentation X parameter chart
  (fun i => (faces i).expression) overlap recipe (face_agrees X presentation parameter chart faces)

variable (input : ArityAction F) (stable : Stable parameter input)
  (checks : ∀ i, Respects (faces i).expression (guardAction input parameter stable (presentation.clauses i).face) variableAction)

/-- The action of the compiled rule on entire mapping cubes is built
    from the actual raw expressions and retained profile of its arity. -/
def action : GuardedAction (theory presentation X parameter chart faces overlap recipe) :=
  guardedAction input parameter stable presentation.cover (fun i => (faces i).expression) overlap recipe.mono checks

variable {Support : Type u} (supported : Supported Support recipe)

/-- Use the arity's own small request codes to choose the ordinal of
    the free model extending the actual native written attachment. -/
def complete := SignatureNativeWrittenRawBoundaryCompiler.complete presentation X parameter chart
  (fun i => (faces i).expression) overlap recipe (face_agrees X presentation parameter chart faces)
  (SupportOrdinal.start Support) (SupportOrdinal.later (Support := Support)) (canonical_bounds recipe supported)

/-- At every cubical degree, strict maps from the free model correspond
    to the seed and cell maps of the original compiled attachment. -/
def mappingIso (target : Algebra (theory presentation X parameter chart faces overlap recipe)) :
    Iso (StrictMaps (action presentation X parameter chart faces overlap recipe input stable checks).input
      (complete presentation X parameter chart faces overlap recipe supported).algebra target)
      ((firstChart presentation X parameter chart faces overlap recipe).AttachmentCubes
        (action presentation X parameter chart faces overlap recipe input stable checks) target) :=
  (firstChart presentation X parameter chart faces overlap recipe).completionIso
    (action presentation X parameter chart faces overlap recipe input stable checks) target (SupportOrdinal.least (Support := Support))
    (complete presentation X parameter chart faces overlap recipe supported)

end
end NatCubical.Glue.Sections.SignatureNativeWrittenCubicalFreeModels
