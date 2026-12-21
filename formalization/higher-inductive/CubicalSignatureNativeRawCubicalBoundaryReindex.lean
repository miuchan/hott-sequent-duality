import CubicalSignatureNativeRawCubicalBoundaryActions
import CubicalSignatureNativeRawBoundaryReindex

namespace NatCubical.Glue.Sections.SignatureNativeRawCubicalBoundaryReindex

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Endofunctor)
open SignatureNativePrefixRawArityMonos (Comparison variableArity)
open SignatureNativePrefixRecursiveFixedGuards (Parameter guard)
open SignatureNativeRecursiveAlgebraMapSpaces (ArityAction variableAction)
open SignatureNativeRawCubicalBoundaryActions (Stable Respects guardAction respects_composite)
open SignatureNativeRawBoundaryReindex (guardCut pullPieces)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativeGuardedCellFilling (pullFace)

universe u v

noncomputable section

variable {A K Q : Context.{u}} {F G : Endofunctor A} (cut : Comparison F G) (before : Parameter F K)
  (after : Parameter G Q) (profile : Map K Q)
  (square : ∀ X : Object A, (cut.value X).val.thenMap (after.map X) = (before.map X).thenMap profile)
  (sourceAction : ArityAction F) (targetAction : ArityAction G)
  (sourceStable : Stable before sourceAction) (targetStable : Stable after targetAction)
  (cutRespects : Respects cut sourceAction targetAction)

include cutRespects in
/-- A cubical raw cut induces the cubical cut on the pulled original
    guards. The equality checks the full retained argument of the face. -/
theorem guardCut_respects (face : Guard Q) :
    Respects (guardCut cut before after profile square face)
      (guardAction sourceAction before sourceStable (pullFace face profile))
      (guardAction targetAction after targetStable face) := by
  intro X Y d cube e point clock
  exact Subtype.ext (cutRespects cube point.val clock)

variable {I : Type v} {faces : I → Guard Q}
  (pieces : ∀ i, Comparison (guard G after (faces i)) (variableArity A))
  (checked : ∀ i, Respects (pieces i) (guardAction targetAction after targetStable (faces i)) variableAction)

include cutRespects checked in
/-- Whole-cube validity of the original independently checked raw
    clauses is inherited by every clause on its pulled guard. -/
theorem pulled_respects (i : I) :
    Respects (pullPieces cut before after profile square pieces i)
      (guardAction sourceAction before sourceStable (pullFace (faces i) profile)) variableAction :=
  respects_composite (guardCut_respects cut before after profile square sourceAction targetAction
    sourceStable targetStable cutRespects (faces i)) (checked i)

end
end NatCubical.Glue.Sections.SignatureNativeRawCubicalBoundaryReindex
