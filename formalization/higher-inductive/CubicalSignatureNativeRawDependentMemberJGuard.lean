import CubicalSignatureNativeRawDependentMemberJFrontend
import CubicalSignatureNativeGuardResolutionEndpoints
import CubicalSignatureNativePrefixCheckedBoundaries

namespace NatCubical.Glue.Sections.SignatureNativeRawDependentMemberJGuard

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixCheckedBoundaries (onFace)
open SignatureNativePrefixRuleCompilation (guardInclusion)
open SignatureNativePrefixArityLimits (right square)
open SignatureNativeRawDependentMemberJ (called evaluate_section selectedValue evaluates_at_model selected_reads)
open SignatureNativeRawDependentMemberJFrontend (Checked)
open SignatureNativeResolutionLocalization (Roof)
open SignatureNativeLocalizedFillerEvaluation (evaluate evaluateInverts evaluateLocalized evaluate_roof)
open SignatureNativeGuardResolutionExtension (nameGuard)
open SignatureBasedSourceReindex (memberCoordinates)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection

universe u

noncomputable section
set_option maxHeartbeats 1800000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {domain first motive method last proof : RawTerm} {type : CodeRead host site domain}
  (checked : Checked (first := first) (motive := motive) (source := method) (last := last) (proof := proof) type)

abbrev request := called type checked.start checked.call checked.represented

/-- The stored dependent result is the actual motive specialized to the
    original checked pair of endpoint and proof. -/
abbrev resultFamily := reindex checked.motive.1.endpoint (request checked)

abbrev resultMotion := reindexMotions checked.motive.1.endpoint (request checked) checked.motive.2

variable (face : CofibrantParameterFace Cofibrations.original scope.base)

private abbrev entrance := guardInclusion site.input site.parameter face

/-- Restrict the checked J result to an original written guard. The
    native resolution still retains the entire earlier filler. -/
def onGuard : Roof (onFace site face).input (total (resultFamily checked) (resultMotion checked)) :=
  (Roof.direct (entrance face)).compose checked.evaluate

theorem onGuard_over : (onGuard checked face).read.thenMap (projection (resultFamily checked) (resultMotion checked)) =
    ((onGuard checked face).resolution.toArgument.thenMap (entrance face)).thenMap (Morphism.id site.input) := by
  let localArgument := checked.evaluate.resolution.toArgument
  let take := right (entrance face) localArgument
  have original := evaluate_section type checked.start checked.call checked.motive.1 checked.motive.2
    checked.method checked.methodSection checked.represented
  exact (Morphism.ext (funext fun _ => rfl)).trans
    ((congrArg take.thenMap original).trans (Morphism.ext (funext (square (entrance face) localArgument))).symm)

/-- The computed localized J can be used directly as the original
    guarded boundary of its dependent result. -/
def rule := SignatureNativeGuardResolutionEndpoints.rule site.parameter face (onGuard checked face)
  (Morphism.id site.input) (onGuard_over checked face)

theorem rule_reads :
    (nameGuard site.parameter face (onGuard checked face).resolution).thenMap (rule checked face).boundary =
      (onGuard checked face).read :=
  SignatureNativeGuardResolutionEndpoints.boundary_reads site.parameter face (onGuard checked face)
    (Morphism.id site.input) (onGuard_over checked face)

variable (X : P.models.Obj)

abbrev selected := ((entrance face).map X).thenMap (selectedValue type checked.start checked.call
  checked.motive.1 checked.motive.2 checked.method checked.methodSection checked.represented X)

theorem selected_evaluates : (evaluateLocalized X).map (onGuard checked face).localizedMap =
    Carrier.graph (selected checked face X) := by
  let guard := entrance (site := site) face
  let roof := onGuard checked face
  have quoted := evaluates_at_model type checked.start checked.call checked.motive.1 checked.motive.2
    checked.method checked.methodSection checked.represented X
  exact (evaluate_roof roof X).trans
    ((Roof.compose_reads (evaluate X) (evaluateInverts X) (Roof.direct guard) checked.evaluate).trans
      ((congrArg (fun lead => Carrier.thenDo lead (checked.evaluate.interpretation (evaluate X) (evaluateInverts X)))
        (Roof.direct_reads (evaluate X) (evaluateInverts X) guard)).trans
        (congrArg (Carrier.thenDo (Carrier.graph (guard.map X))) ((evaluate_roof checked.evaluate X).symm.trans quoted))))

/-- Evaluation at the guard reads the actual written J at every
    original probe, in the universally decoded result chart. -/
theorem selected_observes :
    (memberCoordinates checked.call.result.output).map ((onFace site face).chart X).thenMap =
      some ((selected checked face X).thenMap (Russell.classifyTotal ((resultFamily checked).family X)).value) := by
  have recognized := selected_reads type checked.start checked.call checked.motive.1 checked.motive.2
    checked.method checked.methodSection checked.represented X
  exact (congrArg (Option.map ((entrance face).map X).thenMap) recognized)

end
end NatCubical.Glue.Sections.SignatureNativeRawDependentMemberJGuard
