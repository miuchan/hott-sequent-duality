import CubicalSignatureNativeExpandedIntervalEquivalence

namespace NatCubical.Glue.Sections.SignatureNativeExpandedIntervalInitiality

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedGuardedTelescope (CheckedHead Admission rule inputSmall inputCartesian seedCartesian selected selected_face)
open SignatureNativeExpandedAttachmentSite (expandedMeaning expandedMeaning_motion)
open SignatureNativePrefixMemberIdentitySemantics (SelectedMember)
open SignatureNativeExpandedEndpointPaths (toPath)
open SignatureNativeCodeLinePullbacks (endpointMap)
open SignatureNativeExpandedEndpointIdentity (next compiled)
open SignatureNativeExpandedIntervalAttachment (Endpoints)
open SignatureNativeExpandedIntervalModels (geometry geometric native Realizes read write read_write readLine)
open SignatureNativeExpandedIntervalEquivalence (localized)
open SignatureNativeSmallAttachmentCompletion (candidate)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeFullGuardedJSmallness (displayedSmall)
open SignatureNativePrefixResolutionDescent (enter)
open SignatureNativePrefixGuardedCellAttachment (oldLeg)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection
open GuardedDerivedInitiality (Initial)

universe u v
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written : RawType} {formed : TypeForm scope.total} (head : CheckedHead.{u,v} host site written formed)
  (ready : Admission head)
  (boundary : Endpoints (rule head))

include ready in
private theorem smallSeed (X : P.models.Obj) : Small.{u} (head.seed.family X).family.total :=
  displayedSmall (head.seed.family X).family (ready.result.small X)

/-- Complete the entire guarded seed together with the interval at its
    independently specified endpoints in the original result slice. -/
def rawModel (X : P.models.Obj) : (geometric head boundary).Obj :=
  candidate ready.result.small
    (SignatureNativeExpandedIntervalAttachment.small (rule head) boundary (smallSeed head ready X) (inputSmall head ready X))

private def rawInitial {start : P.models.Obj}
    (prior : Initial (D := Localization.category (D := P.models) P.Marked) start) :
    Initial (D := SignatureNativeSmallAttachmentHomotopy.Localized (geometry head boundary))
      (rawModel head ready boundary start) :=
  SignatureNativeExpandedIntervalAttachment.localizedInitial (rule head) boundary ready.result.small
    (smallSeed head ready) (inputSmall head ready) prior
    (fun f marked => (ready.result.uniform f marked).kan) (inputCartesian head ready) (seedCartesian head ready)

variable {first last : RawTerm}
  (lower : SelectedMember (expandedMeaning head) (expandedMeaning_motion head) first)
  (upper : SelectedMember (expandedMeaning head) (expandedMeaning_motion head) last)
  (realization : Realizes head lower upper boundary)

/-- Write the completed raw interval into the actual selected display
    of the compiled identity continuation. -/
def model (start : P.models.Obj) : (native head lower upper ready.result.supports).Obj :=
  (localized head lower upper boundary realization ready.result.supports).forward.obj (rawModel head ready boundary start)

theorem model_reads (start : P.models.Obj) :
    read head lower upper boundary realization ready.result.supports
      (model head ready boundary lower upper realization start) = rawModel head ready boundary start :=
  read_write head lower upper boundary realization ready.result.supports (rawModel head ready boundary start)

theorem model_retains_base (start : P.models.Obj) :
    (model head ready boundary lower upper realization start).old.old = start := rfl

theorem reads_guard (X : P.models.Obj) (i : head.clauses) :
    let old := (model head ready boundary lower upper realization X).old
    (((enter head.terminalSite.parameter head.boundary.cover i).map X).thenMap ((rule head).includeGuard.map X)).thenMap
        ((selected head).map old) =
      (((head.boundary.clauses i).read.native.map X).thenMap (oldLeg (rule head) X)).thenMap old.name.value :=
  selected_face head i (model head ready boundary lower upper realization X).old

theorem reads_endpoint (X : P.models.Obj) (side : Bool) :
    let installed := model head ready boundary lower upper realization X
    (endpointMap ((rule head).input.space X) side).thenMap
        (readLine head lower upper installed.old (toPath head lower upper ready.result.supports installed)) =
      (boundary.point X side).thenMap installed.old.name.value :=
  SignatureNativeExpandedIntervalModels.reads_endpoint head lower upper boundary realization
    (model head ready boundary lower upper realization X).old
    (toPath head lower upper ready.result.supports (model head ready boundary lower upper realization X)) side

/-- The raw compiler's actual terminal prefix has this initial model
    in its ordinary localization under the original marked arrows. -/
def initial {start : P.models.Obj}
    (prior : Initial (D := Localization.category (D := P.models) P.Marked) start) :
    Initial (D := Localization.category (D := (compiled head lower upper ready.result.supports).finalPrefix.models)
      (compiled head lower upper ready.result.supports).finalPrefix.Marked)
      (model head ready boundary lower upper realization start) :=
  (localized head lower upper boundary realization ready.result.supports).initialForward (rawInitial head ready boundary prior)

end
end NatCubical.Glue.Sections.SignatureNativeExpandedIntervalInitiality
