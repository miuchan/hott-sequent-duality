import CubicalSignatureNativeExpandedLoopEquivalence

namespace NatCubical.Glue.Sections.SignatureNativeExpandedGuardedLoopInitiality

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedGuardedTelescope (CheckedHead Admission rule inputSmall inputCartesian seedCartesian selected selected_face)
open SignatureNativeExpandedAttachmentDownstream (Reflexive identitySource)
open SignatureNativeExpandedAttachmentSite (memberSite memberScope)
open SignatureNativeRawTapeCompiler (Tape Result compile readHead)
open SignatureNativePrefixResolutionDescent (enter)
open SignatureNativePrefixGuardedCellAttachment (oldLeg)
open SignatureNativeExpandedAttachmentIdentity (next rawHead continuation resolver start)
open SignatureNativeExpandedLoopModels (geometric native read write read_write)
open SignatureNativeExpandedLoopEquivalence (localized)
open SignatureNativeSmallAttachmentCompletion (candidate)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeFullGuardedJSmallness (displayedSmall)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection
open GuardedDerivedInitiality (Initial)

universe u v
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written : RawType} {formed : TypeForm scope.total} (head : CheckedHead.{u,v} host site written formed)
  (ready : Admission head)

include ready in
private theorem smallSeed (X : P.models.Obj) : Small.{u} (head.seed.family X).family.total :=
  displayedSmall (head.seed.family X).family (ready.result.small X)

/-- The entire original guarded seed, new point, and attached loop
    are completed together over the old result at this prior model. -/
def rawModel (X : P.models.Obj) : (geometric head).Obj :=
  candidate ready.result.small
    (SignatureNativeExpandedLoopAttachment.small (rule head) (smallSeed head ready X) (inputSmall head ready X))

private def rawInitial {start : P.models.Obj}
    (prior : Initial (D := Localization.category (D := P.models) P.Marked) start) :
    Initial (D := SignatureNativeSmallAttachmentHomotopy.Localized (SignatureNativeExpandedLoopModels.geometry head))
      (rawModel head ready start) :=
  SignatureNativeExpandedLoopAttachment.localizedInitial (rule head) ready.result.small
    (smallSeed head ready) (inputSmall head ready) prior
    (fun f marked => (ready.result.uniform f marked).kan) (inputCartesian head ready) (seedCartesian head ready)

variable (reflexive : Reflexive host)

/-- This is a model of the literal checked identity continuation,
    installed from the completed guarded point and loop name. -/
def model (start : P.models.Obj) : (native head reflexive ready.result.supports).Obj :=
  (localized head reflexive ready.result.supports).forward.obj (rawModel head ready start)

theorem model_writes (start : P.models.Obj) :
    model head ready reflexive start = write head reflexive ready.result.supports (rawModel head ready start) :=
  rfl

theorem model_retains_base (start : P.models.Obj) : (model head ready reflexive start).old.old = start := rfl

theorem model_reads (start : P.models.Obj) :
    read head reflexive ready.result.supports (model head ready reflexive start) = rawModel head ready start :=
  read_write head reflexive ready.result.supports (rawModel head ready start)

private abbrev kernelSupport : P.Supported head.result := ready.result.supports
private abbrev driver := resolver head reflexive (kernelSupport head ready)

private def tape : Tape host (memberSite head) [.decode identitySource] (continuation head reflexive (kernelSupport head ready)) :=
  Tape.cons (rawHead head reflexive (kernelSupport head ready)) (.nil (continuation head reflexive (kernelSupport head ready)))

set_option maxHeartbeats 1000000 in
/-- The identity continuation is accepted by the ordinary raw driver
    and reaches the precise native prefix used by the free model. -/
def compiled : Result (driver head ready reflexive) (memberSite head) [.decode identitySource] where
  finalPrefix := next head reflexive (kernelSupport head ready)
  finalScope := (memberScope head).bind (rawHead head reflexive (kernelSupport head ready)).formation
  finalSite := continuation head reflexive (kernelSupport head ready)
  tape := tape head ready reflexive
  state := (tape head ready reflexive).finalState (driver head ready reflexive) (start head reflexive (kernelSupport head ready))

theorem compile_exact :
    compile (driver head ready reflexive) (memberSite head) (start head reflexive (kernelSupport head ready))
      [.decode identitySource] = some (compiled head ready reflexive) :=
  (tape head ready reflexive).compile_replays (driver head ready reflexive) (start head reflexive (kernelSupport head ready)) ⟨rfl, True.intro⟩

/-- Every original written guard clause still determines the whole
    selected point in the completed checked model. -/
theorem reads_guard (X : P.models.Obj) (i : head.clauses) :
    let old := (model head ready reflexive X).old
    (((enter head.terminalSite.parameter head.boundary.cover i).map X).thenMap ((rule head).includeGuard.map X)).thenMap
        ((selected head).map old) =
      (((head.boundary.clauses i).read.native.map X).thenMap (oldLeg (rule head) X)).thenMap old.name.value :=
  selected_face head i (model head ready reflexive X).old


/-- The actual checked successor is initial in its ordinary marked
    localization, over any earlier localized initial model and with the
    same admission hypotheses as the original guarded attachment. -/
def initial {start : P.models.Obj}
    (prior : Initial (D := Localization.category (D := P.models) P.Marked) start) :
    Initial (D := Localization.category (D := (compiled head ready reflexive).finalPrefix.models)
      (compiled head ready reflexive).finalPrefix.Marked) (model head ready reflexive start) :=
  (localized head reflexive ready.result.supports).initialForward (rawInitial head ready prior)

end
end NatCubical.Glue.Sections.SignatureNativeExpandedGuardedLoopInitiality
