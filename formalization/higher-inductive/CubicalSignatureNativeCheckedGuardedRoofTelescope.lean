import CubicalSignatureNativeAttachmentEarlierRoofInitiality
import CubicalSignatureNativeAttachmentCoveredRoofInitiality
import CubicalSignatureNativeCheckedGuardedTelescope
import CubicalSignatureNativeCheckedGuardedCoverTelescope

namespace NatCubical.Glue.Sections.SignatureNativeCheckedGuardedRoofTelescope

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope Host RawType RawSignature checkSignature)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedGuardedTelescope (Stage CheckedHead Admission Tape rule install inputSmall inputCartesian seedCartesian)
open SignatureNativeGuardedAttachmentCandidates (attachment cartesian small)
open SignatureNativeSmallAttachmentPrefix (guardedMotion)
open SignatureNativeAttachmentEarlierRoofInitiality (candidateOutgoing)
open SignatureNativeFullGuardedJSmallness (displayedSmall)
open SignatureCocycleNerveInitiality (InitialAt)

universe u v

noncomputable section

variable {B : Context.{u}} {host : Host.{u}}

private abbrev Outgoing (stage : Stage (B := B)) :=
  InitialAt (C := stage.old.models) stage.old.Marked stage.center

/-- Installing a dependent checked guarded declaration preserves the
    outgoing roof contractions of its actual earlier model. The same
    admission data and selected object are used by the ordinary install. -/
def installedOutgoing {stage : Stage (B := B)} {scope : Scope.{u}} {site : Site stage.old.paths scope}
    {written : RawType} {formed : TypeForm scope.total} (head : CheckedHead.{u,v} host site written formed)
    (ready : Admission head) (prior : Outgoing stage) : Outgoing (install head ready stage rfl) :=
  candidateOutgoing (attachment (rule head)) ready.result.small
    (fun X => small (rule head) (displayedSmall (head.seed.family X).family (ready.result.small X)) (inputSmall head ready X))
    (fun f mark => (ready.result.uniform f mark).kan)
    (fun f mark => cartesian (rule head) f (inputCartesian head ready f mark) (seedCartesian head ready f mark))
    (guardedMotion (rule head)) prior

variable {first last : Stage (B := B)} {starting ending : Scope.{u}} {site : Site first.old.paths starting}
  {written : RawSignature}

section Cartesian

variable (tape : Tape.{u,v} host site written last ending)

/-- The contraction is propagated through the actual checked tape,
    including the reached site and chosen centre at every declaration. -/
def outgoing (prior : Outgoing first) : Outgoing last := by
  revert prior
  induction tape with
  | finish _ => exact id
  | next head ready _ _ recurse => exact fun prior => recurse (installedOutgoing head ready prior)

/-- Return the original successful dependent check and the whole-nerve
    initiality witness for the object actually installed by the tape. -/
def certified (prior : Outgoing first) :
    {_outgoing : Outgoing last // checkSignature host starting written = some ending} :=
  ⟨outgoing tape prior, tape.checks⟩

end Cartesian

namespace Covered

open SignatureNativeGuardedMatchingContraction (rawContraction)
open SignatureNativeCheckedOpeningCartesian (ofLift)

/-- The original marked relative input covers suffice at a dependent
    checked head, including when the input comparison is non-Cartesian. -/
def installedOutgoing {stage : Stage (B := B)} {scope : Scope.{u}} {site : Site stage.old.paths scope}
    {written : RawType} {formed : TypeForm scope.total} (head : CheckedHead.{u,v} host site written formed)
    (ready : SignatureNativeCheckedGuardedCoverTelescope.Admission head) (prior : Outgoing stage) :
    Outgoing (SignatureNativeCheckedGuardedCoverTelescope.install head ready stage rfl) :=
  SignatureNativeAttachmentCoveredRoofInitiality.candidateOutgoing (attachment (rule head)) ready.result.small
    (fun X => small (rule head) (displayedSmall (head.seed.family X).family (ready.result.small X))
      (SignatureNativeCheckedGuardedCoverTelescope.inputSmall head ready X))
    (fun f mark => (ready.result.uniform f mark).kan)
    (fun f mark => rawContraction (rule head) f (ofLift (head.seed.change f) (ready.seed f mark))
      (SignatureNativeCheckedGuardedCoverTelescope.cells head ready f mark))
    (guardedMotion (rule head)) prior

variable (covered : SignatureNativeCheckedGuardedCoverTelescope.Tape.{u,v} host site written last ending)

def outgoing (prior : Outgoing first) : Outgoing last := by
  revert prior
  induction covered with
  | finish _ => exact id
  | next head ready _ _ recurse => exact fun prior => recurse (installedOutgoing head ready prior)

/-- All actual outgoing nerves contract for the final object of the
    checked guarded cover tape, with its original successful check. -/
def certified (prior : Outgoing first) :
    {_outgoing : Outgoing last // checkSignature host starting written = some ending} :=
  ⟨outgoing covered prior, covered.checks⟩

end Covered

end
end NatCubical.Glue.Sections.SignatureNativeCheckedGuardedRoofTelescope
