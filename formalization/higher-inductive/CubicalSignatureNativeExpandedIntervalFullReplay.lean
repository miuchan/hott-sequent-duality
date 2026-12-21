import CubicalSignatureNativeDecodedBinderReplay

namespace NatCubical.Glue.Sections.SignatureNativeExpandedIntervalFullReplay

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedGuardedTelescope (CheckedHead)
open SignatureNativeExpandedAttachmentSite (memberSite memberScope expandedMeaning expandedMeaning_motion)
open SignatureNativeExpandedAttachmentDownstream (Reflexive)
open SignatureNativeExpandedEndpointIdentity (identitySource)
open SignatureNativePrefixMemberIdentitySemantics (SelectedMember)
open SignatureNativeExpandedIntervalProofContinuation
  (FirstCodeReplay intervalHead intervalDecl intervalPrefix finalPrefix)
open SignatureNativeDecodedProofContinuation (representedIdentity)
open SignatureNativeDecodedBinderReplay (shift)
open SignatureNativeRawTapeCompiler (compile)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)

universe u v
noncomputable section
set_option maxHeartbeats 900000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written : RawType} {formed : TypeForm scope.total} (seed : CheckedHead.{u,v} host site written formed)
  {first last : RawTerm}
  (lower : SelectedMember (expandedMeaning seed) (expandedMeaning_motion seed) first)
  (upper : SelectedMember (expandedMeaning seed) (expandedMeaning_motion seed) last)
  (support : P.Supported seed.result)

variable {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits)
  (identityAdmitted : Admits (Map.identityMap (memberScope seed).base))

include converts external applications identityAdmitted in
/-- Recheck the actual earlier interval code, even when its written
    operands contain arbitrary based elimination and external branches. -/
theorem firstReplay : FirstCodeReplay seed lower upper support (shift (identitySource first last)) :=
  SignatureNativeDecodedBinderReplay.codes host (intervalHead seed lower upper support).formation
    converts external applications identityAdmitted (identitySource first last)

variable (reflexive : Reflexive host)

private abbrev witness := firstReplay seed lower upper support converts external applications identityAdmitted
private abbrev firstRead := SignatureNativeExpandedEndpointIdentity.declaration seed lower upper support
private abbrev nextRead := representedIdentity (intervalDecl seed lower upper support)
  (witness seed lower upper support converts external applications identityAdmitted) reflexive

/-- The same native two-head interpreter obtains its exact earlier
    source replay from uniform host laws, without a supplied replay of
    the interval expression or either of its written operands. -/
def compiled :=
  SignatureNativeExpandedIntervalProofContinuation.compiled seed lower upper support
    (witness seed lower upper support converts external applications identityAdmitted) reflexive

theorem compiles :
    compile (SignatureNativeDecodedPairCompiler.resolver (firstRead seed lower upper support)
      (nextRead seed lower upper support converts external applications identityAdmitted reflexive))
      (memberSite seed) (SignatureNativeDecodedPairCompiler.start (firstRead seed lower upper support)
        (nextRead seed lower upper support converts external applications identityAdmitted reflexive))
      (SignatureNativeExpandedIntervalProofContinuation.writtenTape
        (first := first) (last := last) (shifted := shift (identitySource first last))) =
      some (compiled seed lower upper support converts external applications identityAdmitted reflexive) :=
  SignatureNativeExpandedIntervalProofContinuation.compiles seed lower upper support
    (witness seed lower upper support converts external applications identityAdmitted) reflexive

/-- Any actual earlier interval model gives the newly checked
    reflexive continuation, over the exact same remembered interval. -/
def atReflexivity (X : (intervalPrefix seed lower upper support).models.Obj) :
    (finalPrefix seed lower upper support (witness seed lower upper support converts external applications identityAdmitted)
      reflexive).models.Obj :=
  SignatureNativeExpandedIntervalProofContinuation.atReflexivity seed lower upper support
    (witness seed lower upper support converts external applications identityAdmitted) reflexive X

theorem retains_interval (X : (intervalPrefix seed lower upper support).models.Obj) :
    (atReflexivity seed lower upper support converts external applications identityAdmitted reflexive X).old = X :=
  rfl

end
end NatCubical.Glue.Sections.SignatureNativeExpandedIntervalFullReplay
