import CubicalSignatureNativeExpandedIntervalFullReplay
import CubicalSignatureNativeRawRepresentedPrefix
import CubicalSignatureNativeCodeSlotCompleteness
import CubicalSignatureNativeExpandedAttachmentSlots
import CubicalSignatureKaposiKovacsComposedRenaming

namespace NatCubical.Glue.Sections.SignatureNativeExpandedIntervalSuffixCompiler

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType RawSignature checkSignature)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedGuardedTelescope (CheckedHead)
open SignatureNativeExpandedAttachmentSite (memberSite memberScope expandedMeaning expandedMeaning_motion)
open SignatureNativeExpandedAttachmentDownstream (Reflexive)
open SignatureNativeExpandedEndpointIdentity (identitySource)
open SignatureNativePrefixMemberIdentitySemantics (SelectedMember)
open SignatureNativeExpandedIntervalProofContinuation (intervalDecl intervalScope writtenTape)
open SignatureNativeExpandedIntervalFullReplay (firstReplay)
open SignatureNativeDecodedProofContinuation (representedIdentity)
open SignatureNativeDecodedBinderReplay (shift declarations)
open SignatureNativeRawTapeCompiler (Head Resolver Result compile)
open SignatureNativeRawRepresentedPrefix (State resolver regularResult addHead compile_pair)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeCodeSlotResolver (Choices)
open SignatureNativeRawCodeFrontend (CodeSlots)
open SignatureKaposiKovacsRawRenaming (signature finalAddresses signature_then addresses_then)
open SignatureKaposiKovacsRecursiveSignatureReplay (Rechecked)

universe u v

noncomputable section
set_option maxHeartbeats 950000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written : RawType} {formed : TypeForm scope.total} (seed : CheckedHead.{u,v} host site written formed)
  {first last : RawTerm}
  (lower : SelectedMember (expandedMeaning seed) (expandedMeaning_motion seed) first)
  (upper : SelectedMember (expandedMeaning seed) (expandedMeaning_motion seed) last)
  (support : P.Supported seed.result)
  {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits)
  (identityAdmitted : Admits (Map.identityMap (memberScope seed).base))
  (reflexive : Reflexive host)

abbrev firstRead := SignatureNativeExpandedEndpointIdentity.declaration seed lower upper support

abbrev secondRead := representedIdentity (intervalDecl seed lower upper support)
  (firstReplay seed lower upper support (ConversionReplay.of_reflexive (fun _ code => reflexive code))
    external applications identityAdmitted) reflexive

abbrev afterBoth := (Head.represented
  (secondRead seed lower upper support external applications identityAdmitted reflexive)).bound

abbrev afterBothScope := (intervalScope seed lower upper support).bind
  (Head.represented (secondRead seed lower upper support external applications identityAdmitted reflexive)).formation

/-- Recheck any accepted old suffix after both actually installed
    identity binders. Retain the two lexical charts and their composite
    address map, while emitting one simultaneous shift on the source. -/
theorem replay_suffix {rest : RawSignature} {finish : Scope.{u}}
    (accepted : checkSignature host (memberScope seed) rest = some finish) :
    ∃ (earlier : Rechecked host Admits finish (intervalScope seed lower upper support)
          (signature (fun i => i + 1) rest) (finalAddresses (fun i => i + 1) rest))
      (later : Rechecked host Admits earlier.finish
          (afterBothScope seed lower upper support external applications identityAdmitted reflexive)
          (signature (fun i => i + 2) rest)
          (finalAddresses (fun i => i + 1) (signature (fun i => i + 1) rest))),
      later.move.rename.index ∘ earlier.move.rename.index = finalAddresses (fun i => i + 2) rest := by
  let interval := (Head.represented (firstRead seed lower upper support)).formation
  let continuing := (Head.represented
    (secondRead seed lower upper support external applications identityAdmitted reflexive)).formation
  have converts : ConversionReplay host.identity host.identity :=
    ConversionReplay.of_reflexive (fun _ code => reflexive code)
  obtain ⟨earlier⟩ := declarations host interval converts external applications identityAdmitted rest accepted
  obtain ⟨later⟩ := declarations host continuing converts external applications identityAdmitted
    (signature (fun i => i + 1) rest) earlier.checked
  have names : signature (fun i => i + 1) (signature (fun i => i + 1) rest) = signature (fun i => i + 2) rest :=
    signature_then (fun i => i + 1) (fun i => i + 1) rest
  refine ⟨earlier, ⟨later.finish, later.move, later.admitted, ?_, later.addresses_eq⟩, ?_⟩
  · rw [← names]
    exact later.checked
  · rw [later.addresses_eq, earlier.addresses_eq]
    exact addresses_then (fun i => i + 1) (fun i => i + 1) rest

variable (native : Resolver B host) (start : native.State (memberSite seed))

private abbrev afterFirst :=
  native.advance start (.represented (firstRead seed lower upper support))

abbrev afterBothState :=
  native.advance (afterFirst seed lower upper support native start)
    (.represented (secondRead seed lower upper support external applications identityAdmitted reflexive))

/-- The two exact interpreted heads come from source replay and native
    declaration installation. The ordinary suffix starts with the
    resolver state obtained by installing those same heads. -/
def startState : State native (memberSite seed) :=
  .expect start (firstRead seed lower upper support)
    (.expect (afterFirst seed lower upper support native start)
      (secondRead seed lower upper support external applications identityAdmitted reflexive)
      (.regular (afterBothState seed lower upper support external applications identityAdmitted reflexive native start)))

abbrev original := writtenTape (first := first) (last := last) (shifted := shift (identitySource first last))

/-- The ordinary resolver consumes the original unannotated suffix
    directly at the terminal scope of the two installed proof heads.
    This is an equality of the whole compiler result, including failure,
    the exact installed tape, and the final query state. -/
theorem compiles_with_suffix (rest : RawSignature) :
    compile (resolver native) (memberSite seed)
        (startState seed lower upper support external applications identityAdmitted reflexive native start)
        (original (first := first) (last := last) ++ rest) =
      (compile native (afterBoth seed lower upper support external applications identityAdmitted reflexive)
        (afterBothState seed lower upper support external applications identityAdmitted reflexive native start) rest).map
        (fun result => addHead native (.represented (firstRead seed lower upper support))
          (addHead native (.represented
            (secondRead seed lower upper support external applications identityAdmitted reflexive))
            (regularResult native result))) :=
  compile_pair native start (firstRead seed lower upper support)
    (secondRead seed lower upper support external applications identityAdmitted reflexive) rest

section ActualSlots

variable (choices : Choices B host) (slots : CodeSlots host (memberSite seed))

/-- A complete incoming table remains complete in the actual continuation.
    No lookup witness is supplied for any additional installed binder. -/
theorem suffix_complete (covers : slots.Complete) {rest : RawSignature}
    {result : Result (SignatureNativeCodeSlotResolver.resolver choices)
      (afterBoth seed lower upper support external applications identityAdmitted reflexive) rest}
    (found : compile (SignatureNativeCodeSlotResolver.resolver choices)
      (afterBoth seed lower upper support external applications identityAdmitted reflexive)
      (afterBothState seed lower upper support external applications identityAdmitted reflexive
        (SignatureNativeCodeSlotResolver.resolver choices) slots) rest = some result) :
    result.state.Complete :=
  SignatureNativeCodeSlotCompleteness.complete _ choices found
    (CodeSlots.Complete.guardedAppend _ _ (CodeSlots.Complete.guardedAppend slots _ covers))

variable (earlier : CodeSlots host seed.terminalSite)

/-- The ordinary continuation can begin directly from the compiler's
    earlier terminal table. The installed attachment supplies both
    fresh reads, and the two identity heads retain all earlier codes. -/
theorem suffix_complete_from_terminal (covers : earlier.Complete) {rest : RawSignature}
    {result : Result (SignatureNativeCodeSlotResolver.resolver choices)
      (afterBoth seed lower upper support external applications identityAdmitted reflexive) rest}
    (found : compile (SignatureNativeCodeSlotResolver.resolver choices)
      (afterBoth seed lower upper support external applications identityAdmitted reflexive)
      (afterBothState seed lower upper support external applications identityAdmitted reflexive
        (SignatureNativeCodeSlotResolver.resolver choices) (SignatureNativeExpandedAttachmentSlots.slots seed earlier))
      rest = some result) :
    result.state.Complete :=
  suffix_complete seed lower upper support external applications identityAdmitted reflexive choices _
    (SignatureNativeExpandedAttachmentSlots.complete seed earlier covers) found

end ActualSlots
end
end NatCubical.Glue.Sections.SignatureNativeExpandedIntervalSuffixCompiler
