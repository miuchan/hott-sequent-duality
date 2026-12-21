import CubicalSignatureNativeRawMotiveRetention
import CubicalSignatureNativeRawMemberSlotJ
import CubicalSignatureNativeRawLocalizedElaboration

namespace NatCubical.Glue.Sections.SignatureNativeRawRetainedMemberJ

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedTermIdentity (JRead)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixResolvedMemberJCall (center)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixTermExpressions (Member)
open SignatureNativeCodeSlotResolver (Choices)
open SignatureNativeRawCodeFrontend (CodeSlots)
open SignatureNativeRawMemberSlotEnvironment (Slots)
open SignatureNativeRawMemberSlotTransport (MemberRead)
open SignatureNativeRawMemberSlotIdentityCompiler (readMember)
open SignatureNativeRawLocalizedElaboration (Checked)
open SignatureNativeRawMotiveRetention (shift retained prepared)
open SignatureNativeRawMemberElimination (readStart_replays)
open SignatureNativeRawMemberProof (proofMotion representedProof)
open SignatureNativeRawMemberSlotJ (readCarrier proofReader proofReader_replays compactEndpoint compactSection)

universe u

noncomputable section
set_option maxHeartbeats 1800000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  (choices : Choices B host) (codes : CodeSlots host site) (members : Slots host site)
  {domain earlier first method last proof : RawTerm}
  (type : CodeRead host site domain) (body : CodeRead host site earlier)
  {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits) (identity : Admits (Map.identityMap scope.base))

/-- At the reached site, read the written endpoints, proof and method
    from the native member environment. The motive is the weakening of
    an earlier native code into the two opened binder positions. -/
def elaborate : Option (Checked (first := first) (motive := shift earlier) (method := method)
    (last := last) (proof := proof) type) :=
  match readCarrier type choices codes members first, readCarrier type choices codes members last,
    readCarrier body choices codes members method with
  | some lower, some upper, some base =>
    SignatureNativeRawLocalizedElaboration.elaborate type
      (fun start => some (retained type start body converts external applications identity))
      lower.val upper.val base.val upper.property (proofReader choices codes members type upper.val upper.property)
  | _, _, _ => none

variable {lower : {value : Member host site first // value.index = type.index}}
  {upper : {value : Member host site last // value.index = type.index}}
  {base : {value : Member host site method // value.index = body.index}}
  (lowerRead : readCarrier type choices codes members first = some lower)
  (upperRead : readCarrier type choices codes members last = some upper)
  (baseRead : readCarrier body choices codes members method = some base)
  {point} (selected : host.atMember type.code lower.val.lexical = some point)

private abbrev start := lower.val.endpoint type selected (fun X => congrArg (fun map => map.map X) lower.property)

variable (call : JRead host scope (center type (start type selected)).start (shift earlier) method last proof)
  {stored : MemberRead host site proof} (found : readMember choices codes members proof = some stored)
  (same : stored.type.endpoint = compactEndpoint type upper.val upper.property (start type selected) call)
  (paths : HEq stored.paths (proofMotion type (start type selected) call upper.val upper.property))

private abbrev expected := compactSection type upper.val upper.property (start type selected) call same paths

include lowerRead upperRead baseRead found in
/-- The actual localized entry retains the original checked operands
    and returns the roof built from the whole decoded proof. -/
theorem elaborate_replays :
    elaborate (first := first) (method := method) (last := last) (proof := proof)
        choices codes members type body converts external applications identity =
      some ⟨start type selected, call, prepared type (start type selected) body converts external applications identity
        base.val base.property, representedProof type (start type selected) call upper.val upper.property
          (expected type selected call same paths).val (expected type selected call same paths).property⟩ := by
  simp only [elaborate, lowerRead, upperRead, baseRead]
  exact SignatureNativeRawLocalizedElaboration.elaborate_replays type _ lower.val upper.val base.val upper.property _
    (readStart_replays type lower.val selected lower.property) call
    (prepared type (start type selected) body converts external applications identity base.val base.property)
    rfl rfl _ (proofReader_replays choices codes members type upper.val upper.property (start type selected) call
      found same paths).1 (expected type selected call same paths).property

end
end NatCubical.Glue.Sections.SignatureNativeRawRetainedMemberJ
