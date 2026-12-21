import CubicalSignatureNativeRawMotiveWholePath
import CubicalSignatureNativeRawCompactWholeProof

namespace NatCubical.Glue.Sections.SignatureNativeRawMotiveProofName

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context MemberIdentity)
open SignatureSurface (MemberAt SectionAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint)
open SignatureNativePrefixBasedMotiveSite (opened binder prior value chart_proof)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixArityLimits (endpointMorphism)
open SignatureNativePrefixEndpointTotals (total)
open SignatureNativePrefixNativePullbackDisplays (meaning meaningPullback)
open SignatureNativePrefixEvaluatedFibreLifts (unique)
open SignatureNativePrefixMemberIdentitySemantics (SelectedMember originalIdentity meaning_endpoint)
open SignatureNativeRawMotiveRetention (shift retained scopeChange)
open SignatureNativeRawMotiveWholePath (boundPath boundPath_base boundPath_lower boundPath_upper boundPath_native boundPath_end_base)
open SignatureNativeRawCompactWholeProof (readProof named_read section_index)
open SignatureNativeRawMemberSectionTransport (retagRead)
open SignatureNativeRawMemberSlotTransport (MemberRead reindex)
open SignatureNativeRawMemberSlotJ (MemberReader)
open SignatureNativeRawMotiveSlots (opening openedDomain openedCodes openedMembers endpointSlot)
open SignatureNativeRawCodeFrontend (CodeSlots)
open SignatureNativeRawMemberSlotEnvironment (Slots)
open SignatureNativeRawMemberIdentity (SectionRead)
open SignatureNativeRawMemberSlotIdentityCompiler (atNativeCode readMember)
open SignatureNativeCodeSlotResolver (Choices)
open SignatureNativeRawDependentMemberJFrontend (Checked)
open SignatureNativePrefixTermExpressions (nativeObservation)
open SignatureLexicalChartReindex (decodedMap_observe)

universe u

noncomputable section
set_option maxHeartbeats 1700000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {domain first : RawTerm} (type : CodeRead host site domain) (start : Endpoint type first)

private abbrev forget := (binder type start).forget
private abbrev line := SignatureLexical.boundMemberLine type.code.name start.member
private theorem line_at {d : Nat} (entry : (binder type start).scope.At d) :
    ((line type start).value entry).1 = scope.total.restrict ((forget type start).apply entry) CubeSub.weaken := entry.along

/-- The lexical type carried by the actual proof local at index zero. -/
def identity := SignatureLexical.identity (forget type start) type.code.name (line type start) (line_at type start)

def proofMember : MemberAt (identity type start).code :=
  cast (congrArg SectionAt (identity type start).code_decodes.symm)
    (SignatureLexical.proof (forget type start) type.code.name (line type start) (line_at type start))

theorem proofMember_checked : RawTerm.elaborate host (scope.underMotive (binder type start)) (.variable 0) =
    some (.core (.member (identity type start).code (proofMember type start))) := rfl

/-- The actual compact proof at the new lexical slot recovers the full
    path in the original domain, before any external chart is selected. -/
theorem proofMember_cube {d : Nat} (entry : (binder type start).scope.At d) :
    (SignatureLexical.decodedMap (forget type start) type.code.name).value.apply
      (((identity type start).proofDecode.apply ((proofMember type start).term.name.apply entry)).2.value) = entry.path := by
  let actual := identity type start
  let term := SignatureLexical.proof (forget type start) type.code.name (line type start) (line_at type start)
  have decoded : cast (congrArg SectionAt actual.code_decodes) (proofMember type start) = term := by
    change cast (congrArg SectionAt actual.code_decodes) (cast (congrArg SectionAt actual.code_decodes.symm) term) = term
    exact cast_cast _ _ _
  have decode := actual.proof_decode_eq_member (proofMember type start)
  rw [decoded] at decode
  let full : actual.line.Member entry :=
    ⟨SignatureLexical.path (forget type start) type.code.name (line type start) (line_at type start) entry,
      SignatureLexical.path_at (forget type start) type.code.name (line type start) (line_at type start) entry,
      fun side => by
        cases side
        · exact SignatureLexical.path_end (forget type start) type.code.name (line type start) (line_at type start) entry false
        · exact SignatureLexical.path_end (forget type start) type.code.name (line type start) (line_at type start) entry true⟩
  have cube := congrArg (fun map => (map.apply entry).2.value) decode
  have compact := congrArg PathLine.Member.value (SmallDisplayedPaths.Member.encode_decode (family := actual.ambient) full)
  exact (congrArg (SignatureLexical.decodedMap (forget type start) type.code.name).value.apply (cube.trans compact)).trans
    (SignatureLexical.path_reads (forget type start) type.code.name (line type start) (line_at type start) entry)

/-- The exact original lexical name at slot zero observes the whole
    strict relative path in the common Russell universe. -/
theorem proofMember_native (X : P.models.Obj) {d : Nat} (sample : ((opened type start).input.space X).At d) :
    (Russell.decoded.reindexFamilyMap (identity type start).type).value.apply
      (((identity type start).proofDecode.apply ((proofMember type start).term.name.apply
        (((opened type start).chart X).apply sample))).2.value) = (nativeObservation (P := P) X).apply sample.val.2 := by
  let entry := ((opened type start).chart X).apply sample
  let cube := ((identity type start).proofDecode.apply ((proofMember type start).term.name.apply entry)).2.value
  have observe := congrArg (fun map => map.apply cube) (decodedMap_observe (forget type start) type.code.name)
  exact observe.symm.trans
    ((congrArg (Russell.decoded.reindexFamilyMap type.code.name).value.apply (proofMember_cube type start entry)).trans
      (chart_proof type start X sample))

private abbrev slotValue (chosen : MemberIdentity (binder type start).scope)
    (same : identity type start = chosen) : MemberAt chosen.code := same ▸ proofMember type start

private theorem slot_checked (chosen : MemberIdentity (binder type start).scope) (same : identity type start = chosen) :
    RawTerm.elaborate host (scope.underMotive (binder type start)) (.variable 0) =
      some (.core (.member chosen.code (slotValue type start chosen same))) := by
  cases same
  exact proofMember_checked type start

private theorem slot_native (chosen : MemberIdentity (binder type start).scope) (same : identity type start = chosen)
    (X : P.models.Obj) {d : Nat} (probe : ((opened type start).input.space X).At d) :
    (Russell.decoded.reindexFamilyMap chosen.type).value.apply
      ((chosen.proofDecode.apply ((slotValue type start chosen same).term.name.apply (((opened type start).chart X).apply probe))).2.value) =
      (nativeObservation (P := P) X).apply probe.val.2 := by
  cases same
  exact proofMember_native type start X probe

variable (domainRead : CodeRead host (opened type start) (shift domain)) (index : domainRead.index = (prior type start).thenMap type.index)

private abbrev family := meaning (opened type start) domainRead.code domainRead.checked domainRead.index domainRead.agrees
private abbrev display := meaningPullback (opened type start) domainRead.code domainRead.checked domainRead.index domainRead.agrees

variable (lower : SelectedMember (family type start domainRead) (display type start domainRead).motion (shift first))
  (upper : SelectedMember (family type start domainRead) (display type start domainRead).motion (.variable 1))
  (lowerNative : lower.value.thenMap (display type start domainRead).read = (prior type start).thenMap start.value)
  (upperNative : upper.value.thenMap (display type start domainRead).read = value type start)

private abbrev exactIdentity := originalIdentity (family type start domainRead) (display type start domainRead).motion lower upper

variable (same : identity type start = exactIdentity type start domainRead lower upper)

include lowerNative upperNative in
private theorem ends (side : Bool) :
    (boundPath type start domainRead index).thenMap
        (endpointMorphism (total (family type start domainRead).endpoint (display type start domainRead).motion) side) =
      SignatureNativePrefixMemberIdentitySemantics.members (family type start domainRead) (display type start domainRead).motion
        lower upper side := by
  cases side
  · exact unique (display type start domainRead).cartesian
      ((boundPath_end_base type start domainRead index false).trans lower.sectionAt.symm)
      ((boundPath_lower type start domainRead index).trans lowerNative.symm)
  · exact unique (display type start domainRead).cartesian
      ((boundPath_end_base type start domainRead index true).trans upper.sectionAt.symm)
      ((boundPath_upper type start domainRead index).trans upperNative.symm)

private theorem reads (X : P.models.Obj) {d : Nat} (probe : ((opened type start).input.space X).At d) :
    (Russell.classifyTotal ((family type start domainRead).endpoint.family X)).value.apply
        (((boundPath type start domainRead index).map X).apply probe) =
      (Russell.decoded.reindexFamilyMap (exactIdentity type start domainRead lower upper).type).value.apply
        (((exactIdentity type start domainRead lower upper).proofDecode.apply
          ((slotValue type start _ same).term.name.apply (((opened type start).chart X).apply probe))).2.value) := by
  let full := ((boundPath type start domainRead index).map X).apply probe
  have native := congrArg (fun map => (map.map X).apply probe) (boundPath_native type start domainRead index)
  exact (congrArg (fun map => map.apply full) ((display type start domainRead).payload X).symm).trans
    ((congrArg (nativeObservation (P := P) X).apply native).trans
      (slot_native type start _ same X probe).symm)

/-- Install the original newly bound proof as a checked native member.
    The only comparisons identify its endpoint sections and precise
    bound lexical annotation with the independent identity formation. -/
def slot : MemberRead host (opened type start) (.variable 0) := by
  let family := family type start domainRead
  let paths := (display type start domainRead).motion
  let whole := boundPath type start domainRead index
  let faces := ends type start domainRead index lower upper lowerNative upperNative
  let base := boundPath_base type start domainRead index
  let proofRead := readProof family paths lower upper whole faces base (slotValue type start _ same)
    (slot_checked type start _ same) (named_read family paths lower upper whole base _ (reads type start domainRead index lower upper same))
  let carried := retagRead (meaning_endpoint family paths lower upper).symm proofRead
    (section_index family paths lower upper whole faces base)
  exact ⟨.memberIdentity (shift domain) (shift first) (.variable 1),
    SignatureNativePrefixMemberIdentitySemantics.meaning family paths lower upper, _, ⟨carried.val, carried.property⟩⟩

section Resolver

variable {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits) (admitted : Admits (Map.identityMap scope.base))
  (choices : Choices B host) (codes : CodeSlots host site) (members : Slots host site)

private abbrev sourceCode := retained type start type converts external applications admitted
private abbrev known := openedDomain type start converts external applications admitted

private def resolveFrom (firstRead : Option (MemberRead host (opened type start) (shift first))) :
    Option (MemberRead host (opened type start) (.variable 0)) := by
  classical
  let known := known type start converts external applications admitted
  let domainRead := sourceCode type start converts external applications admitted
  exact match firstRead.bind (atNativeCode known),
      (atNativeCode known (endpointSlot type start converts external applications admitted)) with
  | some first, some last =>
    match first.select, last.select with
    | some lower, some upper =>
      if lowerNative : lower.value.thenMap (display type start domainRead).read = (prior type start).thenMap start.value then
        if upperNative : upper.value.thenMap (display type start domainRead).read = value type start then
          if same : identity type start = exactIdentity type start domainRead lower upper then
            some (slot type start domainRead rfl lower upper lowerNative upperNative same)
          else none
        else none
      else none
    | _, _ => none
  | _, _ => none

/-- Recover the original proof local from the earlier and new endpoints. -/
def resolve : Option (MemberRead host (opened type start) (.variable 0)) :=
  resolveFrom type start converts external applications admitted
    (readMember choices (openedCodes type start codes)
      (openedMembers type start converts external applications admitted members) (shift first))

/-- Carry the reached endpoint into the motive opening before checking
    the compact proof local against the original whole path. -/
def resolveWith (reads : MemberReader host site) : Option (MemberRead host (opened type start) (.variable 0)) :=
  (resolveFrom type start converts external applications admitted ((reads first).map fun before =>
    reindex before (scopeChange type start) (opening type start) rfl converts external applications admitted)).orElse
    fun _ => resolve type start converts external applications admitted choices codes members

local notation "OpenedCodes" => openedCodes type start codes
local notation "OpenedMembers" => openedMembers type start converts external applications admitted members
local notation "Domain" => sourceCode type start converts external applications admitted
local notation "DomainCode" => known type start converts external applications admitted
local notation "Family" => family type start (sourceCode type start converts external applications admitted)
private abbrev sourcePaths := (display type start (sourceCode type start converts external applications admitted)).motion
local notation "Paths" => sourcePaths type start converts external applications admitted

set_option backward.isDefEq.respectTransparency false in
theorem resolve_replays {left : SectionRead Family Paths (shift first)} {right : SectionRead Family Paths (.variable 1)}
    (foundLeft : (readMember choices OpenedCodes OpenedMembers (shift first)).bind (atNativeCode DomainCode) = some left)
    (foundRight : atNativeCode DomainCode (endpointSlot type start converts external applications admitted) = some right)
    {lower : SelectedMember Family Paths (shift first)} {upper : SelectedMember Family Paths (.variable 1)}
    (selectedLeft : left.select = some lower) (selectedRight : right.select = some upper)
    (lowerNative : lower.value.thenMap (display type start Domain).read = (prior type start).thenMap start.value)
    (upperNative : upper.value.thenMap (display type start Domain).read = value type start)
    (same : identity type start = exactIdentity type start Domain lower upper) :
    resolve type start converts external applications admitted choices codes members =
      some (slot type start Domain rfl lower upper lowerNative upperNative same) := by
  classical
  simp only [resolve, resolveFrom, foundLeft, foundRight]
  erw [selectedLeft, selectedRight]
  simp only [dite_eq_left lowerNative, dite_eq_left upperNative, dite_eq_left same]

variable {motive method last proof : RawTerm}

/-- Read the original J with reached child sections and their exact native
    reindexing when the motive needs the newly bound proof. -/
def elaborateWith (reads : MemberReader host site) :
    Option (Checked (first := first) (motive := motive) (source := method) (last := last) (proof := proof) type) :=
  SignatureNativeRawMotiveSlots.elaborateWith type converts external applications admitted codes members choices reads fun start =>
    resolveWith type start converts external applications admitted choices codes members reads

/-- The ordinary opened motive reader now has the actual proof local
    when its own endpoint comparisons succeed. -/
def elaborate : Option (Checked (first := first) (motive := motive) (source := method) (last := last) (proof := proof) type) :=
  SignatureNativeRawMotiveSlots.elaborate type converts external applications admitted codes members choices fun start =>
    resolve type start converts external applications admitted choices codes members

end Resolver

end
end NatCubical.Glue.Sections.SignatureNativeRawMotiveProofName
