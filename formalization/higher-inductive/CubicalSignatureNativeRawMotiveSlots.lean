import CubicalSignatureNativeRawMotiveRetention
import CubicalSignatureNativeRawDependentMemberJFrontend

namespace NatCubical.Glue.Sections.SignatureNativeRawMotiveSlots

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint)
open SignatureNativePrefixBasedMotiveSite (opened binder prior chart_old value reachedArgument chart_reached start_index)
open SignatureNativePrefixBasedContext (reached_index)
open SignatureNativePrefixExpressions (Morphism projection)
open SignatureNativePrefixTermExpressions (Member Substitution nativeObservation)
open SignatureNativePrefixNativePullbackDisplays (meaning meaningPullback)
open SignatureNativePrefixEvaluatedFibreLifts (lift lift_parameter lift_payload)
open SignatureLexicalChartReindex (observeMember decodedMap_observe)
open SignatureNativeRawMotiveRetention (scopeChange shift retained)
open SignatureNativeRawCodeFrontend (CodeSlots Read)
open SignatureNativeRawMemberSlotTransport (MemberRead reindex)
open SignatureNativeRawMemberSlotEnvironment (Slots)
open SignatureNativeCodeSlotResolver (Choices)
open SignatureNativeRawMemberSlotIdentityCompiler (readCode lookup lookup_replays scoped_identity_replays)
open SignatureNativeRawMemberIdentity (SectionRead readFrom)
open SignatureNativeRawMemberSlotJ (MemberReader)
open SignatureNativePrefixMemberIdentitySemantics (SelectedMember)
open SignatureNativeRawDependentMemberJFrontend (OpenedMotive Checked)

universe u

noncomputable section
set_option maxHeartbeats 1700000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {domainSource first : RawTerm} (type : CodeRead host site domainSource) (start : Endpoint type first)

/-- The actual two-slot opening projects to the same earlier site in
    both the native arity and lexical context. -/
def opening : Substitution (opened type start) site :=
  ⟨prior type start, (binder type start).forget, chart_old type start⟩

private abbrev endCode := (binder type start).forget.thenMap type.code.name
private abbrev endName := SignatureLexical.member (binder type start).forget type.code.name
  (binder type start).endpoint (binder type start).endpoint_over

private theorem endName_observes : observeMember (endName type start) =
    (binder type start).endpoint.thenMap (Russell.decoded.reindexFamilyMap type.code.name).value := by
  let member := endName type start
  have unlift : member.term.name.thenMap (SignatureLexical.decodedMap (binder type start).forget type.code.name).value =
      (binder type start).endpoint :=
    Map.equal_of_apply_eq fun probe => SignatureLexical.member_reads (binder type start).forget type.code.name
      (binder type start).endpoint (binder type start).endpoint_over probe
  exact (congrArg member.term.name.thenMap (decodedMap_observe (binder type start).forget type.code.name).symm).trans
    (congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap type.code.name).value) unlift)

/-- The new endpoint local is read as the upper end of the actual whole
    native path in the based arity. -/
def endpointMember : Member host (opened type start) (.variable 1) where
  lexical := .core (.member (endCode type start) (endName type start))
  checked := rfl
  code := endCode type start
  member := endName type start
  erased := rfl
  native := value type start
  reads X := by
    let openedDomain := site.positiveBinder type.code type.index type.agrees
    let shift := (reachedArgument type start).map X
    let observe := (Russell.decoded.reindexFamilyMap type.code.name).value
    have seen : (openedDomain.chart X).thenMap observe =
        ((site.selectedMember type.index).map X).thenMap (nativeObservation X) :=
      site.positive_chart_payload type.code type.index type.agrees X
    exact (congrArg ((opened type start).chart X).thenMap (endName_observes type start)).trans
      ((congrArg (fun chart => chart.thenMap observe) (chart_reached type start X)).trans
        (congrArg shift.thenMap seen))

theorem endpoint_index : (endpointMember type start).index = (prior type start).thenMap type.index :=
  reached_index (projection P.paths) type.index start.value (start_index type start)

variable {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits) (identity : Admits (Map.identityMap scope.base))

private abbrev domainRead := retained type start type converts external applications identity
private abbrev domainMeaning (domain : CodeRead host (opened type start) (shift domainSource)) :=
  meaning (opened type start) domain.code domain.checked domain.index domain.agrees
private abbrev display (domain : CodeRead host (opened type start) (shift domainSource)) :=
  meaningPullback (opened type start) domain.code domain.checked domain.index domain.agrees

private theorem endpoint_fits (domain : CodeRead host (opened type start) (shift domainSource))
    (index : domain.index = (prior type start).thenMap type.index) :
    (endpointMember type start).native.thenMap (projection P.paths) =
      (Morphism.id (opened type start).input).thenMap domain.index :=
  (endpoint_index type start).trans (index.symm.trans (Morphism.ext (funext fun _ => rfl)))

/-- The actual endpoint is a section of the weakened original domain.
    Its lexical and native contents are the original slot-one read. -/
def endpointSlotAt (domain : CodeRead host (opened type start) (shift domainSource))
    (index : domain.index = (prior type start).thenMap type.index) : MemberRead host (opened type start) (.variable 1) := by
  let chosen := endpointMember type start
  let fits := endpoint_fits type start domain index
  let copied := lift (display type start domain).cartesian (Morphism.id (opened type start).input) chosen.native fits
  exact ⟨shift domainSource, domainMeaning type start domain, (display type start domain).motion,
    ⟨⟨chosen.lexical, chosen.checked, chosen.code, chosen.member, chosen.erased, copied, fun X =>
      (chosen.reads X).trans
        ((congrArg (fun map => (map.map X).thenMap (nativeObservation X))
          (lift_payload (display type start domain).cartesian (Morphism.id (opened type start).input) chosen.native fits).symm).trans
          (congrArg (copied.map X).thenMap ((display type start domain).payload X)))⟩,
      lift_parameter (display type start domain).cartesian (Morphism.id (opened type start).input) chosen.native fits⟩⟩

abbrev endpointSlot := endpointSlotAt type start (domainRead type start converts external applications identity) rfl

/-- The active interpreted family of the new endpoint is the old native
    carrier's precise pullback into the two-slot opening. -/
def openedDomain : Read host (opened type start) (shift domainSource) :=
  let retained := domainRead type start converts external applications identity
  Read.known (domainMeaning type start retained) (display type start retained).motion

variable (codes : CodeSlots host site) (members : Slots host site)

/-- Both local J variables are members. Every previously read code
    still has its original interpretation through the opening. -/
def openedCodes : CodeSlots host (opened type start) where
  variableAt
    | 0 | 1 => none
    | slot + 2 => (codes.variableAt slot).map
      (Read.retain slot (opening type start) (ScopeWeakening.motive scope (binder type start)) rfl)

/-- The endpoint and the older members are installed in the same raw
    table used by the recursive identity-code reader. -/
def openedMembers (proof : Option (MemberRead host (opened type start) (.variable 0)) := none) :
    Slots host (opened type start) where
  memberAt
    | 0 => proof
    | 1 => some (endpointSlot type start converts external applications identity)
    | slot + 2 => (members.memberAt slot).map (fun before =>
      reindex (raw := .variable slot) before (scopeChange type start) (opening type start) rfl converts external applications identity)

theorem openedMembers_endpoint :
    (openedMembers type start converts external applications identity members).memberAt 1 =
      some (endpointSlot type start converts external applications identity) := rfl

theorem openedMembers_proof (proof : MemberRead host (opened type start) (.variable 0)) :
    (openedMembers type start converts external applications identity members (some proof)).memberAt 0 = some proof := rfl

theorem openedCodes_older (slot : Nat) :
    (openedCodes type start codes).variableAt (slot + 2) = (codes.variableAt slot).map
      (Read.retain slot (opening type start) (ScopeWeakening.motive scope (binder type start)) rfl) := rfl

theorem openedMembers_older (slot : Nat) :
    (openedMembers type start converts external applications identity members).memberAt (slot + 2) =
      (members.memberAt slot).map (fun before =>
        reindex (raw := .variable slot) before (scopeChange type start) (opening type start) rfl
          converts external applications identity) := rfl

/-- The same recursive raw reader interprets an identity motive in the
    actual opened telescope, including occurrences of its endpoint. -/
def readMotive (choices : Choices B host) (written : RawTerm)
    (proof : Option (MemberRead host (opened type start) (.variable 0)) := none) : Option (OpenedMotive type start written) :=
  (readCode choices (openedCodes type start codes) (openedMembers type start converts external applications identity members proof)
    written).map fun found => ⟨found.tree.evaluate, found.tree.motions found.leaves⟩

theorem readMotive_replays (choices : Choices B host) {written : RawTerm}
    {found : Read host (opened type start) written}
    (result : readCode choices (openedCodes type start codes)
      (openedMembers type start converts external applications identity members) written = some found) :
    readMotive type start converts external applications identity codes members choices written =
      some ⟨found.tree.evaluate, found.tree.motions found.leaves⟩ := by
  simp only [readMotive, result, Option.map_some]

private abbrev nativeDomain := openedDomain type start converts external applications identity

theorem endpoint_lookup :
    ∃ candidate, lookup (openedMembers type start converts external applications identity members)
        (nativeDomain type start converts external applications identity) (.variable 1) = some candidate := by
  exact ⟨_, lookup_replays (openedMembers type start converts external applications identity members)
    (nativeDomain type start converts external applications identity)
    (openedMembers_endpoint type start converts external applications identity members) rfl HEq.rfl⟩

variable (choices : Choices B host) {slot : Nat}

local notation "OpenedCodes" => openedCodes type start codes
local notation "OpenedMembers" => openedMembers type start converts external applications identity members
local notation "NativeDomain" => nativeDomain type start converts external applications identity
private abbrev nativeFamily := (nativeDomain type start converts external applications identity).tree.evaluate
private abbrev nativePaths := (nativeDomain type start converts external applications identity).tree.motions
  (nativeDomain type start converts external applications identity).leaves
local notation "Family" => nativeFamily type start converts external applications identity
local notation "Paths" => nativePaths type start converts external applications identity

/-- An identity motive genuinely depending on the new endpoint is
    accepted by the ordinary reader. The endpoint section comes from
    the opened whole argument, with its exact displayed interpretation. -/
theorem endpoint_identity_replays
    (domainRead : readCode choices OpenedCodes OpenedMembers (shift domainSource) = some NativeDomain)
    {left : SectionRead Family Paths (.variable (slot + 2))}
    (prior : lookup OpenedMembers NativeDomain (.variable (slot + 2)) = some left)
    {result : SignatureSurface.Term (scope.underMotive (binder type start)).total russellUniverse.{u}}
    (lexical : RawTerm.code host (scope.underMotive (binder type start))
      (.memberIdentity (shift domainSource) (.variable (slot + 2)) (.variable 1)) = some result) :
    ∃ (a : SelectedMember Family Paths (.variable (slot + 2))) (b : SelectedMember Family Paths (.variable 1)),
      let found := SignatureNativeRawMemberIdentity.read Family Paths a b
      readMotive type start converts external applications identity codes members choices
          (.memberIdentity (shift domainSource) (.variable (slot + 2)) (.variable 1)) =
        some ⟨found.tree.evaluate, found.tree.motions found.leaves⟩ := by
  obtain ⟨candidate, found⟩ := endpoint_lookup type start converts external applications identity members
  obtain ⟨output, outputAt, _⟩ := Option.bind_eq_some_iff.mp lexical
  obtain ⟨domain, domainAt, first, last, firstAt, lastAt, _⟩ :=
    (RawTerm.member_identity_iff host (scope.underMotive (binder type start)) _ _ _ output).mp outputAt
  have same := Option.some.inj ((Family).checked.symm.trans domainAt)
  cases same
  rw [left.value.checked, Option.bind_some] at firstAt
  rw [candidate.value.checked, Option.bind_some] at lastAt
  have firstSome := left.select_exact.mpr (by rw [firstAt]; rfl)
  have lastSome := candidate.select_exact.mpr (by rw [lastAt]; rfl)
  obtain ⟨a, firstConversion⟩ := Option.isSome_iff_exists.mp firstSome
  obtain ⟨b, lastConversion⟩ := Option.isSome_iff_exists.mp lastSome
  refine ⟨a, b, readMotive_replays type start converts external applications identity codes members choices ?_⟩
  have replay : readCode choices OpenedCodes OpenedMembers
      (.memberIdentity (shift domainSource) (.variable (slot + 2)) (.variable 1)) =
      readFrom Family Paths left candidate := by
    apply scoped_identity_replays
    · exact domainRead
    · exact prior
    · exact found
  exact replay.trans (by simp only [readFrom, firstConversion, lastConversion])

variable {motive method last proof : RawTerm}

/-- Use the same opened motive with the evaluator's reached child sections. -/
def elaborateWith (reads : MemberReader host site)
    (boundProof : ∀ start : Endpoint type first, Option (MemberRead host (opened type start) (.variable 0)) := fun _ => none) :
    Option (Checked (first := first) (motive := motive) (source := method) (last := last) (proof := proof) type) :=
  SignatureNativeRawDependentMemberJFrontend.elaborateWith type
    (fun start => readMotive type start converts external applications identity codes members choices motive (boundProof start)) reads

/-- Read the actual dependent motive and the original method, proof,
    and endpoints from the reached lexical environment. -/
def elaborate (boundProof : ∀ start : Endpoint type first, Option (MemberRead host (opened type start) (.variable 0)) := fun _ => none) :
    Option (Checked (first := first) (motive := motive) (source := method) (last := last) (proof := proof) type) :=
  SignatureNativeRawDependentMemberJFrontend.elaborate type choices codes members fun start =>
    readMotive type start converts external applications identity codes members choices motive (boundProof start)

end
end NatCubical.Glue.Sections.SignatureNativeRawMotiveSlots
