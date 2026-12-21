import CubicalSignatureNativeCheckedLoopRoofContinuation
import CubicalSignatureNativePointedUniverseFreeTape
import CubicalSignatureNativeCheckedTorus
import CubicalSignatureNativeEndpointIdentitySubstitution

namespace NatCubical.Glue.Sections.SignatureNativeCheckedLoopTape

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawSignature)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedPointedLoop (AdmitsPoint installed finish loopType endpointRead loopPaths code motion written)
open SignatureNativePrefixMemberIdentitySemantics (derivation)
open SignatureNativePrefixMemberIdentitySemantics (SelectedMember lexicalProjection)
open SignatureNativeRawTapeCompiler (Head Tape Result compile compile_after_head readHead)
open SignatureNativeRawMemberSlotIdentityCompiler (State)
open SignatureNativeAutomaticPointQueries (native)
open SignatureNativeCheckedTorus (equalityHost)
open SignatureNativeCheckedLoopRoofContinuation (ArityIso extendModel extendModel_retains)
open SignatureNativeRawRoofInitiality (Model)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeCheckedLoopDisplays (underlying)
open SignatureNativePrefixGuardedEndpointSource
  (retainVariable retainVariable_endpoint retainVariable_motions weakenMeaning weakenMeaning_endpoint weakenMeaning_motions)
open SignatureNativePrefixGuardedFieldReference (retained_exact retainedMotion_exact)
open SignatureNativePrefixGuardedEndpoints (weakenMotions)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativeRawCodeFrontend (Read)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativeRawMemberSlotIdentityCompiler (readAtState nativeReader)
open SignatureNativeRawMemberSlotIdentityCompiler (atNativeCode memberIn sectionIn codeIn ScopedReader ReadTables)
open SignatureNativeDecodedBinderReplay (codes)
open SignatureNativeRawMemberIdentity (SectionRead)
open SignatureNativePrefixCheckedEndpointBoundaries (ValueRead)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixGuardedEndpointSource (Boundary)
open SignatureNativePrefixMemberIdentityTerminal (ThinAlong)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureKaposiKovacsDisplayedPathOverChange (ambientLift)
open SignatureNativePrefixComputedCodeIdentitySource (FibreAction)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (paths)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativeRawMemberSectionTransport (retagRead)
open SignatureNativeIntrinsicTapeCoverage (StateReady)
open SignatureNativeRawMemberSlotIdentityCompiler
  (lookup representedIdentity representedIn guardCertificateAt_recorded identity_head)
open SignatureNativeAutomaticPointQueries (choices)

universe u

noncomputable section

set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
variable (site : Site P.paths scope) (accepted : AdmitsPoint site host)

abbrev point := SignatureNativePointedUniverseFreeTape.point (host := host) site

/-- The checked identity declaration uses the actual newly bound point
twice and retains the entire chosen native endpoint display. -/
abbrev loop : Head host (point site (host := host)).bound loopType :=
  let member := endpointRead site host accepted
  .represented ⟨derivation (code site host) (motion site host) member member,
    (loopPaths site host accepted).1, SignatureNativeCheckedPointedLoop.boundary site host accepted,
    SignatureNativeCheckedPointedLoop.declaration site host accepted⟩

def tape : Tape host site written (finish site host accepted) :=
  (SignatureNativePointedUniverseFreeTape.tape site).append (.cons (loop site accepted) (.nil _))

variable {Allowed : ∀ {next old : Context.{u}}, Map next old → Prop}
variable (converts : ConversionReplay equalityHost.{u}.identity equalityHost.{u}.identity)
variable (external : Kernel equalityHost.{u} equalityHost.{u} Allowed)
variable (applications : ApplicationReads equalityHost.{u} equalityHost.{u} Allowed)
variable (identity : ∀ base : Context.{u}, Allowed (Map.identityMap base))

local notation "Driver" => native (B := B) converts external applications identity

private abbrev atPoint := (point site (host := equalityHost.{u})).bound
private abbrev decl := SignatureNativeCheckedPointedUniverse.declaration site equalityHost.{u}
private abbrev baseCode := (SignatureNativeCheckedPointedUniverse.freshTree site equalityHost.{u}).evaluate
private abbrev baseMotion := SignatureNativeCheckedPointedUniverse.motion site equalityHost.{u}

private abbrev codeRead : Read equalityHost.{u} (atPoint site) (.variable 1) :=
  Read.known (retainVariable (decl site) (baseCode site))
    (retainVariable_motions (decl site) (baseCode site) (baseMotion site))

private abbrev reached (state : State equalityHost.{u} site) :=
  (SignatureNativePointedUniverseFreeTape.result site converts external applications identity state).state

theorem retained_slot (state : State equalityHost.{u} site) :
    (reached site converts external applications identity state).codes.variableAt 1 = some (codeRead site) := rfl

private theorem code_endpoint : (codeRead site).tree.evaluate.endpoint = (code site equalityHost.{u}).endpoint :=
  (retainVariable_endpoint (decl site) (baseCode site)).trans
    ((SignatureNativeEndpointIdentitySubstitution.endpoint (weakenMeaning (decl site) (baseCode site)).endpoint).trans
      ((weakenMeaning_endpoint (decl site) (baseCode site)).trans (retained_exact (decl site)).symm))

private theorem checked_meaning_eq {scope : Scope.{u}} {there : Site P.paths scope} {written : SignatureKaposiKovacsSyntax.RawTerm}
    {first next : Meaning equalityHost.{u} there written} (reads : first.endpoint = next.endpoint) : first = next := by
  cases first with
  | mk first before action =>
    cases next with
    | mk next after later =>
      have names := Option.some.inj (before.symm.trans after)
      subst next
      cases action with
      | mk arrows _ _ =>
        cases later with
        | mk nextArrows _ _ =>
          have fields := (SignatureNativePrefixCodeLineModels.Endpoint.mk.injEq ..).mp reads
          have arrowEq : @arrows = @nextArrows := eq_of_heq fields.2
          cases arrowEq
          rfl

private theorem code_motions : HEq ((codeRead site).tree.motions (codeRead site).leaves) (motion site equalityHost.{u}) :=
  let moved := weakenMeaning_motions (decl site) (baseCode site) (baseMotion site)
  (eqRec_heq (retainVariable_endpoint (decl site) (baseCode site)).symm
    (reindexMotions (weakenMeaning (decl site) (baseCode site)).endpoint _ moved)).trans
    ((SignatureNativeEndpointIdentitySubstitution.motion (weakenMeaning (decl site) (baseCode site)).endpoint moved).trans
      ((eqRec_heq (weakenMeaning_endpoint (decl site) (baseCode site)).symm
        (weakenMotions (SignatureNativeCheckedPointedUniverse.boundary site equalityHost.{u}).rule (decl site).naming (baseMotion site))).trans
        (((heq_of_eq (retainedMotion_exact (decl site))).trans
          (eqRec_heq (retained_exact (decl site)).symm
            (weakenMotions (SignatureNativeCheckedPointedUniverse.boundary site equalityHost.{u}).rule (decl site).naming (baseMotion site)))).symm)))

private abbrev field : SignatureNativeRawTapeCompiler.Represented equalityHost.{u}
    (SignatureNativePointedUniverseFreeTape.sort site (host := equalityHost.{u})).bound (.variable 0) :=
  ⟨SignatureNativeCheckedPointedUniverse.freshTree site equalityHost.{u}, PUnit.unit,
    SignatureNativeCheckedPointedUniverse.boundary site equalityHost.{u}, decl site⟩

private abbrev fieldReplay :=
  codes equalityHost.{u} (.decoded (baseCode site).code) converts external applications (identity scope.base) (.variable 0)

private abbrev memberAtPoint : SignatureNativeRawMemberSlotTransport.MemberRead equalityHost.{u} (atPoint site) (.variable 0) :=
  @SignatureNativeRawMemberSlotEnvironment.fresh B (P.adjoinUniverse site.input) equalityHost.{u}
    (scope.bind .universeType) (SignatureNativePointedUniverseFreeTape.sort site (host := equalityHost.{u})).bound (@Allowed)
    converts external applications (identity scope.base) (.variable 0) (field site)

theorem member_slot (state : State equalityHost.{u} site) :
    (reached site converts external applications identity state).members.memberAt 0 =
      some (memberAtPoint site converts external applications identity) := rfl

private theorem member_endpoint : (memberAtPoint site converts external applications identity).type.endpoint =
    (codeRead site).tree.evaluate.endpoint :=
  (SignatureNativeDecodedProofContinuation.retained_exact (decl site) (fieldReplay site converts external applications identity)).trans
    ((retained_exact (decl site)).symm.trans (code_endpoint site).symm)

private theorem member_motions : HEq (memberAtPoint site converts external applications identity).paths
    ((codeRead site).tree.motions (codeRead site).leaves) := by
  have carried := SignatureNativeDecodedProofContinuation.retainedMotion_reads (decl site)
    (fieldReplay site converts external applications identity)
  exact carried.trans ((((heq_of_eq (retainedMotion_exact (decl site))).trans
    (eqRec_heq (retained_exact (decl site)).symm
      (weakenMotions (SignatureNativeCheckedPointedUniverse.boundary site equalityHost.{u}).rule (decl site).naming (baseMotion site)))).symm).trans
        (code_motions site).symm)

private theorem endpointRetagKeepsLexical {next : Scope.{u}} {reachedSite : Site P.paths next} {left right : Endpoint reachedSite.input}
    (same : left = right) {moves : Motions left} {raw : SignatureKaposiKovacsSyntax.RawTerm}
    (read : ValueRead moves equalityHost.{u} reachedSite raw) (located : read.index = Morphism.id reachedSite.input) :
    (retagRead same read located).val.lexical = read.lexical := by
  cases same
  rfl

private theorem motionRetagKeepsLexical {next : Scope.{u}} {reachedSite : Site P.paths next} {entry : Endpoint reachedSite.input}
    {left right : Motions entry} (same : left = right) {raw : SignatureKaposiKovacsSyntax.RawTerm}
    (read : {value : ValueRead left equalityHost.{u} reachedSite raw // value.index = Morphism.id reachedSite.input}) :
    (same ▸ read : {value : ValueRead right equalityHost.{u} reachedSite raw // value.index = Morphism.id reachedSite.input}).val.lexical =
      read.val.lexical := by
  cases same
  rfl

private theorem sectionReads {scope : Scope.{u}} {there : Site P.paths scope}
    (reader : ScopedReader equalityHost.{u} P) (table : ReadTables equalityHost.{u} there)
    {annotation : SignatureKaposiKovacsSyntax.RawTerm} (domain : Read equalityHost.{u} there annotation)
    (old : SignatureNativeRawMemberSlotTransport.MemberRead equalityHost.{u} there (.variable 0))
    (stored : table.members.memberAt 0 = some old) (family : old.type.endpoint = domain.tree.evaluate.endpoint)
    (motions : HEq old.paths (domain.tree.motions domain.leaves)) :
    ∃ checked : SectionRead domain.tree.evaluate (domain.tree.motions domain.leaves) (.variable 0),
      sectionIn reader table domain (.variable 0) = some checked ∧ checked.value.lexical = old.sectionRead.value.lexical := by
  let transported := retagRead family old.sectionRead.value old.sectionRead.sectionAt
  have exactMotion : (family ▸ old.paths) = domain.tree.motions domain.leaves :=
    eq_of_heq ((eqRec_heq family old.paths).trans motions)
  let aligned : {value : ValueRead (domain.tree.motions domain.leaves) equalityHost.{u} there (.variable 0) //
     value.index = Morphism.id there.input} := exactMotion ▸ transported
  let checked : SectionRead domain.tree.evaluate (domain.tree.motions domain.leaves) (.variable 0) :=
    ⟨aligned.val, aligned.property⟩
  have selected : lookup table.members domain (.variable 0) = some checked :=
    SignatureNativeRawMemberSlotIdentityCompiler.lookup_replays table.members domain stored family motions
  refine ⟨checked, ?_, ?_⟩
  · change (lookup table.members domain (.variable 0)).orElse _ = _
    rw [selected, Option.orElse_some]
  · exact (motionRetagKeepsLexical exactMotion transported).trans
      (endpointRetagKeepsLexical family old.sectionRead.value old.sectionRead.sectionAt)

private theorem point_section (state : State equalityHost.{u} site) :
    ∃ checked : SectionRead (codeRead site).tree.evaluate ((codeRead site).tree.motions (codeRead site).leaves) (.variable 0),
      sectionIn (nativeReader (choices B equalityHost.{u}) converts external applications)
        (reached site converts external applications identity state).readTables (codeRead site) (.variable 0) = some checked ∧
      checked.value.lexical = (memberAtPoint site converts external applications identity).sectionRead.value.lexical :=
  sectionReads (nativeReader (choices B equalityHost.{u}) converts external applications) _ (codeRead site)
    (memberAtPoint site converts external applications identity) (member_slot site converts external applications identity state)
    (member_endpoint site converts external applications identity) (member_motions site converts external applications identity)

private theorem representedAvailable {scope : Scope.{u}} {there : Site P.paths scope}
    (reader : ScopedReader equalityHost.{u} P) (table : ReadTables equalityHost.{u} there)
    {annotation : SignatureKaposiKovacsSyntax.RawTerm} (domain : Read equalityHost.{u} there annotation)
    (fallback : ∀ {written} (entry : Read equalityHost.{u} there written), Option
      (SignatureNativeGuardFibreCertificates.FibreCertificate (P := P) entry.tree.evaluate.endpoint (entry.tree.motions entry.leaves)))
    {cert : SignatureNativeGuardFibreCertificates.FibreCertificate (P := P) domain.tree.evaluate.endpoint (domain.tree.motions domain.leaves)}
    (codeAt : codeIn reader table annotation = some domain)
    {read : SectionRead domain.tree.evaluate (domain.tree.motions domain.leaves) (.variable 0)}
    (sectionAt : sectionIn reader table domain (.variable 0) = some read)
    {point : SignatureNativePrefixMemberIdentitySemantics.SelectedMember domain.tree.evaluate (domain.tree.motions domain.leaves) (.variable 0)}
    (checked : read.select = some point) (ordinary : (choices B equalityHost.{u}).requirements domain = none)
    (certificate : fallback domain = some cert) :
    representedIn (choices B equalityHost.{u}) reader table fallback annotation (.variable 0) (.variable 0) =
      some (SignatureNativeRawMemberIdentity.represented domain.tree.evaluate (domain.tree.motions domain.leaves)
        point point cert.naming cert.support cert.terminal.thin (Boundary.unconstrained _ _)) := by
  simp only [representedIn, codeAt, sectionAt, checked, ordinary, certificate, Option.bind_some]
  rfl

private theorem selected_eq {scope : Scope.{u}} {there : Site P.paths scope} {annotation written : SignatureKaposiKovacsSyntax.RawTerm}
    {chosen : Meaning equalityHost.{u} there annotation} {moves : Motions chosen.endpoint}
    (first next : SelectedMember chosen moves written) : first = next := by
  have sameTerms : first.inferred = next.inferred := Option.some.inj (first.checked.symm.trans next.checked)
  have sameMember := Option.some.inj (first.selected.symm.trans ((congrArg (equalityHost.{u}.atMember chosen.code) sameTerms).trans next.selected))
  have sameValues : first.value = next.value := by
    apply Morphism.ext
    funext X
    apply Map.equal_of_apply_eq
    intro d input
    have lift := ambientLift (Russell.decodeFibrant chosen.code.name) (chosen.endpoint.family X) (there.chart X)
      (Russell.decodeFibrant_reindex chosen.code.name (there.chart X))
    apply lift.ext
    · exact (congrArg (fun map => (map.map X).apply input) first.sectionAt).trans
        (congrArg (fun map => (map.map X).apply input) next.sectionAt).symm
    · exact congrArg (fun map => map.apply input) ((first.reads X).trans
        ((congrArg (fun member => (there.chart X).thenMap member.term.name) sameMember).trans (next.reads X).symm))
  cases first
  cases next
  cases sameTerms
  cases sameMember
  cases sameValues
  rfl

private theorem totalPullback_unique {A X Y Z : Presheaf.{u}} {f : Map X Z} {g : Map Y Z} {l : Map A X} {r : Map A Y}
    (first next : TotalPullback f g l r) : first = next := by
  have values : first.unpack = next.unpack :=
    first.hom_ext (first.unpack_left.trans next.unpack_left.symm) (first.unpack_right.trans next.unpack_right.symm)
  cases first
  cases next
  cases values
  rfl

private theorem represented_readback {scope : Scope.{u}} {there : Site P.paths scope} {annotation : SignatureKaposiKovacsSyntax.RawTerm}
    {first next : Meaning equalityHost.{u} there annotation} (same : first = next)
    {moves : Motions first.endpoint} {later : Motions next.endpoint} (motionReads : HEq moves later)
    (before : SelectedMember first moves (.variable 0)) (after : SelectedMember next later (.variable 0))
    (firstName : Naming first.endpoint moves) (nextName : Naming next.endpoint later)
    (firstSupport : EndpointSupport P first.endpoint) (nextSupport : EndpointSupport P next.endpoint)
    (firstThin : ThinAlong (first.endpoint.family P.terminal.obj).family.projection
      (Map.identityMap (there.input.space P.terminal.obj)))
    (nextThin : ThinAlong (next.endpoint.family P.terminal.obj).family.projection
      (Map.identityMap (there.input.space P.terminal.obj))) :
    SignatureNativeRawMemberIdentity.represented first moves before before firstName firstSupport firstThin (Boundary.unconstrained _ _) =
      SignatureNativeRawMemberIdentity.represented next later after after nextName nextSupport nextThin (Boundary.unconstrained _ _) := by
  cases same
  cases eq_of_heq motionReads
  cases selected_eq before after
  cases SignatureNativeEndpointIdentitySubstitution.naming_unique firstName nextName
  have support : @firstSupport = @nextSupport := by
    funext X Y Z f g fib
    exact totalPullback_unique (firstSupport f g fib) (nextSupport f g fib)
  cases support
  rfl

theorem selects_loop (state : State equalityHost.{u} site) (ready : StateReady state) :
    readHead Driver (reached site converts external applications identity state) loopType =
      some (loop site (host := equalityHost.{u}) rfl) := by
  let enclosed := reached site converts external applications identity state
  let domain := codeRead site
  have codeAt : readAtState (choices B equalityHost.{u}) converts external applications enclosed (.variable 1) = some domain := rfl
  obtain ⟨read, sectionAt, lexical⟩ := point_section site converts external applications identity state
  have codeSame : domain.tree.evaluate.code = (code site equalityHost.{u}).code :=
    Option.some.inj (domain.tree.evaluate.checked.symm.trans (code site equalityHost.{u}).checked)
  have accepts : (equalityHost.{u}.atMember domain.tree.evaluate.code read.value.lexical).isSome := by
    rw [codeSame, lexical]
    exact Option.isSome_of_eq_some (endpointRead site equalityHost.{u} rfl).selected
  obtain ⟨point, checkedPoint⟩ := Option.isSome_iff_exists.mp (read.select_exact.mpr accepts)
  have reachedReady := SignatureNativePointedUniverseFreeTape.compiled_ready site converts external applications identity state ready
  obtain ⟨stored, supported⟩ := Option.isSome_iff_exists.mp reachedReady.certificates
  obtain ⟨cert, certificate⟩ := guardCertificateAt_recorded (choices B equalityHost.{u}) converts external applications enclosed
    (retained_slot site converts external applications identity state) supported
  have resolverReturns :=
    representedAvailable (nativeReader (choices B equalityHost.{u}) converts external applications) enclosed.readTables domain
      (fun {_} entry => SignatureNativeRawMemberSlotIdentityCompiler.guardCertificateAt (choices B equalityHost.{u})
        converts external applications enclosed entry)
      codeAt sectionAt checkedPoint rfl certificate
  let canonical : SignatureNativeRawTapeCompiler.Represented equalityHost.{u} (atPoint site)
      (.memberIdentity (.variable 1) (.variable 0) (.variable 0)) :=
    SignatureNativeRawMemberIdentity.represented (code site equalityHost.{u}) (motion site equalityHost.{u})
      (endpointRead site equalityHost.{u} rfl) (endpointRead site equalityHost.{u} rfl)
      (SignatureNativePrefixGuardedFieldReference.retainedNaming (decl site))
      (SignatureNativePrefixGuardedFieldReference.retainedSupport (decl site))
      (SignatureNativePrefixGuardedFieldReference.retainedThin (decl site)) (SignatureNativeCheckedPointedLoop.boundary site equalityHost.{u} rfl)
  have canonicalReads : (Head.represented canonical : Head equalityHost.{u} (atPoint site) loopType) = loop site rfl := rfl
  have same := represented_readback (checked_meaning_eq (code_endpoint site)) (code_motions site)
    point (endpointRead site equalityHost.{u} rfl) cert.naming
    (SignatureNativePrefixGuardedFieldReference.retainedNaming (decl site)) cert.support
    (SignatureNativePrefixGuardedFieldReference.retainedSupport (decl site)) cert.terminal.thin
    (SignatureNativePrefixGuardedFieldReference.retainedThin (decl site))
  have actual : representedIdentity (choices B equalityHost.{u}) converts external applications enclosed
      (.variable 1) (.variable 0) (.variable 0) = some canonical := resolverReturns.trans (congrArg some same)
  have first : (Driver).represented enclosed (.memberIdentity (.variable 1) (.variable 0) (.variable 0)) = some canonical := by
    change (representedIdentity (choices B equalityHost.{u}) converts external applications enclosed _ _ _).orElse _ = _
    rw [actual, Option.orElse_some]
  have concrete : (SignatureNativeRawMemberSlotIdentityCompiler.resolver (choices B equalityHost.{u}) converts external applications identity).represented
      enclosed (.memberIdentity (.variable 1) (.variable 0) (.variable 0)) = some canonical := first
  change readHead Driver enclosed (.decode (.memberIdentity (.variable 1) (.variable 0) (.variable 0))) = _
  simp only [readHead, concrete, canonicalReads]

/-- The checked loop result retains both point slots and the actual
successor state of the default compiler. -/
def nativeResult (state : State equalityHost.{u} site) : Result Driver site written :=
  ⟨_, _, _, tape site rfl, (tape site rfl).finalState Driver state⟩

/-- The default native compiler selects exactly the original unannotated
universe, point, and complete loop installation. -/
theorem compile_block (state : State equalityHost.{u} site) (ready : StateReady state) :
    compile Driver site state written = some (nativeResult site converts external applications identity state) :=
  (tape site rfl).compile_replays Driver state
    ⟨rfl, SignatureNativePointedUniverseFreeTape.selects_point site converts external applications identity state,
      selects_loop site converts external applications identity state ready, True.intro⟩

theorem compile_default (state : State equalityHost.{u} site) (ready : StateReady state) :
    ∃ result, compile Driver site state written = some result ∧
      SignatureKaposiKovacsSyntax.checkSignature equalityHost.{u} scope written = some result.finalScope :=
  ⟨_, compile_block site converts external applications identity state ready, SignatureNativeRawTapeCompiler.accepted Driver _⟩

theorem compiled_ready (state : State equalityHost.{u} site) (ready : StateReady state) :
    StateReady (nativeResult site converts external applications identity state).state :=
  StateReady.advance converts external applications identity _
    (SignatureNativePointedUniverseFreeTape.compiled_ready site converts external applications identity state ready)
    (selects_loop site converts external applications identity state ready)

/-- The exact default compiler output has the chosen circle completion
over an earlier roof-initial model. The old model remains the given one. -/
def compiledModel (state : State equalityHost.{u} site) (small : ∀ X : P.models.Obj, Small.{u} (site.input.space X))
    (isomorphic : ArityIso site) (prior : Model P) :
    Model (nativeResult site converts external applications identity state).finalPrefix :=
  extendModel site equalityHost.{u} rfl small isomorphic prior

theorem compiledModel_retains (state : State equalityHost.{u} site) (small : ∀ X : P.models.Obj, Small.{u} (site.input.space X))
    (isomorphic : ArityIso site) (prior : Model P) :
    (underlying site equalityHost.{u} rfl
      (compiledModel site converts external applications identity state small isomorphic prior).object).old = prior.object :=
  extendModel_retains site equalityHost.{u} rfl small isomorphic prior

end
end NatCubical.Glue.Sections.SignatureNativeCheckedLoopTape
