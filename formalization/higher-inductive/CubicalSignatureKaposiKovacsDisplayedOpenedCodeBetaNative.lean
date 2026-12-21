import CubicalSignatureKaposiKovacsDisplayedCodeJNativeSpecialization
import CubicalSignatureMemberIdentitySubstitution

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedOpenedCodeBetaNative

open SignatureIdentityCompiler (Context MemberIdentity)
open SignatureSurface (Term MemberAt SectionAt)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode ScopeWeakening CodeWitness)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading CoreRead)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive (openedScope openedErase PathInput Checked original_code)
open SignatureKaposiKovacsDisplayedVaryingJ (binder)
open SignatureKaposiKovacsDisplayedCodeJNativeSpecialization
  (readingValue universeRead read_j_call actual_reflexive_specialization innerBody innerMethod reflexiveInput)

open BoundSides (CubeSub)

universe u

open SignatureKaposiKovacsDisplayedRecursiveArgument
  (Source identityDomain identity_site_reads tryLiftAt run_lift_code_exact predicate_agreement)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember memberInPrefix memberInPrefix_parameter memberIdentityChecked)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open SignatureKaposiKovacsDisplayedVaryingJ (promoteWitness apply_universal_body evaluate_universal_agrees evaluateUniversal_promote)

noncomputable section

private abbrev memberChart {X : Context.{u}} {code : Map X russellUniverse.{u}} (value : MemberAt code) :=
  value.term.name.thenMap (universeRead code)

private theorem chart_cast {X : Context.{u}} {before next : Map X russellUniverse.{u}}
    (same : before = next) (value : MemberAt before) :
    memberChart (show MemberAt next from same ▸ value) = memberChart value := by
  cases same
  rfl

/-- Strict substitution into the code of a reflexive identity depends
on the full original member at the specialized parameter. -/
theorem reflexive_identity_specializes {X Y : Context.{u}} (change : Map Y X)
    {before : Map X russellUniverse.{u}} {after : Map Y russellUniverse.{u}}
    (old : MemberAt before) (next : MemberAt after)
    (codes : change.thenMap before = after) (members : change.thenMap (memberChart old) = memberChart next) :
    change.thenMap (MemberIdentity.reflexive before old.term.name old.atParameter).code =
      (MemberIdentity.reflexive after next.term.name next.atParameter).code := by
  let first := MemberIdentity.reflexive before old.term.name old.atParameter
  let last := MemberIdentity.reflexive after next.term.name next.atParameter
  have same : first.substitute change = last :=
    MemberIdentity.eq_of_endpoints codes
      ((first.substitute_endpoint change false).trans members)
      ((first.substitute_endpoint change true).trans members)
  exact (first.substitute_code change).symm.trans (congrArg MemberIdentity.code same)

private theorem at_checked_member {H : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
    {source written : RawTerm} (domain : CheckedCode H over source) (reading : Reading H over written)
    (admitted : H.identity.converts reading.ordinaryCode domain.code.name) :
    H.atMember domain.code reading.lexical = some ((H.identity.sound admitted) ▸ reading.ordinaryMember) := by
  unfold Host.atMember
  rw [reading.erases]
  exact (H.identity.member_eq_some _ _).mpr ⟨admitted, rfl⟩

theorem constant_call_code {H : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
    {source bodySource methodSource endpointSource proofSource : RawTerm}
    (domain : CheckedCode H over source)
    {body : CheckedCode H (scope := openedScope domain) (openedErase domain) bodySource}
    {method : Reading H over methodSource} {endpoint : CheckedCode H over endpointSource}
    {input : PathInput domain endpoint proofSource} {checked : Checked domain body method}
    (call : Checked.JCall checked endpoint input)
    (name : body.code.name = (binder domain).forget.thenMap domain.code.name) :
    call.reading.ordinaryCode = domain.code.name :=
  (congrArg call.result.arguments.identity.thenMap ((original_code domain body checked.native).trans name)).trans
    (Map.equal_of_apply_eq fun entry => congrArg domain.code.name.apply (call.result.arguments.parameter_at entry))

private theorem withDisplay_parameter {H : Host.{u}} {scope : Scope.{u}} {P : Context.{u}}
    {over : Map P scope.total} {raw : RawTerm} (core : CoreRead H scope raw) (witness : CodeWitness (over.thenMap core.code))
    (shown : Map P (core.domain witness).family.total)
    (agrees : shown.thenMap (core.domain witness).family.projection = Map.identityMap P) :
    (core.withDisplay witness shown agrees).parameter = Map.identityMap P := agrees

/-- A constant-code J can be used as a member of its original domain
when its result predicate is the actual retained domain predicate. -/
theorem constant_code_j_lifts {H : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
    {source bodySource methodSource endpointSource proofSource : RawTerm}
    (domain : CheckedCode H over source)
    {body : CheckedCode H (scope := openedScope domain) (openedErase domain) bodySource}
    {method : Reading H over methodSource} {endpoint : CheckedCode H over endpointSource}
    {input : PathInput domain endpoint proofSource} {checked : Checked domain body method}
    (call : Checked.JCall checked endpoint input)
    (converts : H.identity.converts call.reading.ordinaryCode domain.code.name)
    (predicate : call.atResult = promoteWitness domain.witness) :
    ∃ lifted, tryLiftAt domain call.reading = some lifted := by
  let reading := call.reading
  let requested : Source reading domain.code (Map.identityMap scope.total) := ⟨converts⟩
  let original := identityDomain domain
  let site := memberInPrefix over domain.code requested.member
  have parameter : site.thenMap original.parameters = Map.identityMap P :=
    Map.equal_of_apply_eq (memberInPrefix_parameter over domain.code requested.member)
  have found : site.thenMap original.universal = reading.universal :=
    (congrArg (fun map => map.thenMap (universeRead domain.code.name)) (identity_site_reads requested)).trans
      requested.universal_read
  have fits : reading.universal.thenMap Russell.decoded.projection = (Map.identityMap P).thenMap (over.thenMap domain.code.name) :=
    (congrArg (fun map => map.thenMap Russell.decoded.projection) found.symm).trans
      ((congrArg site.thenMap original.universal_over).trans
        (congrArg (fun map => map.thenMap (over.thenMap domain.code.name)) parameter))
  have requestedCode : site.thenMap original.codeAt = domain.witness.apply (Map.identityMap P) reading.universal fits :=
    (domain.witness.apply_substitute site original.parameters original.universal original.universal_over).symm.trans
      (predicate_agreement domain.witness domain.witness (site.thenMap original.parameters) (Map.identityMap P)
        (site.thenMap original.universal) reading.universal
        (congrArg (PredicateAt.ofWitness domain.witness) parameter) found _ fits)
  let result := call.core.domain call.witness
  have readParameter : reading.parameter = Map.identityMap P := by
    change call.reading.parameter = _
    unfold Checked.JCall.reading
    exact withDisplay_parameter _ _ _ _
  have readMember : reading.universal = result.universal := congrArg (fun map => map.thenMap result.universal) readParameter
  have readCode : reading.displayedCode = result.codeAt := congrArg (fun map => map.thenMap result.codeAt) readParameter
  have computes := apply_universal_body (over.thenMap call.core.code) call.atResult call.result_code
    (Map.identityMap P) result.universal result.universal_over
  have originalCode : reading.displayedCode = domain.witness.apply (Map.identityMap P) reading.universal fits :=
    readCode.trans (computes.trans ((evaluate_universal_agrees predicate readMember.symm _
      (fits.trans domain.witness.over.symm)).trans
      (evaluateUniversal_promote domain.witness (Map.identityMap P) reading.universal fits)))
  have equality := requestedCode.trans originalCode.symm
  apply Option.isSome_iff_exists.mp
  unfold tryLiftAt
  rw [Source.check_exact requested]
  dsimp only
  rw [run_lift_code_exact original requested site (identity_site_reads requested) equality]
  rfl

section Actual

open SignatureKaposiKovacsDisplayedRecursiveJ.Example (host previous erase domain observedPoint)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive.Example (inheritedBody)
open SignatureKaposiKovacsDisplayedOpenedCodeJExample (boundInput identityBody)
open SignatureKaposiKovacsDisplayedCodeMotiveScope (boundEndpointCode)

private abbrev outer := binder domain
private abbrev restriction := outer.refl
private abbrev innerTerm := SignatureKaposiKovacsDisplayedOpenedCodeJExample.written
private abbrev reflectedTerm := SignatureKaposiKovacsDisplayedGeneralCodeMotive.Example.written

def methodSource : RawTerm := .memberRefl (.variable 1) reflectedTerm

private theorem inherited_name : inheritedBody.code.name = outer.forget.thenMap domain.code.name :=
  (Classical.choose_spec ((ScopeWeakening.motive previous outer).variable_code domain.checked)).2

private theorem inner_body_name : innerBody.code.name = (binder inheritedBody).forget.thenMap inheritedBody.code.name :=
  (Classical.choose_spec ((ScopeWeakening.motive (openedScope domain) (binder inheritedBody)).variable_code inheritedBody.checked)).2

private theorem type_at_reflexivity :
    restriction.thenMap inheritedBody.code.name = domain.code.name :=
  (congrArg restriction.thenMap inherited_name).trans
    (Map.equal_of_apply_eq fun entry => congrArg domain.code.name.apply (outer.refl_over entry))

private def nativeReflexivity {Γ : Context.{u}} {code : Map Γ russellUniverse.{u}}
    (member : MemberAt code) :
    MemberAt (MemberIdentity.reflexive code member.term.name member.atParameter).code :=
  let id := MemberIdentity.reflexive code member.term.name member.atParameter
  cast (congrArg SectionAt id.code_decodes.symm)
    ⟨Term.named (MemberIdentity.refl code member.term.name member.atParameter), fun _ => rfl⟩

/-- The existing opened identity body and the written method have the
same exact native code after specializing the whole inner J. -/
theorem actual_native_identity_specialization :
    ∃ (opened : Term (openedScope domain).total russellUniverse.{0})
      (methodType : Map previous.total russellUniverse.{0}) (proof : MemberAt methodType),
      RawTerm.code host (openedScope domain) identityBody = some opened ∧
        RawTerm.elaborate host previous methodSource = some (.core (.member methodType proof)) ∧
        restriction.thenMap opened.name = methodType := by
  obtain ⟨nested, reflected, nestedAt, reflectedAt, values, nestedNative, reflectedNative⟩ := actual_reflexive_specialization
  obtain ⟨_, nestedCall, _, nestedEq⟩ :=
    read_j_call inheritedBody innerBody innerMethod (boundEndpointCode domain) boundInput nestedAt
  obtain ⟨_, reflectedCall, _, reflectedEq⟩ :=
    read_j_call domain inheritedBody observedPoint domain reflexiveInput reflectedAt
  have nestedFits : nested.ordinaryCode = inheritedBody.code.name :=
    (congrArg Reading.ordinaryCode nestedEq).trans (constant_call_code inheritedBody nestedCall inner_body_name)
  have reflectedFits : reflected.ordinaryCode = domain.code.name :=
    (congrArg Reading.ordinaryCode reflectedEq).trans (constant_call_code domain reflectedCall inherited_name)
  let nestedMember : MemberAt inheritedBody.code.name := nestedFits ▸ nested.ordinaryMember
  let reflectedMember : MemberAt domain.code.name := reflectedFits ▸ reflected.ordinaryMember
  let nestedIdentity := MemberIdentity.reflexive inheritedBody.code.name nestedMember.term.name nestedMember.atParameter
  let reflectedIdentity := MemberIdentity.reflexive domain.code.name reflectedMember.term.name reflectedMember.atParameter
  have nestedMemberAt : host.atMember inheritedBody.code nested.lexical = some nestedMember :=
    at_checked_member inheritedBody nested nestedFits
  have reflectedMemberAt : host.atMember domain.code reflected.lexical = some reflectedMember :=
    at_checked_member domain reflected reflectedFits
  have nativeIdentity : RawTerm.code host (openedScope domain) identityBody = some (Term.named nestedIdentity.code) := by
    change (RawTerm.elaborate host (openedScope domain) (.memberIdentity (.variable 3) innerTerm innerTerm)).bind Host.asCode = _
    rw [RawTerm.elaborate.eq_3]
    simp only [Option.bind_eq_bind, inheritedBody.checked, Option.bind_some, nestedNative, nestedMemberAt, Option.pure_def]
    rfl
  have nativeMethod : RawTerm.elaborate host previous methodSource =
      some (.core (.member reflectedIdentity.code (nativeReflexivity reflectedMember))) := by
    unfold methodSource
    rw [RawTerm.elaborate.eq_4]
    simp only [Option.bind_eq_bind, domain.checked, Option.bind_some, reflectedNative, reflectedMemberAt]
    rfl
  have points : restriction.thenMap (memberChart nestedMember) = memberChart reflectedMember :=
    (congrArg restriction.thenMap (chart_cast nestedFits nested.ordinaryMember)).trans
      (values.trans (chart_cast reflectedFits reflected.ordinaryMember).symm)
  exact ⟨Term.named nestedIdentity.code, reflectedIdentity.code, nativeReflexivity reflectedMember,
    nativeIdentity, nativeMethod, reflexive_identity_specializes restriction nestedMember reflectedMember type_at_reflexivity points⟩

/-- Any accepted opened body and accepted reading of the actual
written method share that strict native specialization. -/
theorem native_identity_method_compatibility
    (body : CheckedCode host (openedErase domain) identityBody) (method : Reading host erase methodSource) :
    method.ordinaryCode = restriction.thenMap body.code.name := by
  obtain ⟨opened, code, proof, rawBody, rawMethod, specializes⟩ := actual_native_identity_specialization
  have bodyEq : body.code = opened := Option.some.inj (body.checked.symm.trans rawBody)
  have methodEq := Option.some.inj (rawMethod.symm.trans method.checked)
  have methodCode := Option.some.inj ((congrArg Value.eraseCore methodEq).trans method.erases)
  exact (SignatureSurface.Synthesized.member.inj methodCode).1.symm.trans
    (specializes.symm.trans (congrArg (fun t : Term (openedScope domain).total russellUniverse.{0} =>
      restriction.thenMap t.name) bodyEq.symm))

open SignatureKaposiKovacsDisplayedRecursiveJ.Example (state code_available point_available)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive.Example (actual_code_j history_opened_body)
open SignatureKaposiKovacsDisplayedCodeMotiveScope (read_reflexive_path_replays)
open SignatureKaposiKovacsDisplayedRecursiveAtoms
  (Readback MemberBetas MemberJs CodeRules noCodeRules readCodeWith readMember readMemberWith readCodePathWith
   evaluate evaluateWith evaluate_code_j_hook evaluate_reflexive_with reflexive reflexive_predicate)
open SignatureKaposiKovacsDisplayedCompilationTrace (History)

private abbrev history := state.accepted
private abbrev betas : MemberBetas host (scope := previous) erase := history.proofMotiveReads
private abbrev calls : MemberJs host (scope := previous) erase := history.proofMotiveCalls
private abbrev rules : CodeRules host (scope := previous) erase := history.codeMotiveRules

private theorem current_code :
    readCodeWith history.roots history.atomCodes history.members betas (.variable 1) calls rules = some domain :=
  code_available

private theorem current_point :
    readMemberWith history.roots history.atomCodes history.members betas (.variable 0) calls rules = some observedPoint :=
  point_available

theorem inner_default_read {value : Reading host erase reflectedTerm}
    (found : SignatureKaposiKovacsDisplayedGeneralCodeMotive.readJ domain inheritedBody observedPoint domain reflexiveInput = some value) :
    readMemberWith history.roots history.atomCodes history.members betas reflectedTerm calls rules = some value := by
  have result := history.codeMotiveCalls_ofOpened domain observedPoint domain history_opened_body
    (read_reflexive_path_replays (domain := domain) rfl) found
  have computed := history.codeMotiveCallsWith_ofAtomic domain observedPoint domain
    (fun _ => readCodePathWith history.roots history.atomCodes history.members betas (.codeRefl (.variable 1)) calls rules)
    result
  exact congrArg (fun answer => answer.bind Readback.asMember)
    (evaluate_code_j_hook history.roots history.atomCodes history.members betas calls rules
      current_code current_point current_code computed)

private theorem base_inner_declines :
    readMember history.roots history.atomCodes history.members reflectedTerm = none := by
  unfold readMember evaluate
  change (evaluateWith history.roots history.atomCodes history.members
    SignatureKaposiKovacsDisplayedRecursiveAtoms.noMemberBetas
    (.codeJ (.variable 1) (.variable 3) (.variable 0) (.variable 1) (.codeRefl (.variable 1)))).bind Readback.asMember = _
  rw [evaluateWith]
  simp only [noCodeRules, Option.bind_eq_bind, Option.bind_none, Option.bind_fun_none, Option.orElse_none]
  rfl

private theorem base_method_declines :
    readMember history.roots history.atomCodes history.members methodSource = none := by
  have inner := base_inner_declines
  unfold readMember evaluate at inner ⊢
  rw [methodSource, evaluateWith]
  simp only [Option.bind_eq_bind, inner, Option.bind_none, Option.bind_fun_none, Option.orElse_none]
  rfl

/-- The actual old inner J and the lift used by the written reflexivity method. -/
structure ReflectedMethod where
  inner : Reading host erase reflectedTerm
  lift : LiftedMember erase domain.code domain.witness host reflectedTerm
  innerRead : readMemberWith history.roots history.atomCodes history.members betas reflectedTerm calls rules = some inner
  lifted : tryLiftAt domain inner = some lift

private theorem reflected_method_exists : Nonempty ReflectedMethod := by
  obtain ⟨value, found, _⟩ := actual_code_j
  obtain ⟨checked, call, _, equal⟩ := read_j_call domain inheritedBody observedPoint domain reflexiveInput found
  have native := constant_call_code domain call inherited_name
  have displayed : call.atResult = promoteWitness domain.witness := rfl
  obtain ⟨lifted, accepted⟩ := constant_code_j_lifts domain call native displayed
  exact ⟨⟨call.reading, lifted, inner_default_read (found.trans (congrArg some equal)), accepted⟩⟩

def reflectedMethod : ReflectedMethod := Classical.choice reflected_method_exists

def methodReading : Reading host erase methodSource := reflexive domain reflectedMethod.lift

/-- The ordinary history checks the actual method syntax and retains
the result of the recursively read old J as its reflexive endpoint. -/
theorem method_reads : history.memberExpression methodSource = some methodReading := by
  have reads := congrArg (fun answer => answer.bind Readback.asMember)
    (evaluate_reflexive_with history.roots history.atomCodes history.members betas calls rules
      current_code reflectedMethod.innerRead reflectedMethod.lifted)
  unfold History.memberExpression
  rw [base_method_declines, Option.orElse_none]
  change (readMemberWith history.roots history.atomCodes history.members betas methodSource calls rules).orElse _ = _
  change readMemberWith history.roots history.atomCodes history.members betas methodSource calls rules =
    some methodReading at reads
  rw [reads]
  rfl

open SignatureKaposiKovacsDisplayedSmallIdentity (predicate relativeLine relativeEnds compactIso)
open SignatureKaposiKovacsDisplayedRules (overLine)
open SignatureKaposiKovacsDisplayedSmallIdentityReflexivity (smallReflexivity encoded_reflexivity_faces)

/-- Both signed displayed endpoints are the actual lifted inner J value. -/
theorem method_displayed_faces {d : Nat} (entry : state.compiled.display.total.context.At d) (side : Bool) :
    let chosen := reflectedMethod.lift
    (predicate domain).family.total.restrict
      (((compactIso (predicate domain) (overLine (relativeLine domain chosen chosen) (predicate domain)
        (relativeEnds domain chosen chosen))).forward.value.apply
        ((smallReflexivity domain chosen).apply entry)).2.value) (CubeSub.close side) =
      chosen.lift.apply entry :=
  encoded_reflexivity_faces domain reflectedMethod.lift entry side

theorem method_retains_predicate :
    methodReading.predicateAt = PredicateAt.ofWitness
      (memberIdentityChecked domain reflectedMethod.lift reflectedMethod.lift).witness (Map.identityMap _) :=
  reflexive_predicate domain reflectedMethod.lift

theorem method_native_checks :
    RawTerm.elaborate host previous methodSource = some methodReading.lexical :=
  methodReading.checked

theorem method_at_checked_motive (body : CheckedCode host (openedErase domain) identityBody) :
    methodReading.ordinaryCode = restriction.thenMap body.code.name :=
  native_identity_method_compatibility body methodReading

open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead codeBeta_replay) in
/-- Check the complete written outer beta in the original ordinary
context, using the actual specialized inner J in its method. -/
theorem actual_native_outer_beta :
    ∃ prepared : BasedRead host previous (binder domain) identityBody methodSource,
      RawTerm.elaborate host previous (.codeBeta (.variable 1) identityBody methodSource) =
        some (.core (SignatureSurface.Binding.beta prepared.data prepared.body prepared.converted)) := by
  obtain ⟨body, _, _⟩ := SignatureKaposiKovacsDisplayedOpenedCodeJExample.scoped_identity_body
  let method := SignatureSurface.Synthesized.member methodReading.ordinaryCode methodReading.ordinaryMember
  have fits : SignatureSurface.Binding.MethodPremise host.identity (binder domain) body.code method :=
    method_at_checked_motive body
  obtain ⟨⟨data, source, methodExpr⟩, prepared⟩ :=
    (SignatureSurface.Binding.motive_succeeds host.identity (binder domain) body.code method).mpr fits
  let reading : BasedRead host previous (binder domain) identityBody methodSource :=
    ⟨body.code, body.checked, method, Option.bind_eq_some_iff.mpr ⟨_, methodReading.checked, methodReading.erases⟩,
      data, source, methodExpr, prepared⟩
  exact ⟨reading, codeBeta_replay domain.checked reading⟩

end Actual
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedOpenedCodeBetaNative
