import CubicalSignatureKaposiKovacsDisplayedGeneralMotiveIdentityExample
import CubicalSignatureKaposiKovacsDisplayedRecursiveJArguments
import CubicalSignatureKaposiKovacsDisplayedScopedEvaluation
import CubicalSignatureKaposiKovacsDisplayedIdentityProofChange
import CubicalSignatureKaposiKovacsDisplayedMemberPayload
import CubicalSignatureKaposiKovacsDisplayedPathOverChange

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedNestedMemberMotiveExample

open SignatureIdentityCompiler (Context MemberIdentity)
open SignatureSurface (MemberAt Term Synthesized)
open SignatureBasedJReplay (KernelResult kernelCheck kernel_check_exact)
open SignatureKaposiKovacsDisplayedTermIdentity (JRead memberJ_replay)
open SignatureKaposiKovacsDisplayedDecodedSpine (CoreRead)
open SignatureKaposiKovacsDisplayedGeneralMotive
  (original_code Checked methodCode method_code_evaluates atReflexivity at_reflexivity_predicate evaluation_fits
    method_native_read shownCode)
open SignatureKaposiKovacsDisplayedVaryingJ
  (universalPredicates promoteWitness evaluateUniversal_promote evaluate_universal_agrees)
open SignatureKaposiKovacsDisplayedDerivedJ (displayedPointed)
open SignatureKaposiKovacsDisplayedRecursiveArgument (predicate_agreement)
open SignatureKaposiKovacsDisplayedScopedEvaluation (Reader)
open SignatureKaposiKovacsDisplayedDerivedJ (motive_name)
open SignatureKaposiKovacsDisplayedRecursiveAtoms (readCode)
open SignatureKaposiKovacsSyntax (Host RawTerm Scope)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example (host state previous erase domain observedPoint point_available)
open SignatureKaposiKovacsDisplayedGeneralMotiveIdentityExample
  (chosenPoint domainInMotive openedPoint chosen_point_reads opened_domain_name opened_point_reads)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode Locals ScopeWeakening)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedSmallIdentity
  (LiftedMember memberInPrefix memberInPrefix_parameter weakened_predicate_at identity)
open SignatureKaposiKovacsDisplayedRecursiveArgument (Members Source Matches identityDomain tryLiftAt tryLiftAt_accepts tryLiftAtCompatible)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open SignatureKaposiKovacsDisplayedProofMotive
  (opened displayedOpening eraseOpening parameter openingForget opening_square endpointReading proofReading proofCode proofIdentity
   inherited_variable openedRoots openedMembers openedCodeReads)
open SignatureKaposiKovacsDisplayedDerivedJ (binder realizedMember_universal)
open SignatureKaposiKovacsDisplayedCodeScopes (Environment)
open SignatureKaposiKovacsDisplayedRecursiveAtoms (Readback readCodeWith readMemberWith)
open SignatureKaposiKovacsDisplayedRecursiveJ (argumentCode)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsDisplayedCompilationTrace (History)

noncomputable section

private abbrev current := opened domain chosenPoint
private abbrev currentErase := eraseOpening domain chosenPoint
private abbrev drop := openingForget domain chosenPoint
private abbrev parameters := parameter domain chosenPoint
private abbrev weakening := ScopeWeakening.motive previous (binder domain chosenPoint)
private abbrev outerSquare := opening_square domain chosenPoint

private def environment : Environment host erase := ⟨state.compiled.locals, state.accepted.codeExpression⟩
private abbrev functions := openedRoots domain chosenPoint state.accepted.roots
private abbrev codes := openedCodeReads domain chosenPoint environment
private def originalMembers : Members host erase := state.accepted.memberExpression

private theorem initial_point_found : originalMembers (.variable 0) = some observedPoint := by
  unfold originalMembers History.memberExpression
  rw [point_available]
  rfl

private abbrev members := openedMembers domain chosenPoint originalMembers (proofReading domain chosenPoint)

def startReading : Reading host (current := current) currentErase (.variable 2) :=
  observedPoint.weakenVariable weakening parameters outerSquare

def reachedReading : Reading host (current := current) currentErase (.variable 1) := endpointReading domain chosenPoint
def boundProof : Reading host (current := current) currentErase (.variable 0) := proofReading domain chosenPoint

private theorem inherited_code :
    codes (.variable 3) = some domainInMotive := by
  have inherited := environment.locals.weaken_lookup weakening parameters outerSquare 1
  have original : environment.locals 1 = some domain := rfl
  rw [original] at inherited
  exact inherited

theorem inherited_start :
    members (.variable 2) = some startReading :=
  inherited_variable domain chosenPoint originalMembers initial_point_found

theorem opened_reads_bound_inputs :
    readCodeWith functions codes members SignatureKaposiKovacsDisplayedRecursiveAtoms.noMemberBetas (.variable 3) = some domainInMotive ∧
    readMemberWith functions codes members SignatureKaposiKovacsDisplayedRecursiveAtoms.noMemberBetas (.variable 2) = some startReading ∧
    readMemberWith functions codes members SignatureKaposiKovacsDisplayedRecursiveAtoms.noMemberBetas (.variable 1) = some reachedReading ∧
    readMemberWith functions codes members SignatureKaposiKovacsDisplayedRecursiveAtoms.noMemberBetas (.variable 0) = some boundProof := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · change ((((codes (.variable 3)).map Readback.code).orElse (fun _ => (members (.variable 3)).map Readback.member)).orElse
      (fun _ => (functions 3).map Readback.stage)).bind Readback.asCode = _
    rw [inherited_code]
    rfl
  · change ((((codes (.variable 2)).map Readback.code).orElse (fun _ => (members (.variable 2)).map Readback.member)).orElse
      (fun _ => (functions 2).map Readback.stage)).bind Readback.asMember = _
    rw [inherited_start]
    rfl

private theorem start_original_code : observedPoint.ordinaryCode = domain.code.name := by
  have read := chosenPoint.reads
  unfold Host.atMember at read
  rw [observedPoint.checked, Option.bind_some, observedPoint.erases] at read
  exact (host.identity.member_exists observedPoint.ordinaryMember).mp ⟨chosenPoint.member, read⟩

private def innerStartSource : Source startReading domainInMotive.code (Map.identityMap current.total) :=
  ⟨(congrArg drop.thenMap start_original_code).trans opened_domain_name.symm⟩

private def reindexPredicate {X Y : Context.{0}} (change : Map X Y) (original : PredicateAt Y) : PredicateAt X :=
  ⟨original.context, original.code, change.thenMap original.name⟩

private theorem start_matches :
    Matches (reading := startReading) (identityDomain domainInMotive)
      (memberInPrefix currentErase domainInMotive.code innerStartSource.member) := by
  have atSurface : (memberInPrefix currentErase domainInMotive.code innerStartSource.member).thenMap
      (identityDomain domainInMotive).parameters = Map.identityMap (displayedOpening domain chosenPoint) :=
    Map.equal_of_apply_eq (memberInPrefix_parameter currentErase domainInMotive.code innerStartSource.member)
  have first : observedPoint.predicateAt = PredicateAt.ofWitness domain.witness (Map.identityMap _) := rfl
  have recheck : startReading.predicateAt = PredicateAt.ofWitness domain.witness parameters :=
    congrArg (reindexPredicate parameters) first
  exact (congrArg (PredicateAt.ofWitness domainInMotive.witness) atSurface).trans
    (((weakened_predicate_at domain weakening parameters outerSquare (Map.identityMap _))).trans recheck.symm)

private theorem inner_start_exists : ∃ selected, tryLiftAt domainInMotive startReading = some selected :=
  Option.isSome_iff_exists.mp (tryLiftAt_accepts innerStartSource start_matches)

def innerStart : LiftedMember currentErase domainInMotive.code domainInMotive.witness host (.variable 2) :=
  Classical.choose inner_start_exists

private theorem inner_start_lifts : tryLiftAtCompatible domainInMotive startReading = some innerStart := by
  unfold tryLiftAtCompatible
  rw [Classical.choose_spec inner_start_exists]
  rfl

private theorem reached_lifts : tryLiftAtCompatible domainInMotive reachedReading = some openedPoint := by
  unfold tryLiftAtCompatible
  change ((tryLiftAt domainInMotive (endpointReading domain chosenPoint)).orElse _) = _
  rw (config := { transparency := .default }) [opened_point_reads]
  rfl

private def nestedMotive : CheckedCode host (scope := opened domainInMotive innerStart) (eraseOpening domainInMotive innerStart) (.variable 5) :=
  domainInMotive.weaken (ScopeWeakening.motive current (binder domainInMotive innerStart))
    (parameter domainInMotive innerStart) (opening_square domainInMotive innerStart)

def nestedSource : RawTerm := .memberJ (.variable 3) (.variable 2) (.variable 5) (.variable 2) (.variable 1) (.variable 0)

private abbrev universalMember {X : Context.{0}} {code : Map X russellUniverse.{0}} (value : MemberAt code) :=
  value.term.name.thenMap (Russell.decoded.reindexFamilyMap code).value

private theorem universal_cast {X : Context.{0}} {first next : Map X russellUniverse.{0}}
    (same : first = next) (value : MemberAt first) :
    universalMember (show MemberAt next from same ▸ value) = universalMember value := by
  cases same
  rfl

private theorem inherited_universal {scope : Scope.{0}} {P : Context.{0}} {over : Map P scope.total}
    {type raw : RawTerm} (annotation : CheckedCode host over type) (reading : Reading host over raw)
    (value : LiftedMember over annotation.code annotation.witness host raw) :
    universalMember value.member = reading.term.name.thenMap (Russell.decoded.reindexFamilyMap reading.code.name).value := by
  have converted := value.reads
  unfold Host.atMember at converted
  rw [reading.checked, Option.bind_some, reading.erases] at converted
  obtain ⟨permitted, exactValue⟩ := (host.identity.member_eq_some _ _).mp converted
  exact (congrArg universalMember exactValue).trans
    ((universal_cast (host.identity.sound permitted) reading.ordinaryMember).trans
      ((congrArg reading.ordinaryMember.term.name.thenMap (realizedMember_universal reading.change reading.code.name)).symm.trans
        (congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap reading.code.name).value) reading.ordinary_reads)))

private theorem opened_start_universal :
    universalMember innerStart.member = drop.thenMap (universalMember chosenPoint.member) :=
  (inherited_universal domainInMotive startReading innerStart).trans
    (congrArg drop.thenMap (inherited_universal domain observedPoint chosenPoint).symm)

private abbrev outerBinder := binder domain chosenPoint

private theorem opened_reached_universal :
    universalMember openedPoint.member = outerBinder.endpoint.thenMap (Russell.decoded.reindexFamilyMap domain.code.name).value := by
  have endpointRead : reachedReading.term.name = outerBinder.endpoint :=
    Map.equal_of_apply_eq fun entry => SignatureLexical.member_reads drop domain.code.name
      outerBinder.endpoint outerBinder.endpoint_over entry
  exact (inherited_universal domainInMotive reachedReading openedPoint).trans
    (congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap domain.code.name).value) endpointRead)

private theorem bound_first :
    (proofIdentity domain chosenPoint).first.thenMap
      (Russell.decoded.reindexFamilyMap (proofIdentity domain chosenPoint).type).value =
      drop.thenMap (universalMember chosenPoint.member) := by
  let first := SignatureLexical.member drop domain.code.name (drop.thenMap chosenPoint.member.term.name)
    (fun entry => chosenPoint.member.atParameter (drop.apply entry))
  have value : first.term.name.thenMap (SignatureLexical.decodedMap drop domain.code.name).value =
      drop.thenMap chosenPoint.member.term.name :=
    Map.equal_of_apply_eq fun entry => SignatureLexical.member_reads drop domain.code.name
      (drop.thenMap chosenPoint.member.term.name) (fun entry => chosenPoint.member.atParameter (drop.apply entry)) entry
  change universalMember first = _
  exact (congrArg first.term.name.thenMap (realizedMember_universal drop domain.code.name)).symm.trans
    (congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap domain.code.name).value) value)

private theorem bound_next :
    (proofIdentity domain chosenPoint).next.thenMap
      (Russell.decoded.reindexFamilyMap (proofIdentity domain chosenPoint).type).value =
      outerBinder.endpoint.thenMap (Russell.decoded.reindexFamilyMap domain.code.name).value := by
  let next := SignatureKaposiKovacsDisplayedProofMotive.endpointMember domain chosenPoint
  have value : next.term.name.thenMap (SignatureLexical.decodedMap drop domain.code.name).value =
      outerBinder.endpoint :=
    Map.equal_of_apply_eq fun entry => SignatureLexical.member_reads drop domain.code.name
      outerBinder.endpoint outerBinder.endpoint_over entry
  change universalMember next = _
  exact (congrArg next.term.name.thenMap (realizedMember_universal drop domain.code.name)).symm.trans
    (congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap domain.code.name).value) value)

private theorem proof_meaning :
    identity domainInMotive innerStart openedPoint = proofIdentity domain chosenPoint :=
  MemberIdentity.eq_of_endpoints opened_domain_name (opened_start_universal.trans bound_first.symm)
    (opened_reached_universal.trans bound_next.symm)

/-- The actual bound proof has exactly the identity code independently
formed from the inherited start and the newly bound endpoint. -/
theorem bound_proof_native_type :
    boundProof.ordinaryCode = (argumentCode domainInMotive innerStart openedPoint).code.name :=
  (congrArg MemberIdentity.code proof_meaning).symm

private abbrev innerBinder := binder domainInMotive innerStart
private abbrev center := Synthesized.member domainInMotive.code.name innerStart.member
private abbrev target := Synthesized.member reachedReading.ordinaryCode reachedReading.ordinaryMember
private abbrev proof := Synthesized.member boundProof.ordinaryCode boundProof.ordinaryMember
private abbrev methodRead := (SignatureKaposiKovacsDisplayedDerivedJ.native domainInMotive innerStart domainInMotive innerStart).reading

private theorem member_erases {written : RawTerm} (reading : Reading host (current := current) currentErase written) :
    (RawTerm.elaborate host current written).bind Value.eraseCore =
      some (.member reading.ordinaryCode reading.ordinaryMember) :=
  Option.bind_eq_some_iff.mpr ⟨reading.lexical, reading.checked, reading.erases⟩

private theorem binder_found : SignatureSurface.Binding.fromPoint center = some innerBinder := rfl

private theorem member_premises :
    SignatureSurface.Binding.MemberPremises host.identity innerStart.member target proof := by
  have read := openedPoint.reads
  unfold Host.atMember at read
  rw [reachedReading.checked, Option.bind_some, reachedReading.erases] at read
  obtain ⟨converted, selected⟩ := (host.identity.member_eq_some _ _).mp read
  refine ⟨converted, ?_⟩
  change host.identity.converts boundProof.ordinaryCode
    (SignatureSurface.Binding.memberMeaning innerStart.member ((host.identity.sound converted) ▸ reachedReading.ordinaryMember)).code
  rw (config := { transparency := .default }) [← selected]
  exact bound_proof_native_type

private theorem nested_kernel_exists :
    ∃ result, kernelCheck host.identity center binder_found methodRead.data methodRead.body methodRead.converted
      target proof = some result := by
  obtain ⟨value, found⟩ := (SignatureSurface.Binding.member_succeeds host.identity innerStart.member methodRead.data
    methodRead.body methodRead.converted target proof).mpr member_premises
  have checked : (kernelCheck host.identity center binder_found methodRead.data methodRead.body methodRead.converted
      target proof).map KernelResult.output = some value :=
    (kernel_check_exact host.identity center binder_found methodRead.data methodRead.body methodRead.converted target proof).trans found
  obtain ⟨result, reads, _⟩ := Option.map_eq_some_iff.mp checked
  exact ⟨result, reads⟩

private def nestedRead : JRead host current center (.variable 5) (.variable 2) (.variable 1) (.variable 0) :=
  ⟨innerBinder, binder_found, methodRead, target, member_erases reachedReading, proof, member_erases boundProof,
    Classical.choose nested_kernel_exists, Classical.choose_spec nested_kernel_exists⟩

/-- The actual opened proof, endpoint and previously checked member
supply the native kernel call of a nested member eliminator. -/
def nestedCore : CoreRead host current nestedSource :=
  CoreRead.memberJ domainInMotive.checked innerStart.reads nestedRead

theorem nested_elaborates :
    RawTerm.elaborate host current nestedSource = some (.core nestedRead.result.output) :=
  memberJ_replay domainInMotive.checked innerStart.reads nestedRead

/-- Inside the nested binder the same ambient universe variable is at
position five. The native propositionally computed result has that
type at the actual argument substitution. -/
theorem nested_result_type : nestedCore.code = domainInMotive.code.name := by
  change nestedRead.result.arguments.identity.thenMap methodRead.data.code = _
  have openCode : methodRead.data.code = innerBinder.forget.thenMap domainInMotive.code.name :=
    (original_code domainInMotive innerStart nestedMotive methodRead).trans
      (Classical.choose_spec ((ScopeWeakening.motive current innerBinder).variable_code domainInMotive.checked)).2
  exact (congrArg nestedRead.result.arguments.identity.thenMap openCode).trans
    (Map.equal_of_apply_eq fun entry => congrArg domainInMotive.code.name.apply
      (nestedRead.result.arguments.parameter_at entry))

private theorem nested_member_found :
    ∃ member, (RawTerm.elaborate host current nestedSource).bind (host.atMember domainInMotive.code) = some member := by
  obtain ⟨member, found⟩ := (host.identity.member_exists nestedCore.member).mpr nested_result_type
  refine ⟨member, ?_⟩
  unfold Host.atMember
  rw (config := { transparency := .default }) [nestedCore.checked]
  exact found

def sourceAtMotive : RawTerm := .memberIdentity (.variable 3) nestedSource (.variable 1)

/-- A well-typed motive expression in the original opened scope
contains the nested J and compares its result with the bound endpoint. -/
theorem nested_identity_motive_native :
    ∃ code, RawTerm.code host current sourceAtMotive = some code := by
  obtain ⟨member, found⟩ := nested_member_found
  let code := Term.named (SignatureSurface.Binding.memberMeaning member openedPoint.member).code
  have derived : RawTerm.elaborate host current sourceAtMotive = some (.core (.code code)) :=
    (RawTerm.member_identity_iff host current _ _ _ _).mpr
      ⟨domainInMotive.code, domainInMotive.checked, member, openedPoint.member, found, openedPoint.reads, rfl⟩
  exact ⟨code, Option.bind_eq_some_iff.mpr ⟨_, derived, rfl⟩⟩

private def baseReader : Reader host erase :=
  { environment := environment
    roots := state.accepted.roots
    members := originalMembers
    paths := fun _ => none }

def outerReader : Reader host (scope := current) currentErase :=
  baseReader.openMember domain chosenPoint

private def nestedReader : Reader host (scope := opened domainInMotive innerStart) (eraseOpening domainInMotive innerStart) :=
  outerReader.openMember domainInMotive innerStart

private theorem nested_local :
    nestedReader.environment.locals 5 = some nestedMotive := by
  have outer : outerReader.environment.locals 3 = some domainInMotive := inherited_code
  have found := Locals.weaken_lookup outerReader.environment.locals (ScopeWeakening.motive current innerBinder)
    (parameter domainInMotive innerStart) (opening_square domainInMotive innerStart) 3
  rw [outer] at found
  exact found


/-- The nested evaluator opens a second checked binder and obtains the
inner motive from the original universe field through both weakenings. -/
theorem nested_motive_from_double_opening :
    SignatureKaposiKovacsDisplayedScopedEvaluation.readCode 0 nestedReader (.variable 5) = some nestedMotive := by
  change (((((nestedReader.environment.locals 5).orElse
    (fun _ => nestedReader.environment.codes (.variable 5))).map Readback.code).orElse
      (fun _ => ((nestedReader.members (.variable 5)).map Readback.member))).orElse
      (fun _ => (nestedReader.roots 5).map Readback.stage)).bind Readback.asCode = _
  rw [nested_local]
  rfl

private theorem promoted_at_reflexivity :
    (displayedPointed domainInMotive innerStart).reflexivity.thenMap
      (shownCode domainInMotive innerStart nestedMotive) = promoteWitness domainInMotive.witness :=
  rfl

private theorem normalized_nested_method :
    methodCode domainInMotive innerStart nestedMotive methodRead = startReading.displayedCode := by
  let reflected := atReflexivity domainInMotive innerStart methodRead
  let member := startReading.universal
  have fits : member.thenMap Russell.decoded.projection = (Map.identityMap _).thenMap
      (currentErase.thenMap domainInMotive.code.name) :=
    (congrArg (fun name => name.thenMap Russell.decoded.projection)
      (method_native_read domainInMotive innerStart startReading methodRead).symm).trans
      ((congrArg reflected.thenMap (evaluation_fits domainInMotive innerStart nestedMotive methodRead)).trans
        ((congrArg (fun name => name.thenMap (universalPredicates.{0}).family.projection)
          ((at_reflexivity_predicate domainInMotive innerStart nestedMotive methodRead).trans promoted_at_reflexivity)).trans
            domainInMotive.witness.over))
  have specialize := (method_code_evaluates domainInMotive innerStart nestedMotive startReading methodRead).trans
    ((evaluate_universal_agrees promoted_at_reflexivity rfl _
      (fits.trans domainInMotive.witness.over.symm)).trans
        (evaluateUniversal_promote domainInMotive.witness (Map.identityMap _) member fits))
  have same : PredicateAt.ofWitness domainInMotive.witness (Map.identityMap _) = startReading.predicateAt :=
    (weakened_predicate_at domain weakening parameters outerSquare (Map.identityMap _)).trans
      (congrArg (reindexPredicate parameters)
        (show observedPoint.predicateAt = PredicateAt.ofWitness domain.witness (Map.identityMap _) from rfl)).symm
  have selected := predicate_agreement domainInMotive.witness startReading.domain.witness (Map.identityMap _)
    (startReading.parameter.thenMap startReading.domain.parameters) member member same rfl fits
    (congrArg startReading.parameter.thenMap startReading.domain.universal_over)
  exact specialize.trans (selected.trans
    (startReading.domain.witness.apply_substitute startReading.parameter startReading.domain.parameters
      startReading.domain.universal startReading.domain.universal_over))

def checkedNestedMotive : Checked domainInMotive innerStart nestedMotive startReading :=
  ⟨methodRead, normalized_nested_method.symm⟩

theorem nested_displayed_motive_checks :
    SignatureKaposiKovacsDisplayedGeneralMotive.check domainInMotive innerStart nestedMotive startReading =
      some checkedNestedMotive :=
  checkedNestedMotive.replay

open SignatureKaposiKovacsDisplayedSmallIdentity
open SignatureKaposiKovacsDisplayedProofMotive
  (coreProof nativeProof native_proof_cube proofFrame selectedProofLine proof_selected_line proof_selected_parameter
    proof_selected_endpoint displayedLine eraseValue)
open SignatureKaposiKovacsDisplayedBetaReading (localMember)
open SignatureKaposiKovacsDisplayedPathOverChange (ambientMap)
open SignatureKaposiKovacsDisplayedRules (overLine memberProof)
open BoundSides (CubeSub)

private abbrev currentContext := displayedOpening domain chosenPoint
abbrev nestedProofType := argumentCode domainInMotive innerStart openedPoint
private abbrev actualProofType := proofIdentity domain chosenPoint
private abbrev targetProofType := identity domainInMotive innerStart openedPoint

private def proofSource : Source boundProof nestedProofType.code (Map.identityMap current.total) := ⟨bound_proof_native_type⟩

private theorem old_proof_selected : boundProof.ordinaryMember = nativeProof domain chosenPoint := by
  have exactRead := boundProof.erases
  change some (Synthesized.member actualProofType.code (nativeProof domain chosenPoint)) =
    some (Synthesized.member actualProofType.code boundProof.ordinaryMember) at exactRead
  exact (eq_of_heq (Synthesized.member.inj (Option.some.inj exactRead)).2).symm

private theorem selected_proof_transport :
    proofSource.member = (show MemberAt targetProofType.code from (congrArg MemberIdentity.code proof_meaning.symm) ▸
      nativeProof domain chosenPoint) := by
  unfold Source.member
  rw (config := { transparency := .default }) [old_proof_selected]
  rfl

private def selectedNativeProof :=
  SignatureLexical.member currentErase targetProofType.code (currentErase.thenMap proofSource.member.term.name)
    (fun entry => proofSource.member.atParameter (currentErase.apply entry))

abbrev selectedProof := selectedNativeProof.term.name

theorem selected_proof_at :
    selectedProof.thenMap (decodedProof domainInMotive innerStart openedPoint).family.projection =
      Map.identityMap currentContext :=
  Map.equal_of_apply_eq fun point => selectedNativeProof.atParameter point

private theorem selected_proof_reads :
    selectedProof.thenMap (SignatureLexical.decodedMap currentErase targetProofType.code).value =
      currentErase.thenMap proofSource.member.term.name :=
  Map.equal_of_apply_eq fun point => SignatureLexical.member_reads currentErase targetProofType.code
    (currentErase.thenMap proofSource.member.term.name) (fun entry => proofSource.member.atParameter (currentErase.apply entry)) point

private theorem ambient_names :
    parameters.thenMap (erase.thenMap domain.code.name) = currentErase.thenMap domainInMotive.code.name :=
  (congrArg (fun map => map.thenMap domain.code.name) outerSquare).trans
    (congrArg currentErase.thenMap opened_domain_name.symm)

abbrev backAmbient := relative_ambient_map (scope := previous) (next := current)
  erase currentErase domain.code domainInMotive.code parameters ambient_names

abbrev oldPredicate := relativePredicate erase domain.code domain.witness
abbrev nextPredicate := relativePredicate currentErase domainInMotive.code domainInMotive.witness

theorem predicate_reindex :
    oldPredicate.reindex backAmbient.value = nextPredicate :=
  relative_named_predicate (scope := previous) (next := current)
    erase currentErase domain.code domainInMotive.code parameters ambient_names domain.witness domainInMotive.witness
    (weakened_predicate_at domain weakening parameters outerSquare (Map.identityMap _)).symm

abbrev beforeLine := selectedProofLine domain chosenPoint
abbrev relativeSelected := selectedProof.thenMap (relativeProof domainInMotive innerStart openedPoint)
abbrev afterLine :=
  (overLine (relativeLine domainInMotive innerStart openedPoint) nextPredicate
    (relativeEnds domainInMotive innerStart openedPoint)).precompose relativeSelected

private def universalProofCube {X : Context.{0}} (meaning : MemberIdentity X) (value : MemberAt meaning.code)
    {d : Nat} (point : X.At d) : Russell.decoded.{0}.total.At (d + 1) :=
  (Russell.decoded.reindexFamilyMap meaning.type).value.apply
    ((meaning.proofDecode.apply (value.term.name.apply point)).2.value)

private theorem universal_proof_cube_transport {X : Context.{0}} {first next : MemberIdentity X}
    (same : first = next) (proof : MemberAt first.code) {d : Nat} (point : X.At d) :
    universalProofCube next (show MemberAt next.code from (congrArg MemberIdentity.code same) ▸ proof) point =
      universalProofCube first proof point := by
  cases same
  rfl

private abbrev readOld := (Russell.decoded.reindexFamilyMap domain.code.name).value
private abbrev readNext := (Russell.decoded.reindexFamilyMap domainInMotive.code.name).value

private theorem original_proof_cube {d : Nat} (entry : currentContext.At d) :
    (readRelativeMember erase domain.code).apply (beforeLine.line entry) =
      universalProofCube actualProofType (nativeProof domain chosenPoint) (currentErase.apply entry) := by
  have line := proof_selected_line domain chosenPoint entry
  have proof := SignatureKaposiKovacsDisplayedProofMotive.displayed_proof_reads domain chosenPoint entry
  have opened := realizedMember_universal drop domain.code.name
  let nativeCube := ((memberProof actualProofType (nativeProof domain chosenPoint)).apply (currentErase.apply entry)).2.value
  calc
    _ = readOld.apply ((eraseValue domain chosenPoint).apply entry.path) :=
      congrArg (readRelativeMember erase domain.code).apply line
    _ = readOld.apply ((SignatureLexical.decodedMap drop domain.code.name).value.apply nativeCube) :=
      congrArg readOld.apply proof
    _ = ((Russell.decoded.reindexFamilyMap actualProofType.type).value).apply nativeCube :=
      congrArg (fun name => name.apply nativeCube) opened
    _ = _ :=
      congrArg (fun name => ((Russell.decoded.reindexFamilyMap actualProofType.type).value).apply
        (name.apply (currentErase.apply entry)).2.value) (actualProofType.proof_decode_eq_member (nativeProof domain chosenPoint)).symm

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem target_proof_cube {d : Nat} (entry : currentContext.At d) :
    (readRelativeMember (scope := current) currentErase domainInMotive.code).apply (afterLine.line entry) =
      universalProofCube targetProofType proofSource.member (currentErase.apply entry) := by
  have whole := relative_proof_cube domainInMotive innerStart openedPoint (selectedProof.apply entry)
  have reads := congrArg (fun name => name.apply entry) selected_proof_reads
  exact (congrArg readNext.apply whole).trans
    (congrArg (fun value : (Russell.decodeFibrant targetProofType.code).family.total.At d =>
      readNext.apply ((targetProofType.proofDecode.apply value).2.value)) reads)

set_option maxHeartbeats 1500000 in
theorem selected_cube {d : Nat} (entry : currentContext.At d) :
    backAmbient.value.apply (afterLine.line entry) = beforeLine.line entry := by
  apply relative_member_ext erase domain.code
  · have base := selected_relative_site domainInMotive innerStart openedPoint selectedProof
      (Map.identityMap currentContext) selected_proof_at entry
    exact (backAmbient.over (afterLine.line entry)).trans
      ((congrArg parameters.apply base).trans (proof_selected_parameter domain chosenPoint entry).symm)
  · have nativeMap := ambient_member_exact (scope := previous) (next := current)
      erase currentErase domain.code domainInMotive.code parameters ambient_names
    have actual := universal_proof_cube_transport proof_meaning.symm (nativeProof domain chosenPoint) (currentErase.apply entry)
    rw (config := { transparency := .default }) [← selected_proof_transport] at actual
    exact (congrArg (fun name => name.apply (afterLine.line entry)) nativeMap).trans
      ((target_proof_cube entry).trans (actual.trans (original_proof_cube entry).symm))

open SignatureKaposiKovacsDisplayedProofMotive (original_member_in_prefix)
open SignatureKaposiKovacsDisplayedRecursiveArgument (try_lift_payload)

abbrev predicateProjection := ambientMap oldPredicate nextPredicate backAmbient.value predicate_reindex

private theorem approach_endpoint {slot : Nat}
    (next : LiftedMember currentErase domainInMotive.code domainInMotive.witness host (.variable slot))
    (original : Map currentContext oldPredicate.family.total)
    (parameter_at : (original.thenMap oldPredicate.family.projection).thenMap (relativeAmbient erase domain.code).family.projection =
      parameters)
    (same_native : (memberInPrefix currentErase domainInMotive.code next.member).thenMap
      (readRelativeMember (scope := current) currentErase domainInMotive.code) =
      (original.thenMap oldPredicate.family.projection).thenMap (readRelativeMember erase domain.code))
    (same_payload : ∀ {d} (entry : currentContext.At d), HEq (next.lift.apply entry).2 (original.apply entry).2) :
    next.lift.thenMap predicateProjection.value = original := by
  apply Map.equal_of_apply_eq
  intro d entry
  let sample := next.lift.apply entry
  have nextRead := congrArg (fun map => map.apply entry) next.projects
  have base : backAmbient.value.apply (nextPredicate.family.projection.apply sample) =
      oldPredicate.family.projection.apply (original.apply entry) := by
    apply relative_member_ext erase domain.code
    · exact (backAmbient.over _).trans
        ((congrArg (fun value => parameters.apply ((relativeAmbient currentErase domainInMotive.code).family.projection.apply value))
          nextRead).trans
          ((congrArg parameters.apply (memberInPrefix_parameter currentErase domainInMotive.code next.member entry)).trans
            (congrArg (fun map => map.apply entry) parameter_at).symm))
    · have read := ambient_member_exact (scope := previous) (next := current)
        erase currentErase domain.code domainInMotive.code parameters ambient_names
      exact (congrArg (fun map => map.apply (nextPredicate.family.projection.apply sample)) read).trans
        ((congrArg (readRelativeMember (scope := current) currentErase domainInMotive.code).apply nextRead).trans
          (congrArg (fun map => map.apply entry) same_native))
  exact Sigma.ext ((predicateProjection.over sample).trans base)
    ((oldPredicate.family.realizedMap_value backAmbient.value (congrArg Fibrant.family predicate_reindex) sample).trans
      (same_payload entry))

private theorem lower_endpoint_projects :
    innerStart.lift.thenMap predicateProjection.value = parameters.thenMap chosenPoint.lift := by
  apply approach_endpoint innerStart (parameters.thenMap chosenPoint.lift)
  · have atRoot : (memberInPrefix erase domain.code chosenPoint.member).thenMap
        (relativeAmbient erase domain.code).family.projection = Map.identityMap _ :=
      Map.equal_of_apply_eq fun entry => memberInPrefix_parameter erase domain.code chosenPoint.member entry
    exact (congrArg (fun name => parameters.thenMap (name.thenMap (relativeAmbient erase domain.code).family.projection))
      chosenPoint.projects).trans (congrArg parameters.thenMap atRoot)
  · refine (original_member_in_prefix currentErase innerStart.member).trans ?_
    refine (congrArg currentErase.thenMap opened_start_universal).trans ?_
    refine (congrArg (fun map => map.thenMap (universalMember chosenPoint.member)) outerSquare.symm).trans ?_
    exact (congrArg parameters.thenMap ((original_member_in_prefix erase chosenPoint.member).symm.trans
      ((congrArg (fun map => map.thenMap (readRelativeMember erase domain.code)) chosenPoint.projects).symm)))
  · intro d entry
    exact (try_lift_payload startReading domainInMotive (Classical.choose_spec inner_start_exists) entry).trans
      ((observedPoint.weakened_displayed_payload weakening parameters outerSquare entry).trans
        (try_lift_payload observedPoint domain chosen_point_reads (parameters.apply entry)).symm)

private theorem upper_endpoint_projects :
    openedPoint.lift.thenMap predicateProjection.value = reachedReading.displayed := by
  apply approach_endpoint openedPoint reachedReading.displayed
  · exact Map.equal_of_apply_eq fun entry => entry.endpoint_at
  · have old : (reachedReading.displayed.thenMap oldPredicate.family.projection).thenMap
        (readRelativeMember erase domain.code) = reachedReading.universal := rfl
    exact (original_member_in_prefix (scope := current) (domain := domainInMotive.code) currentErase openedPoint.member).trans
      ((congrArg currentErase.thenMap (inherited_universal domainInMotive reachedReading openedPoint)).trans
        (reachedReading.universal_reads.symm.trans old.symm))
  · exact fun entry => try_lift_payload reachedReading domainInMotive opened_point_reads entry

theorem selected_faces {d : Nat} (entry : currentContext.At d) (side : Bool) :
    predicateProjection.value.apply ((afterLine.endpoint side).apply entry) =
      (beforeLine.endpoint side).apply entry := by
  have old := proof_selected_endpoint domain chosenPoint side
  have new := selected_relative_endpoint domainInMotive innerStart openedPoint selectedProof
    (Map.identityMap currentContext) selected_proof_at side
  cases side
  · exact (congrArg (fun name => predicateProjection.value.apply (name.apply entry)) new).trans
      ((congrArg (fun name => name.apply entry) lower_endpoint_projects).trans
        (congrArg (fun name => name.apply entry) old.symm))
  · exact (congrArg (fun name => predicateProjection.value.apply (name.apply entry)) new).trans
      ((congrArg (fun name => name.apply entry) upper_endpoint_projects).trans
        (congrArg (fun name => name.apply entry) old.symm))

abbrev oldFrame := proofFrame domain chosenPoint
abbrev oldSelection := (localMember (coreProof domain chosenPoint) currentErase).term.name

abbrev oldSelectedFamily := oldFrame.compact.reindex oldSelection
abbrev newSelectedFamily := (smallIdentityFamily domainInMotive innerStart openedPoint).reindex selectedProof
abbrev targetLine := overLine (relativeLine domainInMotive innerStart openedPoint) nextPredicate
  (relativeEnds domainInMotive innerStart openedPoint)

theorem checked_proof_families : oldSelectedFamily = newSelectedFamily := by
  have before := StrictSmallDisplayedPaths.precompose_fibrant oldPredicate oldFrame.line oldSelection
  have after := StrictSmallDisplayedPaths.precompose_fibrant nextPredicate targetLine relativeSelected
  have matched := SignatureKaposiKovacsDisplayedPathOverChange.equal oldPredicate nextPredicate
    backAmbient.value predicate_reindex beforeLine afterLine selected_cube selected_faces
  exact before.trans (matched.trans (after.symm.trans
    ((SmallDisplayedPaths.fibrant nextPredicate targetLine).reindex_compose
      (relativeProof domainInMotive innerStart openedPoint) selectedProof).symm))

private theorem bound_displayed_code : boundProof.displayedCode = oldSelectedFamily.classify := by
  change (oldFrame.shown.thenMap oldFrame.domain.family.projection).thenMap oldFrame.domain.codeAt = _
  rw [oldFrame.shown_projects, oldFrame.code_classifies]
  exact (StrictSmallDisplayedPaths.classify_change oldFrame.compact oldSelection).symm

open SignatureKaposiKovacsDisplayedRecursiveArgument (expectedDisplayedCode identity_site_reads run_lift_code_exact)

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem expected_proof_code : expectedDisplayedCode proofSource = newSelectedFamily.classify := by
  let dom := identityDomain nestedProofType
  let site := memberInPrefix currentErase nestedProofType.code proofSource.member
  let chosen := selectedProof.thenMap (Russell.decoded.reindexFamilyMap
    (codeInPrefix domainInMotive innerStart openedPoint)).value
  have parameter : site.thenMap dom.parameters = Map.identityMap currentContext :=
    Map.equal_of_apply_eq fun point => memberInPrefix_parameter currentErase nestedProofType.code proofSource.member point
  have oldRead : site.thenMap dom.universal = currentErase.thenMap (universalMember proofSource.member) :=
    original_member_in_prefix (scope := current) (domain := nestedProofType.code) currentErase proofSource.member
  have chosenRead : chosen = currentErase.thenMap (universalMember proofSource.member) :=
    (congrArg selectedProof.thenMap (realizedMember_universal currentErase targetProofType.code)).symm.trans
      (congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap targetProofType.code).value) selected_proof_reads)
  have targetFits := congrArg (fun map => map.thenMap (codeInPrefix domainInMotive innerStart openedPoint)) selected_proof_at
  have agreement := predicate_agreement nestedProofType.witness nestedProofType.witness
    (site.thenMap dom.parameters) (Map.identityMap currentContext)
    (site.thenMap dom.universal) chosen (congrArg (PredicateAt.ofWitness nestedProofType.witness) parameter)
    (oldRead.trans chosenRead.symm) (congrArg site.thenMap dom.universal_over) targetFits
  exact (nestedProofType.witness.apply_substitute site dom.parameters dom.universal dom.universal_over).symm.trans
    (agreement.trans
      ((checked_predicate_apply domainInMotive innerStart openedPoint (Map.identityMap currentContext) selectedProof
        selected_proof_at).trans (StrictSmallDisplayedPaths.classify_change
          (smallIdentityFamily domainInMotive innerStart openedPoint) selectedProof).symm))

/-- The bound proof and the identity argument computed from the
independent endpoints have equal instantiated displayed Russell codes,
including their chosen Kan structures. -/
theorem bound_proof_displayed_type : boundProof.displayedCode = expectedDisplayedCode proofSource :=
  bound_displayed_code.trans ((congrArg Fibrant.classify checked_proof_families).trans expected_proof_code.symm)

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem path_lifts : (tryLiftAt nestedProofType boundProof).isSome := by
  unfold tryLiftAt
  rw [Source.check_exact proofSource]
  dsimp only
  rw [run_lift_code_exact _ _ _ _ bound_proof_displayed_type.symm]
  rfl

open SignatureKaposiKovacsDisplayedRecursiveJ (readLiftedCall ConstantCall)
open SignatureKaposiKovacsDisplayedRecursiveAtoms (readMemberJ)
open SignatureKaposiKovacsDisplayedScopedEvaluation
  (readCode_variable readMember_variable readMember_boundEndpoint readMember_boundProof readMember_memberJ_succ_ofBuiltin
    readCode_memberIdentity)

theorem inner_start_reads : tryLiftAt domainInMotive startReading = some innerStart :=
  Classical.choose_spec inner_start_exists

theorem reached_reads : tryLiftAt domainInMotive reachedReading = some openedPoint :=
  opened_point_reads

private theorem read_both_arguments :
    ∃ call, readLiftedCall domainInMotive innerStart domainInMotive innerStart reachedReading boundProof = some call := by
  obtain ⟨path, proofFound⟩ := Option.isSome_iff_exists.mp path_lifts
  obtain ⟨native, found⟩ := nested_kernel_exists
  unfold readLiftedCall
  simp only [Option.bind_eq_bind, reached_reads, Option.bind_some, proofFound]
  rw [Option.attach_eq_some _ ⟨native, found⟩]
  exact ⟨_, rfl⟩

def nestedCall := Classical.choose read_both_arguments

theorem nested_call_reads :
    readLiftedCall domainInMotive innerStart domainInMotive innerStart reachedReading boundProof = some nestedCall :=
  Classical.choose_spec read_both_arguments

private theorem outer_reader_domain : outerReader.codes (.variable 3) = some domainInMotive := by
  change (outerReader.environment.locals 3).orElse (fun _ => outerReader.environment.codes (.variable 3)) = _
  have typed : outerReader.environment.locals 3 = some domainInMotive := inherited_code
  rw [typed]
  rfl

theorem inner_builtin :
    readMemberJ outerReader.codes domainInMotive startReading startReading (.variable 5) (.variable 1) (.variable 0)
      (fun _ => some reachedReading) (fun _ => some boundProof) = some nestedCall.reading := by
  unfold readMemberJ
  simp only [Option.bind_eq_bind, outer_reader_domain, Option.bind_some, inner_start_reads]
  have distinct : ¬ (RawTerm.variable 1 = .variable 2 ∧ RawTerm.variable 0 = .memberRefl (.variable 3) (.variable 2)) := by
    decide
  rw [dite_eq_right distinct]
  simp only [Option.orElse_none, Option.pure_def]
  rw (config := { transparency := .default }) [nested_call_reads] <;> rfl

private theorem scoped_domain (depth : Nat) :
    SignatureKaposiKovacsDisplayedScopedEvaluation.readCode depth outerReader (.variable 3) = some domainInMotive :=
  readCode_variable outerReader depth 3 outer_reader_domain

private theorem start_not_code : outerReader.codes (.variable 2) = none := by
  have ordinary : RawTerm.code host current (.variable 2) = none := by
    unfold RawTerm.code
    rw (config := { transparency := .default }) [startReading.checked, Option.bind_some]
    rfl
  cases found : outerReader.codes (.variable 2) with
  | none => rfl
  | some code => cases ordinary.symm.trans code.checked

private theorem scoped_start (depth : Nat) :
    SignatureKaposiKovacsDisplayedScopedEvaluation.readMember depth outerReader (.variable 2) = some startReading :=
  readMember_variable outerReader depth 2 start_not_code inherited_start

/-- The actual recursively opened scope consumes the independently
read bound proof, including its verified displayed path, in nested J. -/
theorem scoped_nested_j (depth : Nat) :
    SignatureKaposiKovacsDisplayedScopedEvaluation.readMember (depth+1) outerReader nestedSource = some nestedCall.reading :=
  readMember_memberJ_succ_ofBuiltin outerReader depth (scoped_domain (depth+1)) (scoped_start (depth+1))
    (scoped_start (depth+1)) (readMember_boundEndpoint baseReader (depth+1) domain chosenPoint)
    (readMember_boundProof baseReader (depth+1) domain chosenPoint) inner_builtin

private def nested_result_source : Source nestedCall.reading domainInMotive.code (Map.identityMap current.total) :=
  ⟨nestedCall.code_eq⟩

private theorem nested_result_matches :
    Matches (reading := nestedCall.reading) (identityDomain domainInMotive)
      (memberInPrefix currentErase domainInMotive.code nested_result_source.member) := by
  have base : (memberInPrefix currentErase domainInMotive.code nested_result_source.member).thenMap
      (identityDomain domainInMotive).parameters = Map.identityMap currentContext :=
    Map.equal_of_apply_eq fun point => memberInPrefix_parameter currentErase domainInMotive.code nested_result_source.member point
  exact (congrArg (PredicateAt.ofWitness domainInMotive.witness) base).trans nestedCall.reading_predicate.symm

theorem nested_result_exists : ∃ found, tryLiftAt domainInMotive nestedCall.reading = some found :=
  Option.isSome_iff_exists.mp (tryLiftAt_accepts nested_result_source nested_result_matches)

def nestedResult := Classical.choose nested_result_exists

def computedMotive := memberIdentityChecked domainInMotive nestedResult openedPoint

/-- A displayed motive can itself use nested J at the independently
opened proof slot. The recursive checker returns the same witnessed
identity code formed from its two actual member readings. -/
theorem scoped_nested_identity_motive (depth : Nat) :
    SignatureKaposiKovacsDisplayedScopedEvaluation.readCode (depth+1) outerReader sourceAtMotive = some computedMotive :=
  readCode_memberIdentity outerReader (depth+1) (scoped_domain (depth+1)) (scoped_nested_j depth)
    (readMember_boundEndpoint baseReader (depth+1) domain chosenPoint)
    (Classical.choose_spec nested_result_exists) reached_reads

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedNestedMemberMotiveExample
