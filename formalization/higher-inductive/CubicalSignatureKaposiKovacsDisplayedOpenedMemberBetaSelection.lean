import CubicalSignatureKaposiKovacsDisplayedOpenedMemberBetaReplay
import CubicalSignatureKaposiKovacsDisplayedMemberJDisplaySpecialization
import CubicalSignatureKaposiKovacsDisplayedNativeMemberBetaCube

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedOpenedMemberBetaSelection

open SignatureIdentityCompiler (Context MemberIdentity)
open SignatureSurface (MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example
  (host previous erase domain state observedPoint call betaFrame betaNative displayed_member_lifts)
open SignatureKaposiKovacsDisplayedGeneralMotiveIdentityExample
  (chosenPoint domainInMotive openedPoint opened_domain_name opened_endpoint_specializes selected_displayed_endpoint)
open SignatureKaposiKovacsDisplayedNestedMemberMotiveExample
  (innerStart nestedCall nestedResult nested_result_exists computedMotive)
open SignatureKaposiKovacsDisplayedMemberJNativeSpecialization
  (actualBody actualMethod actualOuterMotive native_identity_method_compatibility nativeBetaIdentity native_beta_code
    memberRead member_lift_reads beta_type_at_reflexivity old_beta_lower old_beta_upper reflexive_kernel_read outerBetaSource)
open SignatureKaposiKovacsDisplayedProofMotive (opened eraseOpening parameter opening_square erase_reflexivity originalRead)
open SignatureKaposiKovacsDisplayedDerivedJ
  (binder displayedPointed native realizedMember_universal motivePredicate jointChart jointDisplayedChart
    joint_chart_family joint_chart_at joint_chart_reads selectedBetaLine selected_beta_base
    selected_beta_reads selected_beta_endpoint selected_beta_lower_payload selected_beta_upper_payload)
open SignatureKaposiKovacsDisplayedSmallIdentity
open SignatureKaposiKovacsDisplayedRecursiveArgument (tryLiftAt try_lift_payload predicate_agreement)
open SignatureKaposiKovacsDisplayedCodeJNativeSpecialization (displayedValue displayedValue_reads universeRead)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode ScopeWeakening)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureKaposiKovacsDisplayedRules (overLine)
open BoundSides (CubeSub)

noncomputable section

private abbrev outer := binder domain chosenPoint
private abbrev liftedScope := opened domain chosenPoint
private abbrev liftedErase := eraseOpening domain chosenPoint
private abbrev contextMap := parameter domain chosenPoint
private abbrev restriction := outer.refl
abbrev reflected := (displayedPointed domain chosenPoint).reflexivity
abbrev oldCall := call chosenPoint
abbrev oldNative := native domain chosenPoint domain chosenPoint
private abbrev betaIdentity := nativeBetaIdentity oldNative.reading.data

def oldResult := Classical.choose (displayed_member_lifts chosenPoint)

theorem old_result_reads : tryLiftAt domain oldCall.reading = some oldResult :=
  Classical.choose_spec (displayed_member_lifts chosenPoint)

theorem nested_result_reads : tryLiftAt domainInMotive nestedCall.reading = some nestedResult :=
  Classical.choose_spec nested_result_exists

abbrev oldIdentity := identity domain oldResult chosenPoint
private abbrev openIdentity := identity domainInMotive nestedResult openedPoint

private theorem lifted_member_reads {H : Host.{0}} {scope : Scope.{0}} {P : Context.{0}} {over : Map P scope.total}
    {type raw : RawTerm} (annotation : CheckedCode H over type) (reading : Reading H over raw)
    (lifted : LiftedMember over annotation.code annotation.witness H raw) :
    memberRead lifted.member = memberRead reading.ordinaryMember := by
  exact (member_lift_reads annotation reading lifted).trans
    ((congrArg (fun map => map.thenMap (universeRead reading.code.name)) reading.ordinary_reads.symm).trans
      (congrArg reading.ordinaryMember.term.name.thenMap (realizedMember_universal reading.change reading.code.name)))

private theorem result_specializes :
    restriction.thenMap (memberRead nestedResult.member) = memberRead oldResult.member :=
  (congrArg restriction.thenMap (lifted_member_reads domainInMotive nestedCall.reading nestedResult)).trans
    ((reflexive_kernel_read innerStart nestedCall).trans (lifted_member_reads domain oldCall.reading oldResult).symm)

theorem original_identity : oldIdentity = betaIdentity := by
  apply MemberIdentity.eq_of_endpoints beta_type_at_reflexivity.symm
  · exact (lifted_member_reads domain oldCall.reading oldResult).trans old_beta_lower.symm
  · exact old_beta_upper.symm

private theorem specialized_identity : openIdentity.substitute restriction = oldIdentity := by
  apply MemberIdentity.eq_of_endpoints (congrArg restriction.thenMap opened_domain_name)
  · exact (openIdentity.substitute_endpoint restriction false).trans result_specializes
  · exact (openIdentity.substitute_endpoint restriction true).trans opened_endpoint_specializes

private theorem open_identity_code : restriction.thenMap openIdentity.code = oldIdentity.code :=
  (openIdentity.substitute_code restriction).symm.trans (congrArg MemberIdentity.code specialized_identity)

private abbrev oldProofCode := codeInPrefix domain oldResult chosenPoint
private abbrev openProofCode := codeInPrefix domainInMotive nestedResult openedPoint
private abbrev oldProof := decodedProof domain oldResult chosenPoint
private abbrev openProof := decodedProof domainInMotive nestedResult openedPoint

private theorem method_ordinary_code : actualMethod.ordinaryCode = oldIdentity.code :=
  (native_beta_code oldNative.reading.data).trans (congrArg MemberIdentity.code original_identity.symm)

private theorem method_universal_fits :
    actualMethod.universal.thenMap Russell.decoded.projection = oldProofCode := by
  have read : actualMethod.universal.thenMap Russell.decoded.projection = erase.thenMap actualMethod.ordinaryCode := by
    refine (congrArg (fun map => map.thenMap Russell.decoded.projection) actualMethod.universal_reads).trans ?_
    apply Map.equal_of_apply_eq
    intro d entry
    exact congrArg actualMethod.code.name.apply (actualMethod.atChange (erase.apply entry))
  exact read.trans (congrArg erase.thenMap method_ordinary_code)

private theorem open_universal_fits :
    actualMethod.universal.thenMap Russell.decoded.projection = reflected.thenMap openProofCode :=
  method_universal_fits.trans
    ((congrArg erase.thenMap open_identity_code.symm).trans
      (congrArg (fun map => map.thenMap openIdentity.code) (erase_reflexivity domain chosenPoint)).symm)


open SignatureKaposiKovacsDisplayedGeneralCodeMotive (member_universe_chart transported_member_read)
open SignatureKaposiKovacsDisplayedBetaReading (localMember)
open SignatureKaposiKovacsDisplayedGeneralMotive (Checked methodCode method_code_evaluates)
open SignatureKaposiKovacsDisplayedVaryingJ (evaluateUniversal_promote)

def oldMember : MemberAt oldIdentity.code :=
  method_ordinary_code ▸ actualMethod.ordinaryMember

private abbrev oldNativeProof := erase.thenMap oldMember.term.name

def selectedOld : MemberAt oldProofCode :=
  SignatureLexical.member erase oldIdentity.code oldNativeProof (fun entry => oldMember.atParameter (erase.apply entry))

private theorem method_universal_reads :
    actualMethod.universal = erase.thenMap (memberRead actualMethod.ordinaryMember) :=
  actualMethod.universal_reads.trans
    ((congrArg (fun map => (erase.thenMap map).thenMap (originalRead actualMethod.code.name)) actualMethod.ordinary_reads.symm).trans
      (congrArg (fun map => (erase.thenMap actualMethod.ordinaryMember.term.name).thenMap map)
        (realizedMember_universal actualMethod.change actualMethod.code.name)))

private theorem old_native_reads : oldNativeProof.thenMap (originalRead oldIdentity.code) = actualMethod.universal :=
  (congrArg erase.thenMap (transported_member_read method_ordinary_code actualMethod.ordinaryMember)).trans method_universal_reads.symm

private theorem selected_old_reads : selectedOld.term.name.thenMap (originalRead oldProofCode) = actualMethod.universal :=
  (member_universe_chart erase oldIdentity.code oldNativeProof (fun entry => oldMember.atParameter (erase.apply entry))).trans
    old_native_reads

theorem selected_old_native :
    selectedOld.term.name.thenMap (SignatureLexical.decodedMap erase oldIdentity.code).value = oldNativeProof :=
  Map.equal_of_apply_eq fun entry => SignatureLexical.member_reads erase oldIdentity.code oldNativeProof
    (fun value => oldMember.atParameter (erase.apply value)) entry

theorem selected_old_at :
    selectedOld.term.name.thenMap oldProof.family.projection = Map.identityMap _ :=
  Map.equal_of_apply_eq selectedOld.atParameter

def selectedNext : Map state.compiled.display.total.context openProof.family.total :=
  liftMap (Russell.decoded.reindexLift openProofCode) reflected actualMethod.universal
    (fun entry => congrArg (fun map => map.apply entry) open_universal_fits)

theorem selected_next_at : selectedNext.thenMap openProof.family.projection = reflected :=
  Map.equal_of_apply_eq fun entry => (Russell.decoded.reindexLift openProofCode).lift_parameter
    (reflected.apply entry) (actualMethod.universal.apply entry) (congrArg (fun map => map.apply entry) open_universal_fits)

private theorem selected_next_reads : selectedNext.thenMap (originalRead openProofCode) = actualMethod.universal :=
  Map.equal_of_apply_eq fun entry => (Russell.decoded.reindexLift openProofCode).lift_value
    (reflected.apply entry) (actualMethod.universal.apply entry) (congrArg (fun map => map.apply entry) open_universal_fits)

private abbrev nextNativeProof :=
  selectedNext.thenMap (SignatureLexical.decodedMap liftedErase openIdentity.code).value

private abbrev specializeProof := openIdentity.namedProofProjection restriction oldIdentity specialized_identity

set_option maxHeartbeats 1700000 in
private theorem specialized_proof_value : nextNativeProof = oldNativeProof.thenMap specializeProof.value := by
  have nextRead : nextNativeProof.thenMap (originalRead openIdentity.code) = actualMethod.universal :=
    (congrArg selectedNext.thenMap (realizedMember_universal liftedErase openIdentity.code)).trans selected_next_reads
  have previousRead := openIdentity.named_proof_projection_read restriction oldIdentity specialized_identity
  apply Map.equal_of_apply_eq
  intro d entry
  apply (Russell.decoded.reindexLift openIdentity.code).ext
  · have nextAt : (nextNativeProof.apply entry).1 = restriction.apply (erase.apply entry) :=
      ((SignatureLexical.decodedMap liftedErase openIdentity.code).over (selectedNext.apply entry)).trans
        ((congrArg liftedErase.apply (congrArg (fun map => map.apply entry) selected_next_at)).trans
          (congrArg (fun map => map.apply entry) (erase_reflexivity domain chosenPoint)))
    exact nextAt.trans ((specializeProof.over (oldNativeProof.apply entry)).trans
      (congrArg restriction.apply (oldMember.atParameter (erase.apply entry)))).symm
  · exact (congrArg (fun map => map.apply entry) nextRead).trans
      ((congrArg (fun map => map.apply (oldNativeProof.apply entry)) previousRead).trans
        (congrArg (fun map => map.apply entry) old_native_reads)).symm

abbrev oldSelected := selectedOld.term.name.thenMap (relativeProof domain oldResult chosenPoint)
abbrev newSelected := selectedNext.thenMap (relativeProof domainInMotive nestedResult openedPoint)
abbrev oldPredicate := relativePredicate erase domain.code domain.witness
abbrev openPredicate := relativePredicate liftedErase domainInMotive.code domainInMotive.witness

private theorem ambient_names :
    contextMap.thenMap (erase.thenMap domain.code.name) = liftedErase.thenMap domainInMotive.code.name :=
  (congrArg (fun map => map.thenMap domain.code.name) (opening_square domain chosenPoint)).trans
    (congrArg liftedErase.thenMap opened_domain_name.symm)

abbrev toOriginal := relative_ambient_map erase liftedErase domain.code domainInMotive.code contextMap ambient_names

theorem ambient_family : oldPredicate.reindex toOriginal.value = openPredicate :=
  relative_named_predicate (scope := previous) (next := liftedScope)
    erase liftedErase domain.code domainInMotive.code contextMap ambient_names
    domain.witness domainInMotive.witness
    (weakened_predicate_at domain (ScopeWeakening.motive previous outer) contextMap
      (opening_square domain chosenPoint) (Map.identityMap _)).symm

abbrev predicateProjection := SignatureKaposiKovacsDisplayedPathOverChange.ambientMap
  oldPredicate openPredicate toOriginal.value ambient_family

set_option maxHeartbeats 1400000 in
/-- At outer reflexivity the actual method proof projects to the same
ordinary proof cube used by the opened identity predicate. -/
theorem selected_identity_cube {d : Nat} (entry : state.compiled.display.total.context.At d) :
    toOriginal.value.apply ((newSelected.apply entry).2.value) = (oldSelected.apply entry).2.value := by
  apply relative_member_ext erase domain.code
  · have first := selected_relative_site domainInMotive nestedResult openedPoint
      selectedNext reflected selected_next_at entry
    have next := selected_relative_site domain oldResult chosenPoint
      selectedOld.term.name (Map.identityMap _) selected_old_at entry
    exact (toOriginal.over _).trans ((congrArg contextMap.apply first).trans next.symm)
  · have newRead := relative_proof_cube domainInMotive nestedResult openedPoint (selectedNext.apply entry)
    have oldRead := relative_proof_cube domain oldResult chosenPoint (selectedOld.term.name.apply entry)
    have specializes := openIdentity.named_proof_projection_cube restriction oldIdentity
      specialized_identity (oldNativeProof.apply entry)
    have member := congrArg (fun map => (openIdentity.proofDecode.apply (map.apply entry)).2.value) specialized_proof_value
    have full := member.trans specializes
    have names := openIdentity.named_ambient_projection_read restriction oldIdentity specialized_identity
    let oldValue := (oldIdentity.proofDecode.apply (oldNativeProof.apply entry)).2.value
    let fresh : (relativeAmbient (scope := liftedScope) liftedErase domainInMotive.code).family.total.At (d + 1) :=
      (newSelected.apply entry).2.value
    have equalReads := ambient_member_exact (scope := previous) (next := liftedScope)
      erase liftedErase domain.code domainInMotive.code contextMap ambient_names
    have selectedOldRead := congrArg (fun map => (oldIdentity.proofDecode.apply (map.apply entry)).2.value) selected_old_native
    exact (congrArg (fun map => map.apply fresh) equalReads).trans
      ((congrArg (originalRead domainInMotive.code.name).apply newRead).trans
        ((congrArg (originalRead domainInMotive.code.name).apply full).trans
          ((congrArg (fun map => map.apply oldValue) names).trans
            (congrArg (originalRead domain.code.name).apply (oldRead.trans selectedOldRead)).symm)))

abbrev openedSelectedFamily := (smallIdentityFamily domainInMotive nestedResult openedPoint).reindex selectedNext

/-- Evaluate the selected expanded motive at the actual referee
method, retaining the same compact family on the complete proof. -/
theorem opened_body_evaluation :
    methodCode domain chosenPoint actualBody actualOuterMotive = openedSelectedFamily.classify := by
  have computed := method_code_evaluates domain chosenPoint actualBody actualMethod actualOuterMotive
  have restored := evaluateUniversal_promote actualBody.witness reflected actualMethod.universal open_universal_fits
  have proofRead := checked_predicate_apply domainInMotive nestedResult openedPoint reflected selectedNext selected_next_at
  have preserved := predicate_agreement actualBody.witness actualBody.witness reflected reflected
    actualMethod.universal (selectedNext.thenMap (originalRead openProofCode)) rfl selected_next_reads.symm
      open_universal_fits (congrArg (fun map => map.thenMap openProofCode) selected_next_at)
  exact computed.trans (restored.trans (preserved.trans (proofRead.trans
    (StrictSmallDisplayedPaths.classify_change _ selectedNext).symm)))


end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedOpenedMemberBetaSelection
