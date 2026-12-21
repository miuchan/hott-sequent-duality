import CubicalSignatureKaposiKovacsDisplayedGeneralMotiveJ
import CubicalSignatureKaposiKovacsDisplayedRecursiveJExample
import CubicalSignatureKaposiKovacsDisplayedProgressiveRecursive
import CubicalSignatureKaposiKovacsDisplayedIdentityProofChange
import CubicalSignatureKaposiKovacsDisplayedMemberPayload
import CubicalSignatureKaposiKovacsDisplayedPathOverChange

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedGeneralMotiveIdentityExample

open SignatureIdentityCompiler (Context MemberIdentity)
open SignatureSurface (Term MemberAt)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host RawTerm Scope)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example
  (host state previous erase domain observedPoint point_lift_exists proofSource proof_available)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode ScopeWeakening Locals)
open SignatureKaposiKovacsDisplayedCodeScopes (Environment)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedSmallIdentity
  (LiftedMember identity memberIdentityChecked memberInPrefix memberInPrefix_parameter weakened_predicate_at)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open SignatureKaposiKovacsDisplayedRecursiveArgument (Source Matches tryLiftAt tryLiftAt_accepts identityDomain)
open SignatureKaposiKovacsDisplayedProofMotive
  (opened displayedOpening eraseOpening parameter openingForget opening_square endpointReading
    openedRoots openedMembers openedCodeReads readOpened proofReading)
open SignatureKaposiKovacsDisplayedDerivedJ (binder realizedMember_universal displayedPointed)
open SignatureKaposiKovacsDisplayedRecursiveAtoms (Readback reflexive evaluate_identity readCode readMember)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead readBased)
open SignatureKaposiKovacsDisplayedGeneralMotive (Checked check readBeta)

noncomputable section

def chosenPoint : LiftedMember erase domain.code domain.witness host (.variable 0) := Classical.choose point_lift_exists

theorem chosen_point_reads : tryLiftAt domain observedPoint = some chosenPoint := Classical.choose_spec point_lift_exists

private abbrev liftedScope := opened domain chosenPoint
private abbrev liftedErase := eraseOpening domain chosenPoint
private abbrev earlier := parameter domain chosenPoint
private abbrev nativeDrop := openingForget domain chosenPoint
private abbrev currentBinder := binder domain chosenPoint

private def environment : Environment host erase := ⟨state.compiled.locals, state.accepted.codeExpression⟩

private abbrev weakening := ScopeWeakening.motive previous currentBinder

def domainInMotive : CheckedCode host (scope := liftedScope) liftedErase (.variable 3) :=
  domain.weaken weakening earlier (opening_square domain chosenPoint)

theorem opened_domain_name : domainInMotive.code.name = nativeDrop.thenMap domain.code.name :=
  (Classical.choose_spec (weakening.variable_code domain.checked)).2

private abbrev roots := openedRoots domain chosenPoint state.accepted.roots
private abbrev codes := openedCodeReads domain chosenPoint environment
private abbrev members := openedMembers domain chosenPoint state.accepted.members (proofReading domain chosenPoint)
private abbrev endpoint := endpointReading domain chosenPoint

private theorem opened_domain_found (prior : Environment host erase) (known : prior.locals 1 = some domain) :
    openedCodeReads domain chosenPoint prior (.variable 3) = some domainInMotive := by
  have inherited := prior.locals.weaken_lookup weakening earlier (opening_square domain chosenPoint) 1
  rw [known] at inherited
  exact inherited

private theorem domain_read (prior : Environment host erase) (known : prior.locals 1 = some domain) :
    readCode roots (openedCodeReads domain chosenPoint prior) members (.variable 3) = some domainInMotive := by
  let table := openedCodeReads domain chosenPoint prior
  have found : table (.variable 3) = some domainInMotive := opened_domain_found prior known
  change ((((table (.variable 3)).map Readback.code).orElse (fun _ => (members (.variable 3)).map Readback.member)).orElse
    (fun _ => (roots 3).map Readback.stage)).bind Readback.asCode = _
  rw [found]
  rfl

private theorem endpoint_read : readMember roots codes members (.variable 1) = some endpoint := rfl

private def endpointSource : Source endpoint domainInMotive.code (Map.identityMap liftedScope.total) :=
  ⟨opened_domain_name.symm⟩

private theorem endpoint_matches :
    Matches (reading := endpoint) (identityDomain domainInMotive)
      (memberInPrefix liftedErase domainInMotive.code endpointSource.member) := by
  have atSurface : (memberInPrefix liftedErase domainInMotive.code endpointSource.member).thenMap
      (identityDomain domainInMotive).parameters = Map.identityMap (displayedOpening domain chosenPoint) :=
    Map.equal_of_apply_eq (memberInPrefix_parameter liftedErase domainInMotive.code endpointSource.member)
  have throughEndpoint : endpoint.parameter.thenMap (identityDomain domain).parameters = earlier :=
    Map.equal_of_apply_eq fun entry => entry.endpoint_at
  exact (congrArg (PredicateAt.ofWitness domainInMotive.witness) atSurface).trans
    ((weakened_predicate_at domain weakening earlier (opening_square domain chosenPoint) (Map.identityMap _)).trans
      (congrArg (PredicateAt.ofWitness domain.witness) throughEndpoint.symm))

private theorem endpoint_exists : ∃ selected, tryLiftAt domainInMotive endpoint = some selected :=
  Option.isSome_iff_exists.mp (tryLiftAt_accepts endpointSource endpoint_matches)

def openedPoint : LiftedMember (scope := liftedScope) liftedErase domainInMotive.code domainInMotive.witness host (.variable 1) :=
  Classical.choose endpoint_exists

theorem opened_point_reads : tryLiftAt domainInMotive endpoint = some openedPoint := Classical.choose_spec endpoint_exists

def bodySource : RawTerm := .memberIdentity (.variable 3) (.variable 1) (.variable 1)

def identityMotive : CheckedCode host (scope := liftedScope) liftedErase bodySource :=
  memberIdentityChecked domainInMotive openedPoint openedPoint

/-- The ordinary recursive source checker uses the genuinely bound
endpoint twice to form the varying identity code. -/
theorem identity_motive_reads :
    readOpened domain chosenPoint environment state.accepted.roots state.accepted.members (proofReading domain chosenPoint)
      bodySource = some identityMotive := by
  unfold readOpened readCode
  exact congrArg (fun result => result.bind Readback.asCode)
    (evaluate_identity roots codes members (domain_read environment rfl) endpoint_read endpoint_read opened_point_reads opened_point_reads)

def actualMethod : Reading host erase proofSource := reflexive domain chosenPoint

theorem actual_method_reads : state.accepted.memberExpression proofSource = some actualMethod :=
  proof_available chosenPoint chosen_point_reads

abbrev oldIdentity := identity domain chosenPoint chosenPoint
abbrev openIdentity := identity domainInMotive openedPoint openedPoint

private abbrev universalMember {X : Context.{0}} {code : Map X russellUniverse.{0}}
    (value : SignatureSurface.MemberAt code) := value.term.name.thenMap (Russell.decoded.reindexFamilyMap code).value

private theorem cast_member {X : Context.{0}} {first next : Map X russellUniverse.{0}}
    (same : first = next) (value : SignatureSurface.MemberAt first) :
    universalMember (show SignatureSurface.MemberAt next from same ▸ value) = universalMember value := by
  cases same
  rfl

private theorem lift_ordinary {scope : Scope.{0}} {P : Context.{0}} {over : Map P scope.total}
    {type raw : RawTerm} (annotation : CheckedCode host over type) (reading : Reading host over raw)
    (value : LiftedMember over annotation.code annotation.witness host raw) :
    universalMember value.member = reading.term.name.thenMap (Russell.decoded.reindexFamilyMap reading.code.name).value := by
  have converted := value.reads
  unfold Host.atMember at converted
  rw [reading.checked, Option.bind_some, reading.erases] at converted
  obtain ⟨permitted, exactValue⟩ := (host.identity.member_eq_some _ _).mp converted
  exact (congrArg universalMember exactValue).trans
    ((cast_member (host.identity.sound permitted) reading.ordinaryMember).trans
      ((congrArg reading.ordinaryMember.term.name.thenMap (realizedMember_universal reading.change reading.code.name)).symm.trans
        (congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap reading.code.name).value) reading.ordinary_reads)))

private theorem endpoint_value : endpoint.term.name = currentBinder.endpoint := by
  change (SignatureLargeApplication.decodedArgument nativeDrop domain.code (SignatureKaposiKovacsDisplayedProofMotive.endpointMember domain chosenPoint)).name = _
  exact Map.equal_of_apply_eq fun entry => SignatureLexical.member_reads nativeDrop domain.code.name
    currentBinder.endpoint currentBinder.endpoint_over entry

theorem opened_endpoint_specializes :
    currentBinder.refl.thenMap (universalMember openedPoint.member) = universalMember chosenPoint.member := by
  have reflected : currentBinder.refl.thenMap currentBinder.endpoint = chosenPoint.member.term.name :=
    Map.equal_of_apply_eq currentBinder.refl_endpoint
  exact (congrArg currentBinder.refl.thenMap (lift_ordinary domainInMotive endpoint openedPoint)).trans
    ((congrArg (fun map => (currentBinder.refl.thenMap map).thenMap (Russell.decoded.reindexFamilyMap domain.code.name).value)
      endpoint_value).trans
        (congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap domain.code.name).value) reflected))

private theorem open_identity_native_type : (openIdentity.substitute currentBinder.refl).type = oldIdentity.type :=
  congrArg currentBinder.refl.thenMap opened_domain_name

theorem specialized_identity : openIdentity.substitute currentBinder.refl = oldIdentity := by
  apply MemberIdentity.eq_of_endpoints open_identity_native_type
  · exact (openIdentity.substitute_endpoint currentBinder.refl false).trans opened_endpoint_specializes
  · exact (openIdentity.substitute_endpoint currentBinder.refl true).trans opened_endpoint_specializes

theorem identity_motive_specializes :
    currentBinder.refl.thenMap identityMotive.code.name = oldIdentity.code :=
  (openIdentity.substitute_code currentBinder.refl).symm.trans (congrArg MemberIdentity.code specialized_identity)

private theorem method_synthesizes :
    (RawTerm.elaborate host previous proofSource).bind Value.eraseCore =
      some (.member actualMethod.ordinaryCode actualMethod.ordinaryMember) :=
  Option.bind_eq_some_iff.mpr ⟨actualMethod.lexical, actualMethod.checked, actualMethod.erases⟩

private theorem native_exists : Nonempty (BasedRead host previous currentBinder bodySource proofSource) := by
  let value := SignatureSurface.Synthesized.member actualMethod.ordinaryCode actualMethod.ordinaryMember
  have fits : SignatureSurface.Binding.MethodPremise host.identity currentBinder identityMotive.code value :=
    identity_motive_specializes.symm
  obtain ⟨⟨data, inferred, converted⟩, prepared⟩ :=
    (SignatureSurface.Binding.motive_succeeds host.identity currentBinder identityMotive.code value).mpr fits
  exact ⟨⟨identityMotive.code, identityMotive.checked, value, method_synthesizes, data, inferred, converted, prepared⟩⟩

def nativeReading : BasedRead host previous currentBinder bodySource proofSource :=
  Classical.choice native_exists

theorem identity_native_motive_reads :
    readBased host previous currentBinder bodySource proofSource = some nativeReading :=
  nativeReading.replay

open SignatureKaposiKovacsDisplayedSmallIdentity
  (codeInPrefix decodedProof relativeProof relativeLine relativeEnds relativePredicate relativeAmbient readRelativeMember
    relative_ambient_map ambient_member_exact relative_member_ext relative_named_predicate
    checked_predicate_apply smallIdentityFamily relative_proof_cube selected_relative_site selected_relative_endpoint)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureKaposiKovacsDisplayedProofMotive (erase_reflexivity originalRead)
open BoundSides (CubeSub)

private abbrev reflected := (displayedPointed domain chosenPoint).reflexivity
private abbrev oldProofCode := codeInPrefix domain chosenPoint chosenPoint
private abbrev openedProofCode := codeInPrefix domainInMotive openedPoint openedPoint
private abbrev oldProof := decodedProof domain chosenPoint chosenPoint
private abbrev openedProof := decodedProof domainInMotive openedPoint openedPoint

private theorem method_universal_fits : actualMethod.universal.thenMap Russell.decoded.projection = oldProofCode := by
  refine (congrArg (fun map => map.thenMap Russell.decoded.projection) actualMethod.universal_reads).trans ?_
  apply Map.equal_of_apply_eq
  intro d entry
  exact congrArg actualMethod.code.name.apply (actualMethod.atChange (erase.apply entry))

private theorem opened_universal_fits : actualMethod.universal.thenMap Russell.decoded.projection =
    reflected.thenMap openedProofCode :=
  method_universal_fits.trans
    ((congrArg erase.thenMap identity_motive_specializes.symm).trans
      (congrArg (fun map => map.thenMap openIdentity.code) (erase_reflexivity domain chosenPoint)).symm)

private def selectProof {P Q : Context.{0}} (code : Map Q russellUniverse.{0}) (parameter : Map P Q)
    (member : Map P Russell.decoded.{0}.total) (fits : member.thenMap Russell.decoded.projection = parameter.thenMap code) :
    Map P (Russell.decodeFibrant code).family.total :=
  liftMap (Russell.decoded.reindexLift code) parameter member (fun value => congrArg (fun map => map.apply value) fits)

private theorem select_proof_at {P Q : Context.{0}} (code : Map Q russellUniverse.{0}) (parameter : Map P Q)
    (member : Map P Russell.decoded.{0}.total) (fits : member.thenMap Russell.decoded.projection = parameter.thenMap code) :
    (selectProof code parameter member fits).thenMap (Russell.decodeFibrant code).family.projection = parameter :=
  Map.equal_of_apply_eq fun value => (Russell.decoded.reindexLift code).lift_parameter
    (parameter.apply value) (member.apply value) (congrArg (fun map => map.apply value) fits)

private theorem select_proof_reads {P Q : Context.{0}} (code : Map Q russellUniverse.{0}) (parameter : Map P Q)
    (member : Map P Russell.decoded.{0}.total) (fits : member.thenMap Russell.decoded.projection = parameter.thenMap code) :
    (selectProof code parameter member fits).thenMap (originalRead code) = member :=
  Map.equal_of_apply_eq fun value => (Russell.decoded.reindexLift code).lift_value
    (parameter.apply value) (member.apply value) (congrArg (fun map => map.apply value) fits)

private abbrev selectedOld := selectProof oldProofCode (Map.identityMap _) actualMethod.universal method_universal_fits
private abbrev selectedNext := selectProof openedProofCode reflected actualMethod.universal opened_universal_fits

private theorem selected_old_at : selectedOld.thenMap oldProof.family.projection = Map.identityMap _ :=
  select_proof_at oldProofCode (Map.identityMap _) actualMethod.universal method_universal_fits

private theorem selected_next_at : selectedNext.thenMap openedProof.family.projection = reflected :=
  select_proof_at openedProofCode reflected actualMethod.universal opened_universal_fits

private theorem selected_old_reads : selectedOld.thenMap (originalRead oldProofCode) = actualMethod.universal :=
  select_proof_reads oldProofCode (Map.identityMap _) actualMethod.universal method_universal_fits

private theorem selected_next_reads : selectedNext.thenMap (originalRead openedProofCode) = actualMethod.universal :=
  select_proof_reads openedProofCode reflected actualMethod.universal opened_universal_fits

private abbrev oldNativeProof :=
  selectedOld.thenMap (SignatureLexical.decodedMap erase oldIdentity.code).value

private abbrev nextNativeProof :=
  selectedNext.thenMap (SignatureLexical.decodedMap liftedErase openIdentity.code).value

private abbrev specializeProof := openIdentity.namedProofProjection currentBinder.refl oldIdentity specialized_identity
private abbrev specializeAmbient := openIdentity.namedAmbientProjection currentBinder.refl oldIdentity specialized_identity

set_option maxHeartbeats 1600000 in
private theorem specialized_proof_value : nextNativeProof = oldNativeProof.thenMap specializeProof.value := by
  have oldRead : oldNativeProof.thenMap (originalRead oldIdentity.code) = actualMethod.universal :=
    (congrArg selectedOld.thenMap (realizedMember_universal erase oldIdentity.code)).trans selected_old_reads
  have nextRead : nextNativeProof.thenMap (originalRead openIdentity.code) = actualMethod.universal :=
    (congrArg selectedNext.thenMap (realizedMember_universal liftedErase openIdentity.code)).trans selected_next_reads
  have proofRead := openIdentity.named_proof_projection_read currentBinder.refl oldIdentity specialized_identity
  apply Map.equal_of_apply_eq
  intro d entry
  apply (Russell.decoded.reindexLift openIdentity.code).ext
  · have oldAt : (oldNativeProof.apply entry).1 = erase.apply entry :=
      ((SignatureLexical.decodedMap erase oldIdentity.code).over (selectedOld.apply entry)).trans
        (congrArg erase.apply (congrArg (fun map => map.apply entry) selected_old_at))
    have nextAt : (nextNativeProof.apply entry).1 = currentBinder.refl.apply (erase.apply entry) :=
      ((SignatureLexical.decodedMap liftedErase openIdentity.code).over (selectedNext.apply entry)).trans
        ((congrArg liftedErase.apply (congrArg (fun map => map.apply entry) selected_next_at)).trans
          (congrArg (fun map => map.apply entry) (erase_reflexivity domain chosenPoint)))
    exact nextAt.trans ((specializeProof.over (oldNativeProof.apply entry)).trans (congrArg currentBinder.refl.apply oldAt)).symm
  · exact (congrArg (fun map => map.apply entry) nextRead).trans
      ((congrArg (fun map => map.apply (oldNativeProof.apply entry)) proofRead).trans
        (congrArg (fun map => map.apply entry) oldRead)).symm

private abbrev originalSelectedLine := selectedOld.thenMap (relativeProof domain chosenPoint chosenPoint)
private abbrev openedSelectedLine := selectedNext.thenMap (relativeProof domainInMotive openedPoint openedPoint)

private theorem ambient_names :
    earlier.thenMap (erase.thenMap domain.code.name) = liftedErase.thenMap domainInMotive.code.name :=
  (congrArg (fun map => map.thenMap domain.code.name) (opening_square domain chosenPoint)).trans
    (congrArg liftedErase.thenMap opened_domain_name.symm)

private abbrev toOriginalAmbient := relative_ambient_map erase liftedErase domain.code domainInMotive.code earlier ambient_names

set_option maxHeartbeats 1200000 in
/-- Projecting the actual selected opened proof cube at reflexivity
recovers every coordinate of the old selected native proof. -/
theorem selected_identity_cube {d : Nat} (entry : state.compiled.display.total.context.At d) :
    toOriginalAmbient.value.apply ((openedSelectedLine.apply entry).2.value) = (originalSelectedLine.apply entry).2.value := by
  apply SignatureKaposiKovacsDisplayedSmallIdentity.relative_member_ext erase domain.code
  · have first := selected_relative_site domainInMotive openedPoint openedPoint
      selectedNext reflected selected_next_at entry
    have next := selected_relative_site domain chosenPoint chosenPoint selectedOld (Map.identityMap _) selected_old_at entry
    exact (toOriginalAmbient.over _).trans ((congrArg earlier.apply first).trans next.symm)
  · have openRead := relative_proof_cube domainInMotive openedPoint openedPoint (selectedNext.apply entry)
    have oldRead := relative_proof_cube domain chosenPoint chosenPoint (selectedOld.apply entry)
    have specializes := openIdentity.named_proof_projection_cube currentBinder.refl oldIdentity
      specialized_identity (oldNativeProof.apply entry)
    have member := congrArg (fun map => (openIdentity.proofDecode.apply (map.apply entry)).2.value) specialized_proof_value
    have full := member.trans specializes
    have names := openIdentity.named_ambient_projection_read currentBinder.refl oldIdentity specialized_identity
    let oldValue := (oldIdentity.proofDecode.apply (oldNativeProof.apply entry)).2.value
    let fresh : (relativeAmbient (scope := liftedScope) liftedErase domainInMotive.code).family.total.At (d + 1) :=
      (openedSelectedLine.apply entry).2.value
    have equalReads := ambient_member_exact (scope := previous) (next := liftedScope)
      erase liftedErase domain.code domainInMotive.code earlier ambient_names
    exact (congrArg (fun map => map.apply fresh) equalReads).trans
      ((congrArg (originalRead domainInMotive.code.name).apply openRead).trans
        ((congrArg (originalRead domainInMotive.code.name).apply full).trans
          ((congrArg (fun map => map.apply oldValue) names).trans
            (congrArg (originalRead domain.code.name).apply oldRead).symm)))

open SignatureKaposiKovacsDisplayedRecursiveArgument (try_lift_payload)
open SignatureKaposiKovacsDisplayedProofMotive (original_member_in_prefix)
open SignatureKaposiKovacsDisplayedPathOverChange (ambientMap selected_equal)
open SignatureKaposiKovacsDisplayedRules (overLine)

private abbrev oldPredicate := relativePredicate erase domain.code domain.witness
private abbrev openPredicate := relativePredicate liftedErase domainInMotive.code domainInMotive.witness

private theorem predicate_ambient_change : oldPredicate.reindex toOriginalAmbient.value = openPredicate :=
  relative_named_predicate (scope := previous) (next := liftedScope) erase liftedErase domain.code domainInMotive.code earlier ambient_names
    domain.witness domainInMotive.witness
    (weakened_predicate_at domain weakening earlier (opening_square domain chosenPoint) (Map.identityMap _)).symm

private abbrev predicateProjection := ambientMap oldPredicate openPredicate toOriginalAmbient.value predicate_ambient_change

private theorem endpoint_at_reflection :
    reflected.thenMap endpoint.displayed = chosenPoint.lift := by
  apply Map.equal_of_apply_eq
  intro d entry
  exact restrict_weaken_close (displayedPointed domain chosenPoint).total (chosenPoint.lift.apply entry) true

private theorem selected_endpoint_member :
    (reflected.thenMap (memberInPrefix liftedErase domainInMotive.code openedPoint.member)).thenMap
        (readRelativeMember liftedErase domainInMotive.code) =
      (memberInPrefix erase domain.code chosenPoint.member).thenMap (readRelativeMember erase domain.code) := by
  exact (congrArg reflected.thenMap (original_member_in_prefix liftedErase openedPoint.member)).trans
    ((congrArg (fun map => map.thenMap (universalMember openedPoint.member)) (erase_reflexivity domain chosenPoint)).trans
      ((congrArg erase.thenMap opened_endpoint_specializes).trans (original_member_in_prefix erase chosenPoint.member).symm))

private theorem selected_endpoint_base {d : Nat} (entry : state.compiled.display.total.context.At d) :
    toOriginalAmbient.value.apply ((memberInPrefix liftedErase domainInMotive.code openedPoint.member).apply (reflected.apply entry)) =
      (memberInPrefix erase domain.code chosenPoint.member).apply entry := by
  let projected := (memberInPrefix liftedErase domainInMotive.code openedPoint.member).apply (reflected.apply entry)
  apply SignatureKaposiKovacsDisplayedSmallIdentity.relative_member_ext erase domain.code
  · exact (toOriginalAmbient.over projected).trans
      ((congrArg earlier.apply (memberInPrefix_parameter liftedErase domainInMotive.code openedPoint.member (reflected.apply entry))).trans
        (memberInPrefix_parameter erase domain.code chosenPoint.member entry).symm)
  · exact (congrArg (fun map : Map (relativeAmbient (scope := liftedScope) liftedErase domainInMotive.code).family.total Russell.decoded.{0}.total => map.apply projected)
      (ambient_member_exact (scope := previous) (next := liftedScope) erase liftedErase domain.code domainInMotive.code earlier ambient_names)).trans
      (congrArg (fun map => map.apply entry) selected_endpoint_member)

private theorem second_heq {A : Type 1} {F : A → Type} {left right : Sigma F} (same : left = right) :
    HEq left.2 right.2 := by
  cases same
  rfl

private theorem selected_endpoint_payload {d : Nat} (entry : state.compiled.display.total.context.At d) :
    HEq (openedPoint.lift.apply (reflected.apply entry)).2 (chosenPoint.lift.apply entry).2 :=
  (try_lift_payload endpoint domainInMotive opened_point_reads (reflected.apply entry)).trans
    (second_heq (congrArg (fun map => map.apply entry) endpoint_at_reflection))

set_option maxHeartbeats 1400000 in
/-- Both lifted endpoints of the opened identity specialize to the
actual original lift with its displayed fibre value. -/
theorem selected_displayed_endpoint {d : Nat} (entry : state.compiled.display.total.context.At d) :
    predicateProjection.value.apply (openedPoint.lift.apply (reflected.apply entry)) = chosenPoint.lift.apply entry := by
  let value := openedPoint.lift.apply (reflected.apply entry)
  have over := (predicateProjection.over value).trans
    ((congrArg toOriginalAmbient.value.apply (congrArg (fun map => map.apply (reflected.apply entry)) openedPoint.projects)).trans
      ((selected_endpoint_base entry).trans (congrArg (fun map => map.apply entry) chosenPoint.projects).symm))
  have fibre := oldPredicate.family.realizedMap_value toOriginalAmbient.value (congrArg Fibrant.family predicate_ambient_change) value
  exact Sigma.ext over (fibre.trans (selected_endpoint_payload entry))

private theorem original_line_parameter {d : Nat} (entry : state.compiled.display.total.context.At d) :
    (originalSelectedLine.apply entry).1 = entry :=
  congrArg (fun map => map.apply entry) selected_old_at

private theorem opened_line_parameter {d : Nat} (entry : state.compiled.display.total.context.At d) :
    (openedSelectedLine.apply entry).1 = reflected.apply entry :=
  congrArg (fun map => map.apply entry) selected_next_at

private theorem selected_identity_boundary {d : Nat} (entry : state.compiled.display.total.context.At d) (side : Bool) :
    predicateProjection.value.apply (((relativeEnds domainInMotive openedPoint openedPoint).lift side).apply
      (openedSelectedLine.apply entry).1) =
      ((relativeEnds domain chosenPoint chosenPoint).lift side).apply (originalSelectedLine.apply entry).1 := by
  cases side <;>
    exact (congrArg (fun parameter => predicateProjection.value.apply (openedPoint.lift.apply parameter)) (opened_line_parameter entry)).trans
      ((selected_displayed_endpoint entry).trans (congrArg chosenPoint.lift.apply (original_line_parameter entry)).symm)

private abbrev originalSelectedFamily := (smallIdentityFamily domain chosenPoint chosenPoint).reindex selectedOld
private abbrev openedSelectedFamily := (smallIdentityFamily domainInMotive openedPoint openedPoint).reindex selectedNext

/-- The two predicates on the same selected proof have exactly the
same carrier and chosen composition after contextual pullback. -/
theorem selected_identity_families : originalSelectedFamily = openedSelectedFamily := by
  let old := SmallDisplayedPaths.fibrant oldPredicate
    (overLine (relativeLine domain chosenPoint chosenPoint) oldPredicate (relativeEnds domain chosenPoint chosenPoint))
  let new := SmallDisplayedPaths.fibrant openPredicate
    (overLine (relativeLine domainInMotive openedPoint openedPoint) openPredicate
      (relativeEnds domainInMotive openedPoint openedPoint))
  have shape := selected_equal (relativeLine domain chosenPoint chosenPoint) (relativeLine domainInMotive openedPoint openedPoint)
    oldPredicate openPredicate (relativeEnds domain chosenPoint chosenPoint) (relativeEnds domainInMotive openedPoint openedPoint)
    toOriginalAmbient.value predicate_ambient_change originalSelectedLine openedSelectedLine
    selected_identity_cube selected_identity_boundary
  exact (old.reindex_compose (relativeProof domain chosenPoint chosenPoint) selectedOld).trans
    (shape.trans (new.reindex_compose (relativeProof domainInMotive openedPoint openedPoint) selectedNext).symm)

open SignatureKaposiKovacsDisplayedVaryingJ (evaluateUniversal_promote)
open SignatureKaposiKovacsDisplayedGeneralMotive (methodCode method_code_evaluates read_beta_replays)
open SignatureKaposiKovacsDisplayedRecursiveAtoms (reflexive_predicate)
open SignatureKaposiKovacsDisplayedRecursiveArgument (predicate_agreement)

private theorem selected_method_code {scope : Scope.{0}} {P : Context.{0}} {over : Map P scope.total}
    {type pointSource methodSource : RawTerm} (annotation : CheckedCode host over type)
    (point : LiftedMember over annotation.code annotation.witness host pointSource) (reading : Reading host over methodSource)
    (retained : reading.predicateAt = PredicateAt.ofWitness (memberIdentityChecked annotation point point).witness (Map.identityMap P))
    (fits : reading.universal.thenMap Russell.decoded.projection = codeInPrefix annotation point point)
    (selected : Map P (decodedProof annotation point point).family.total)
    (atParameter : selected.thenMap (decodedProof annotation point point).family.projection = Map.identityMap P)
    (native : selected.thenMap (originalRead (codeInPrefix annotation point point)) = reading.universal) :
    reading.displayedCode = ((smallIdentityFamily annotation point point).reindex selected).classify := by
  let source := memberIdentityChecked annotation point point
  let site := reading.parameter.thenMap reading.domain.parameters
  have rendered := (reading.domain.witness.apply_substitute reading.parameter reading.domain.parameters reading.domain.universal
    reading.domain.universal_over).symm
  have same := predicate_agreement reading.domain.witness source.witness site (Map.identityMap P)
    reading.universal reading.universal retained rfl
      (congrArg reading.parameter.thenMap reading.domain.universal_over) fits
  have selectedValue := checked_predicate_apply annotation point point (Map.identityMap P) selected atParameter
  have preserved := predicate_agreement source.witness source.witness (Map.identityMap P) (Map.identityMap P)
    reading.universal (selected.thenMap (originalRead (codeInPrefix annotation point point))) rfl native.symm
      fits (congrArg (fun map => map.thenMap (codeInPrefix annotation point point)) atParameter)
  exact rendered.trans (same.trans (preserved.trans (selectedValue.trans
    (StrictSmallDisplayedPaths.classify_change _ selected).symm)))

private theorem old_body_evaluation :
    actualMethod.displayedCode = originalSelectedFamily.classify :=
  selected_method_code domain chosenPoint actualMethod (reflexive_predicate domain chosenPoint)
    method_universal_fits selectedOld selected_old_at selected_old_reads

private theorem opened_body_evaluation :
    methodCode domain chosenPoint identityMotive nativeReading = openedSelectedFamily.classify := by
  have computed := method_code_evaluates domain chosenPoint identityMotive actualMethod nativeReading
  have restored := evaluateUniversal_promote identityMotive.witness reflected actualMethod.universal opened_universal_fits
  have proofRead := checked_predicate_apply domainInMotive openedPoint openedPoint reflected selectedNext selected_next_at
  have preserved := predicate_agreement identityMotive.witness identityMotive.witness reflected reflected
    actualMethod.universal (selectedNext.thenMap (originalRead openedProofCode)) rfl selected_next_reads.symm
      opened_universal_fits (congrArg (fun map => map.thenMap openedProofCode) selected_next_at)
  exact computed.trans (restored.trans (preserved.trans (proofRead.trans
    (StrictSmallDisplayedPaths.classify_change _ selectedNext).symm)))

/-- The real reflexivity method has the exact display required by
the varying identity motive, evaluated on its actual native proof. -/
theorem identity_method_compatible :
    actualMethod.displayedCode = methodCode domain chosenPoint identityMotive nativeReading :=
  old_body_evaluation.trans ((congrArg Fibrant.classify selected_identity_families).trans opened_body_evaluation.symm)

def selectedIdentityMotive : Checked domain chosenPoint identityMotive actualMethod :=
  ⟨nativeReading, identity_method_compatible⟩

theorem identity_motive_checks :
    check domain chosenPoint identityMotive actualMethod = some selectedIdentityMotive :=
  selectedIdentityMotive.replay

def identityBetaSource : RawTerm := .memberBeta (.variable 1) (.variable 0) bodySource proofSource

/-- The arbitrary-motive rule accepts the actual computation with the
varying identity motive and its previously read method. -/
theorem identity_beta_reads :
    readBeta domain chosenPoint identityMotive actualMethod = some selectedIdentityMotive.beta :=
  read_beta_replays domain chosenPoint identityMotive actualMethod selectedIdentityMotive

theorem identity_beta_native :
    RawTerm.elaborate host previous identityBetaSource = some selectedIdentityMotive.beta.lexical :=
  selectedIdentityMotive.beta_checks

open SignatureKaposiKovacsDisplayedRecursiveArgument (tryLiftAtCompatible)
open SignatureKaposiKovacsDisplayedRecursiveJ (argumentCode)

private abbrev reflArgument := argumentCode domain chosenPoint chosenPoint

private def proofConversion : Source actualMethod reflArgument.code (Map.identityMap previous.total) := ⟨rfl⟩

private theorem refl_proof_lifts : ∃ path, tryLiftAt reflArgument actualMethod = some path := by
  have parameterAt : (memberInPrefix erase reflArgument.code proofConversion.member).thenMap
      (identityDomain reflArgument).parameters = Map.identityMap _ :=
    Map.equal_of_apply_eq (memberInPrefix_parameter erase reflArgument.code proofConversion.member)
  have selected : Matches (reading := actualMethod) (identityDomain reflArgument)
      (memberInPrefix erase reflArgument.code proofConversion.member) :=
    (congrArg (PredicateAt.ofWitness reflArgument.witness) parameterAt).trans (reflexive_predicate domain chosenPoint).symm
  exact Option.isSome_iff_exists.mp (tryLiftAt_accepts proofConversion selected)

def identityJSource : RawTerm := .memberJ (.variable 1) (.variable 0) bodySource proofSource (.variable 0) proofSource

theorem identity_j_accepts :
    (SignatureKaposiKovacsDisplayedGeneralMotive.readJ domain chosenPoint identityMotive actualMethod observedPoint actualMethod).isSome := by
  have endpointAt : tryLiftAtCompatible domain observedPoint = some chosenPoint := by
    unfold tryLiftAtCompatible
    rw [chosen_point_reads]
    rfl
  obtain ⟨path, checked⟩ := refl_proof_lifts
  have proofAt : tryLiftAtCompatible reflArgument actualMethod = some path := by
    unfold tryLiftAtCompatible
    rw [checked]
    rfl
  rw [SignatureKaposiKovacsDisplayedGeneralMotive.read_j_replays domain chosenPoint identityMotive actualMethod observedPoint actualMethod selectedIdentityMotive]
  exact selectedIdentityMotive.read_j_accepts observedPoint actualMethod endpointAt proofAt

theorem identity_j_reads :
    ∃ result : Reading host erase identityJSource,
      SignatureKaposiKovacsDisplayedGeneralMotive.readJ domain chosenPoint identityMotive actualMethod observedPoint actualMethod =
        some result ∧ RawTerm.elaborate host previous identityJSource = some result.lexical := by
  obtain ⟨result, accepted⟩ := Option.isSome_iff_exists.mp identity_j_accepts
  exact ⟨result, accepted, result.checked⟩

open SignatureKaposiKovacsDisplayedRecursiveAtoms
  (MemberBetas MemberJs CodeRules noMemberBetas noMemberJs noCodeRules evaluateWith evaluate_reflexive_with readCodeWith readMemberWith)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example (code_available point_available)

private abbrev initialHistory := state.accepted

private theorem initial_type_with (betas : MemberBetas host erase) (calls : MemberJs host erase) (rules : CodeRules host erase) :
    readCodeWith initialHistory.roots initialHistory.atomCodes initialHistory.members betas (.variable 1) calls rules = some domain :=
  code_available

private theorem initial_point_with (betas : MemberBetas host erase) (calls : MemberJs host erase) (rules : CodeRules host erase) :
    readMemberWith initialHistory.roots initialHistory.atomCodes initialHistory.members betas (.variable 0) calls rules = some observedPoint :=
  point_available

private theorem initial_method_with (betas : MemberBetas host erase) (calls : MemberJs host erase) (rules : CodeRules host erase) :
    readMemberWith initialHistory.roots initialHistory.atomCodes initialHistory.members betas proofSource calls rules = some actualMethod :=
  congrArg (fun value => value.bind Readback.asMember)
    (evaluate_reflexive_with initialHistory.roots initialHistory.atomCodes initialHistory.members betas calls rules
      (initial_type_with betas calls rules) (initial_point_with betas calls rules) chosen_point_reads)

private theorem chosen_compatible : tryLiftAtCompatible domain observedPoint = some chosenPoint := by
  unfold tryLiftAtCompatible
  rw [chosen_point_reads]
  rfl

private theorem history_body :
    initialHistory.readMotiveBody domain chosenPoint bodySource = some identityMotive := by
  let retained : Environment host erase :=
    ⟨state.compiled.locals, readCode initialHistory.roots initialHistory.atomCodes initialHistory.members⟩
  let codeTable := openedCodeReads domain chosenPoint retained
  have codeAt : readCode roots codeTable members (.variable 3) = some domainInMotive := domain_read retained rfl
  have endpointAt : readMember roots codeTable members (.variable 1) = some endpoint := rfl
  change (SignatureKaposiKovacsDisplayedRecursiveAtoms.evaluate roots codeTable members bodySource).bind Readback.asCode = _
  exact congrArg (fun value => value.bind Readback.asCode)
    (evaluate_identity roots codeTable members codeAt endpointAt endpointAt opened_point_reads opened_point_reads)

private theorem old_beta_reader_declines :
    readMember initialHistory.roots initialHistory.atomCodes initialHistory.members identityBetaSource = none := by
  have typeRead := code_available
  have pointRead := point_available
  have methodRead : readMember initialHistory.roots initialHistory.atomCodes initialHistory.members proofSource = some actualMethod :=
    initial_method_with noMemberBetas noMemberJs noCodeRules
  unfold readCode SignatureKaposiKovacsDisplayedRecursiveAtoms.evaluate at typeRead
  unfold readMember SignatureKaposiKovacsDisplayedRecursiveAtoms.evaluate at pointRead methodRead
  unfold readMember SignatureKaposiKovacsDisplayedRecursiveAtoms.evaluate
  rw [identityBetaSource, evaluateWith]
  simp only [Option.bind_eq_bind, typeRead, pointRead, methodRead]
  rfl

/-- The default accepted history reaches the flexible motive reader
on the original written identity β through the earlier declarations. -/
theorem history_identity_beta :
    state.accepted.memberExpression identityBetaSource = some selectedIdentityMotive.beta := by
  let betas : MemberBetas host erase := initialHistory.proofMotiveReads
  let calls : MemberJs host erase := initialHistory.proofMotiveCalls
  let rules : CodeRules host erase := initialHistory.codeMotiveRules
  have selected := initialHistory.proofMotiveReads_ofOpened domain observedPoint actualMethod chosen_compatible
    history_body (by rfl) identity_beta_reads
  exact initialHistory.memberExpression_ofMemberBeta old_beta_reader_declines
    (initial_type_with betas calls rules) (initial_point_with betas calls rules)
    (initial_method_with betas calls rules) (by rfl) selected

private theorem old_j_reader_declines :
    readMember initialHistory.roots initialHistory.atomCodes initialHistory.members identityJSource = none := by
  have typeRead := code_available
  have pointRead := point_available
  have methodRead : readMember initialHistory.roots initialHistory.atomCodes initialHistory.members proofSource = some actualMethod :=
    initial_method_with noMemberBetas noMemberJs noCodeRules
  unfold readCode SignatureKaposiKovacsDisplayedRecursiveAtoms.evaluate at typeRead
  unfold readMember SignatureKaposiKovacsDisplayedRecursiveAtoms.evaluate at pointRead methodRead
  unfold readMember SignatureKaposiKovacsDisplayedRecursiveAtoms.evaluate
  rw [identityJSource, evaluateWith]
  simp only [Option.bind_eq_bind, typeRead, pointRead, methodRead]
  rfl

theorem history_identity_j :
    ∃ result : Reading host erase identityJSource,
      state.accepted.memberExpression identityJSource = some result ∧
        RawTerm.elaborate host previous identityJSource = some result.lexical := by
  obtain ⟨result, read, native⟩ := identity_j_reads
  let betas : MemberBetas host erase := initialHistory.proofMotiveReads
  let calls : MemberJs host erase := initialHistory.proofMotiveCalls
  let rules : CodeRules host erase := initialHistory.codeMotiveRules
  have selected := initialHistory.proofMotiveCalls_ofOpened domain observedPoint actualMethod observedPoint actualMethod
    chosen_compatible history_body (by rfl) read
  exact ⟨result, initialHistory.memberExpression_ofMemberJ old_j_reader_declines
    (initial_type_with betas calls rules) (initial_point_with betas calls rules) (initial_method_with betas calls rules)
    (initial_point_with betas calls rules) (initial_method_with betas calls rules) (by rfl) selected, native⟩


end

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedGeneralMotiveIdentityExample
