import CubicalSignatureKaposiKovacsDisplayedOpenedCodeBetaReplay
import CubicalSignatureKaposiKovacsDisplayedCodeJDisplaySpecialization
import CubicalSignatureKaposiKovacsDisplayedPathOverChange
import CubicalSignatureKaposiKovacsDisplayedMemberPayload
import CubicalSignatureKaposiKovacsDisplayedIdentityProofChange

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedOpenedCodeBeta

open SignatureIdentityCompiler (Context MemberIdentity)
open SignatureSurface (MemberAt)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example (host previous erase domain observedPoint state)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive.Example (inheritedBody)
open SignatureKaposiKovacsDisplayedOpenedCodeJExample (boundInput identityBody openedReaders scoped_bound_code_j lower_available)
open SignatureKaposiKovacsDisplayedOpenedCodeBetaNative
  (methodSource methodReading reflectedMethod method_at_checked_motive constant_call_code constant_code_j_lifts inner_default_read)
open SignatureKaposiKovacsDisplayedCodeJNativeSpecialization
  (innerBody innerMethod reflexiveInput universeRead readingValue read_j_call displayedValue displayedValue_reads)
open SignatureKaposiKovacsDisplayedCodeJDisplaySpecialization (actual_displayed_specialization)
open SignatureKaposiKovacsDisplayedCodeJPathSpecialization (inherited_native_name)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive
  (openedScope openedErase Checked PathInput readJ atReflexivity methodCode method_code_evaluates erase_reflexive)
open SignatureKaposiKovacsDisplayedVaryingJ (binder displayedPointed promoteWitness)
open SignatureKaposiKovacsDisplayedCodeMotiveScope (motiveParameter opening_square boundEndpointCode)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode ScopeWeakening)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember identity memberIdentityChecked memberInPrefix memberInPrefix_parameter weakened_predicate_at)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open SignatureKaposiKovacsDisplayedDerivedJ (realizedMember_universal)
open SignatureKaposiKovacsDisplayedRecursiveArgument (tryLiftAt try_lift_payload)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead)
open SignatureKaposiKovacsDisplayedScopedEvaluation (readCode readCode_variable readCode_memberIdentity)

noncomputable section

private abbrev liftedScope := openedScope domain
private abbrev liftedErase := openedErase domain
private abbrev earlier := motiveParameter domain
private abbrev currentBinder := binder domain
private abbrev restriction := currentBinder.refl
private abbrev reflected := (displayedPointed domain).reflexivity

private abbrev nestedSource := SignatureKaposiKovacsDisplayedOpenedCodeJExample.written
private abbrev baseSource := SignatureKaposiKovacsDisplayedGeneralCodeMotive.Example.written

private structure ComparedInner where
  nested : Reading host liftedErase nestedSource
  base : Reading host erase baseSource
  nestedAt : readJ inheritedBody innerBody innerMethod (boundEndpointCode domain) boundInput = some nested
  baseAt : readJ domain inheritedBody observedPoint domain reflexiveInput = some base
  ordinary : restriction.thenMap (readingValue nested) = readingValue base
  shown : reflected.thenMap nested.displayedValue = base.displayedValue

private def compared : ComparedInner := Classical.choice (by
  obtain ⟨nested, base, nestedAt, baseAt, ordinary, shown, _, _⟩ := actual_displayed_specialization
  exact ⟨⟨nested, base, nestedAt, baseAt, ordinary, shown⟩⟩)

private theorem same_reflected : compared.base = reflectedMethod.inner :=
  Option.some.inj ((inner_default_read compared.baseAt).symm.trans reflectedMethod.innerRead)

private abbrev oldPoint := reflectedMethod.lift

private theorem old_point_reads : tryLiftAt domain compared.base = some oldPoint := by
  rw [same_reflected]
  exact reflectedMethod.lifted

private theorem inner_name : innerBody.code.name = (binder inheritedBody).forget.thenMap inheritedBody.code.name :=
  (Classical.choose_spec
    ((ScopeWeakening.motive liftedScope (binder inheritedBody)).variable_code inheritedBody.checked)).2

private theorem opened_point_exists :
    ∃ point, tryLiftAt inheritedBody compared.nested = some point := by
  obtain ⟨selected, call, _, value⟩ :=
    read_j_call inheritedBody innerBody innerMethod (boundEndpointCode domain) boundInput compared.nestedAt
  rw [value]
  exact constant_code_j_lifts inheritedBody call (constant_call_code inheritedBody call inner_name) rfl

private def openedPoint := Classical.choose opened_point_exists

private theorem opened_point_reads : tryLiftAt inheritedBody compared.nested = some openedPoint :=
  Classical.choose_spec opened_point_exists

/-- The selected outer identity uses the very inner result whose
ordinary and displayed values specialize along the reflexive map. -/
def identityMotive : CheckedCode host liftedErase identityBody :=
  memberIdentityChecked inheritedBody openedPoint openedPoint

theorem identity_motive_reads (depth : Nat) :
    readCode (depth+1) openedReaders identityBody = some identityMotive := by
  have nested := scoped_bound_code_j depth compared.nestedAt
  exact readCode_memberIdentity openedReaders (depth+1) (readCode_variable openedReaders (depth+1) 3 lower_available)
    nested nested opened_point_reads opened_point_reads

private abbrev oldIdentity := identity domain oldPoint oldPoint
private abbrev openIdentity := identity inheritedBody openedPoint openedPoint

private abbrev universalMember {X : Context.{0}} {code : Map X russellUniverse.{0}} (value : MemberAt code) :=
  value.term.name.thenMap (universeRead code)

private theorem cast_member {X : Context.{0}} {first next : Map X russellUniverse.{0}}
    (same : first = next) (value : MemberAt first) :
    universalMember (show MemberAt next from same ▸ value) = universalMember value := by
  cases same
  rfl

private theorem lifted_value {H : Host.{0}} {scope : Scope.{0}} {P : Context.{0}} {over : Map P scope.total}
    {type source motive method endpoint proof : RawTerm} (annotation : CheckedCode H over type)
    (reading : Reading H over (.codeJ source motive method endpoint proof))
    (point : LiftedMember over annotation.code annotation.witness H (.codeJ source motive method endpoint proof)) :
    universalMember point.member = readingValue reading := by
  have converted := point.reads
  unfold Host.atMember at converted
  rw [reading.checked, Option.bind_some, reading.erases] at converted
  obtain ⟨permitted, same⟩ := (H.identity.member_eq_some _ _).mp converted
  exact (congrArg universalMember same).trans (cast_member (H.identity.sound permitted) reading.ordinaryMember)

private theorem opened_endpoint_specializes :
    restriction.thenMap (universalMember openedPoint.member) = universalMember oldPoint.member :=
  (congrArg restriction.thenMap (lifted_value inheritedBody compared.nested openedPoint)).trans
    (compared.ordinary.trans (lifted_value domain compared.base oldPoint).symm)

private theorem open_identity_native_type : (openIdentity.substitute restriction).type = oldIdentity.type :=
  (congrArg restriction.thenMap inherited_native_name).trans
    (Map.equal_of_apply_eq fun entry => congrArg domain.code.name.apply (currentBinder.refl_over entry))

private theorem specialized_identity : openIdentity.substitute restriction = oldIdentity := by
  apply MemberIdentity.eq_of_endpoints open_identity_native_type
  · exact (openIdentity.substitute_endpoint restriction false).trans opened_endpoint_specializes
  · exact (openIdentity.substitute_endpoint restriction true).trans opened_endpoint_specializes

private theorem identity_motive_specializes :
    restriction.thenMap identityMotive.code.name = oldIdentity.code :=
  (openIdentity.substitute_code restriction).symm.trans (congrArg MemberIdentity.code specialized_identity)

private theorem native_exists :
    Nonempty (BasedRead host previous currentBinder identityBody methodSource) := by
  let value := SignatureSurface.Synthesized.member methodReading.ordinaryCode methodReading.ordinaryMember
  have fits : SignatureSurface.Binding.MethodPremise host.identity currentBinder identityMotive.code value :=
    method_at_checked_motive identityMotive
  obtain ⟨⟨data, inferred, converted⟩, prepared⟩ :=
    (SignatureSurface.Binding.motive_succeeds host.identity currentBinder identityMotive.code value).mpr fits
  exact ⟨⟨identityMotive.code, identityMotive.checked, value,
    Option.bind_eq_some_iff.mpr ⟨_, methodReading.checked, methodReading.erases⟩, data, inferred, converted, prepared⟩⟩

private def nativeReading := Classical.choice native_exists

open SignatureKaposiKovacsDisplayedSmallIdentity
  (codeInPrefix decodedProof relativeProof relativeLine relativeEnds relativePredicate relativeAmbient readRelativeMember
    relative_ambient_map ambient_member_exact relative_named_predicate
    checked_predicate_apply smallIdentityFamily relative_proof_cube selected_relative_site selected_relative_endpoint)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureKaposiKovacsDisplayedProofMotive (originalRead)
open BoundSides (CubeSub)

private abbrev weakening := ScopeWeakening.motive previous currentBinder
private abbrev oldProofCode := codeInPrefix domain oldPoint oldPoint
private abbrev openedProofCode := codeInPrefix inheritedBody openedPoint openedPoint
private abbrev oldProof := decodedProof domain oldPoint oldPoint
private abbrev openedProof := decodedProof inheritedBody openedPoint openedPoint

private theorem method_universal_fits : methodReading.universal.thenMap Russell.decoded.projection = oldProofCode := by
  refine (congrArg (fun map => map.thenMap Russell.decoded.projection) methodReading.universal_reads).trans ?_
  apply Map.equal_of_apply_eq
  intro d entry
  exact congrArg methodReading.code.name.apply (methodReading.atChange (erase.apply entry))

private theorem opened_universal_fits : methodReading.universal.thenMap Russell.decoded.projection =
    reflected.thenMap openedProofCode :=
  method_universal_fits.trans
    ((congrArg erase.thenMap identity_motive_specializes.symm).trans
      (congrArg (fun map => map.thenMap openIdentity.code) (erase_reflexive domain)).symm)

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

private abbrev selectedOld := selectProof oldProofCode (Map.identityMap _) methodReading.universal method_universal_fits
private abbrev selectedNext := selectProof openedProofCode reflected methodReading.universal opened_universal_fits

private theorem selected_old_at : selectedOld.thenMap oldProof.family.projection = Map.identityMap _ :=
  select_proof_at oldProofCode (Map.identityMap _) methodReading.universal method_universal_fits

private theorem selected_next_at : selectedNext.thenMap openedProof.family.projection = reflected :=
  select_proof_at openedProofCode reflected methodReading.universal opened_universal_fits

private theorem selected_old_reads : selectedOld.thenMap (originalRead oldProofCode) = methodReading.universal :=
  select_proof_reads oldProofCode (Map.identityMap _) methodReading.universal method_universal_fits

private theorem selected_next_reads : selectedNext.thenMap (originalRead openedProofCode) = methodReading.universal :=
  select_proof_reads openedProofCode reflected methodReading.universal opened_universal_fits

private abbrev oldNativeProof :=
  selectedOld.thenMap (SignatureLexical.decodedMap erase oldIdentity.code).value

private abbrev nextNativeProof :=
  selectedNext.thenMap (SignatureLexical.decodedMap liftedErase openIdentity.code).value

private abbrev specializeProof := openIdentity.namedProofProjection currentBinder.refl oldIdentity specialized_identity
private abbrev specializeAmbient := openIdentity.namedAmbientProjection currentBinder.refl oldIdentity specialized_identity

set_option maxHeartbeats 1600000 in
private theorem specialized_proof_value : nextNativeProof = oldNativeProof.thenMap specializeProof.value := by
  have oldRead : oldNativeProof.thenMap (originalRead oldIdentity.code) = methodReading.universal :=
    (congrArg selectedOld.thenMap (realizedMember_universal erase oldIdentity.code)).trans selected_old_reads
  have nextRead : nextNativeProof.thenMap (originalRead openIdentity.code) = methodReading.universal :=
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
          (congrArg (fun map => map.apply entry) (erase_reflexive domain)))
    exact nextAt.trans ((specializeProof.over (oldNativeProof.apply entry)).trans (congrArg currentBinder.refl.apply oldAt)).symm
  · exact (congrArg (fun map => map.apply entry) nextRead).trans
      ((congrArg (fun map => map.apply (oldNativeProof.apply entry)) proofRead).trans
        (congrArg (fun map => map.apply entry) oldRead)).symm

private abbrev originalSelectedLine := selectedOld.thenMap (relativeProof domain oldPoint oldPoint)
private abbrev openedSelectedLine := selectedNext.thenMap (relativeProof inheritedBody openedPoint openedPoint)

private theorem ambient_names :
    earlier.thenMap (erase.thenMap domain.code.name) = liftedErase.thenMap inheritedBody.code.name :=
  (congrArg (fun map => map.thenMap domain.code.name) (opening_square domain)).trans
    (congrArg liftedErase.thenMap inherited_native_name.symm)

private abbrev toOriginalAmbient := relative_ambient_map erase liftedErase domain.code inheritedBody.code earlier ambient_names

set_option maxHeartbeats 1200000 in
/-- Projecting the actual selected opened proof cube at reflexivity
recovers every coordinate of the old selected native proof. -/
theorem selected_identity_cube {d : Nat} (entry : state.compiled.display.total.context.At d) :
    toOriginalAmbient.value.apply ((openedSelectedLine.apply entry).2.value) = (originalSelectedLine.apply entry).2.value := by
  apply SignatureKaposiKovacsDisplayedSmallIdentity.relative_member_ext erase domain.code
  · have first := selected_relative_site inheritedBody openedPoint openedPoint
      selectedNext reflected selected_next_at entry
    have next := selected_relative_site domain oldPoint oldPoint selectedOld (Map.identityMap _) selected_old_at entry
    exact (toOriginalAmbient.over _).trans ((congrArg earlier.apply first).trans next.symm)
  · have openRead := relative_proof_cube inheritedBody openedPoint openedPoint (selectedNext.apply entry)
    have oldRead := relative_proof_cube domain oldPoint oldPoint (selectedOld.apply entry)
    have specializes := openIdentity.named_proof_projection_cube currentBinder.refl oldIdentity
      specialized_identity (oldNativeProof.apply entry)
    have member := congrArg (fun map => (openIdentity.proofDecode.apply (map.apply entry)).2.value) specialized_proof_value
    have full := member.trans specializes
    have names := openIdentity.named_ambient_projection_read currentBinder.refl oldIdentity specialized_identity
    let oldValue := (oldIdentity.proofDecode.apply (oldNativeProof.apply entry)).2.value
    let fresh : (relativeAmbient (scope := liftedScope) liftedErase inheritedBody.code).family.total.At (d + 1) :=
      (openedSelectedLine.apply entry).2.value
    have equalReads := ambient_member_exact (scope := previous) (next := liftedScope)
      erase liftedErase domain.code inheritedBody.code earlier ambient_names
    exact (congrArg (fun map => map.apply fresh) equalReads).trans
      ((congrArg (originalRead inheritedBody.code.name).apply openRead).trans
        ((congrArg (originalRead inheritedBody.code.name).apply full).trans
          ((congrArg (fun map => map.apply oldValue) names).trans
            (congrArg (originalRead domain.code.name).apply oldRead).symm)))

open SignatureKaposiKovacsDisplayedRecursiveArgument (try_lift_payload)
open SignatureKaposiKovacsDisplayedProofMotive (original_member_in_prefix)
open SignatureKaposiKovacsDisplayedPathOverChange (ambientMap selected_equal)
open SignatureKaposiKovacsDisplayedRules (overLine)

private abbrev oldPredicate := relativePredicate erase domain.code domain.witness
private abbrev openPredicate := relativePredicate liftedErase inheritedBody.code inheritedBody.witness

private theorem predicate_ambient_change : oldPredicate.reindex toOriginalAmbient.value = openPredicate :=
  relative_named_predicate (scope := previous) (next := liftedScope) erase liftedErase domain.code inheritedBody.code earlier ambient_names
    domain.witness inheritedBody.witness
    (weakened_predicate_at domain weakening earlier (opening_square domain) (Map.identityMap _)).symm

private abbrev predicateProjection := ambientMap oldPredicate openPredicate toOriginalAmbient.value predicate_ambient_change

private theorem selected_endpoint_member :
    (reflected.thenMap (memberInPrefix liftedErase inheritedBody.code openedPoint.member)).thenMap
        (readRelativeMember liftedErase inheritedBody.code) =
      (memberInPrefix erase domain.code oldPoint.member).thenMap (readRelativeMember erase domain.code) := by
  exact (congrArg reflected.thenMap (original_member_in_prefix liftedErase openedPoint.member)).trans
    ((congrArg (fun map => map.thenMap (universalMember openedPoint.member)) (erase_reflexive domain)).trans
      ((congrArg erase.thenMap opened_endpoint_specializes).trans (original_member_in_prefix erase oldPoint.member).symm))

private theorem selected_endpoint_base {d : Nat} (entry : state.compiled.display.total.context.At d) :
    toOriginalAmbient.value.apply ((memberInPrefix liftedErase inheritedBody.code openedPoint.member).apply (reflected.apply entry)) =
      (memberInPrefix erase domain.code oldPoint.member).apply entry := by
  let projected := (memberInPrefix liftedErase inheritedBody.code openedPoint.member).apply (reflected.apply entry)
  apply SignatureKaposiKovacsDisplayedSmallIdentity.relative_member_ext erase domain.code
  · exact (toOriginalAmbient.over projected).trans
      ((congrArg earlier.apply (memberInPrefix_parameter liftedErase inheritedBody.code openedPoint.member (reflected.apply entry))).trans
        (memberInPrefix_parameter erase domain.code oldPoint.member entry).symm)
  · exact (congrArg (fun map : Map (relativeAmbient (scope := liftedScope) liftedErase inheritedBody.code).family.total Russell.decoded.{0}.total => map.apply projected)
      (ambient_member_exact (scope := previous) (next := liftedScope) erase liftedErase domain.code inheritedBody.code earlier ambient_names)).trans
      (congrArg (fun map => map.apply entry) selected_endpoint_member)

private theorem second_heq {A : Type 1} {F : A → Type} {left right : Sigma F} (same : left = right) :
    HEq left.2 right.2 := by
  cases same
  rfl

private theorem payload_read {H : Host.{0}} {scope : Scope.{0}} {P : Context.{0}}
    {over : Map P scope.total} {source : RawTerm}
    (reading : Reading H over source) {d : Nat} (entry : P.At d) :
    HEq (reading.displayedValue.apply entry).2 (reading.displayed.apply entry).2 := by
  have atPoint := congrArg (fun map => map.apply entry) (displayedValue_reads reading)
  exact (second_heq atPoint).trans HEq.rfl

private theorem selected_endpoint_payload {d : Nat} (entry : state.compiled.display.total.context.At d) :
    HEq (openedPoint.lift.apply (reflected.apply entry)).2 (oldPoint.lift.apply entry).2 :=
  (try_lift_payload compared.nested inheritedBody opened_point_reads (reflected.apply entry)).trans
    ((payload_read compared.nested (reflected.apply entry)).symm.trans
      ((second_heq (congrArg (fun map => map.apply entry) compared.shown)).trans
        ((payload_read compared.base entry).trans
          (try_lift_payload compared.base domain old_point_reads entry).symm)))

set_option maxHeartbeats 1400000 in
/-- Both lifted endpoints of the opened identity specialize to the
actual original lift with its displayed fibre value. -/
theorem selected_displayed_endpoint {d : Nat} (entry : state.compiled.display.total.context.At d) :
    predicateProjection.value.apply (openedPoint.lift.apply (reflected.apply entry)) = oldPoint.lift.apply entry := by
  let value := openedPoint.lift.apply (reflected.apply entry)
  have over := (predicateProjection.over value).trans
    ((congrArg toOriginalAmbient.value.apply (congrArg (fun map => map.apply (reflected.apply entry)) openedPoint.projects)).trans
      ((selected_endpoint_base entry).trans (congrArg (fun map => map.apply entry) oldPoint.projects).symm))
  have fibre := oldPredicate.family.realizedMap_value toOriginalAmbient.value (congrArg Fibrant.family predicate_ambient_change) value
  exact Sigma.ext over (fibre.trans (selected_endpoint_payload entry))

private theorem original_line_parameter {d : Nat} (entry : state.compiled.display.total.context.At d) :
    (originalSelectedLine.apply entry).1 = entry :=
  congrArg (fun map => map.apply entry) selected_old_at

private theorem opened_line_parameter {d : Nat} (entry : state.compiled.display.total.context.At d) :
    (openedSelectedLine.apply entry).1 = reflected.apply entry :=
  congrArg (fun map => map.apply entry) selected_next_at

private theorem selected_identity_boundary {d : Nat} (entry : state.compiled.display.total.context.At d) (side : Bool) :
    predicateProjection.value.apply (((relativeEnds inheritedBody openedPoint openedPoint).lift side).apply
      (openedSelectedLine.apply entry).1) =
      ((relativeEnds domain oldPoint oldPoint).lift side).apply (originalSelectedLine.apply entry).1 := by
  cases side <;>
    exact (congrArg (fun parameter => predicateProjection.value.apply (openedPoint.lift.apply parameter)) (opened_line_parameter entry)).trans
      ((selected_displayed_endpoint entry).trans (congrArg oldPoint.lift.apply (original_line_parameter entry)).symm)

private abbrev originalSelectedFamily := (smallIdentityFamily domain oldPoint oldPoint).reindex selectedOld
private abbrev openedSelectedFamily := (smallIdentityFamily inheritedBody openedPoint openedPoint).reindex selectedNext

/-- The two predicates on the same selected proof have exactly the
same carrier and chosen composition after contextual pullback. -/
theorem selected_identity_families : originalSelectedFamily = openedSelectedFamily := by
  let old := SmallDisplayedPaths.fibrant oldPredicate
    (overLine (relativeLine domain oldPoint oldPoint) oldPredicate (relativeEnds domain oldPoint oldPoint))
  let new := SmallDisplayedPaths.fibrant openPredicate
    (overLine (relativeLine inheritedBody openedPoint openedPoint) openPredicate
      (relativeEnds inheritedBody openedPoint openedPoint))
  have shape := selected_equal (relativeLine domain oldPoint oldPoint) (relativeLine inheritedBody openedPoint openedPoint)
    oldPredicate openPredicate (relativeEnds domain oldPoint oldPoint) (relativeEnds inheritedBody openedPoint openedPoint)
    toOriginalAmbient.value predicate_ambient_change originalSelectedLine openedSelectedLine
    selected_identity_cube selected_identity_boundary
  exact (old.reindex_compose (relativeProof domain oldPoint oldPoint) selectedOld).trans
    (shape.trans (new.reindex_compose (relativeProof inheritedBody openedPoint openedPoint) selectedNext).symm)

open SignatureKaposiKovacsDisplayedVaryingJ (evaluateUniversal_promote)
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
    methodReading.displayedCode = originalSelectedFamily.classify :=
  selected_method_code domain oldPoint methodReading (reflexive_predicate domain oldPoint)
    method_universal_fits selectedOld selected_old_at selected_old_reads

private theorem opened_body_evaluation :
    methodCode domain identityMotive nativeReading = openedSelectedFamily.classify := by
  have computed := method_code_evaluates domain identityMotive methodReading nativeReading
  have restored := evaluateUniversal_promote identityMotive.witness reflected methodReading.universal opened_universal_fits
  have proofRead := checked_predicate_apply inheritedBody openedPoint openedPoint reflected selectedNext selected_next_at
  have preserved := predicate_agreement identityMotive.witness identityMotive.witness reflected reflected
    methodReading.universal (selectedNext.thenMap (originalRead openedProofCode)) rfl selected_next_reads.symm
      opened_universal_fits (congrArg (fun map => map.thenMap openedProofCode) selected_next_at)
  exact computed.trans (restored.trans (preserved.trans (proofRead.trans
    (StrictSmallDisplayedPaths.classify_change _ selectedNext).symm)))

/-- The real reflexivity method has the exact display required by
the varying identity motive, evaluated on its actual native proof. -/
theorem identity_method_compatible :
    methodReading.displayedCode = methodCode domain identityMotive nativeReading :=
  old_body_evaluation.trans ((congrArg Fibrant.classify selected_identity_families).trans opened_body_evaluation.symm)

open SignatureKaposiKovacsDisplayedOpenedCodeBetaReplay
  (outerBody outer_body_reads written history_outer_beta history_outer_beta_native)

private theorem matches_replayed_motive : identityMotive = outerBody :=
  Option.some.inj ((identity_motive_reads 0).symm.trans (outer_body_reads 0))

/-- The actual native and displayed reflexivity method check against
the code-level motive read by the default history. -/
def selectedOuterBeta : Checked domain outerBody methodReading :=
  matches_replayed_motive ▸
    (show Checked domain identityMotive methodReading from ⟨nativeReading, identity_method_compatible⟩)

theorem opened_code_beta_reads :
    state.accepted.memberExpression written = some selectedOuterBeta.beta :=
  history_outer_beta selectedOuterBeta

theorem opened_code_beta_native :
    RawTerm.elaborate host previous written = some selectedOuterBeta.beta.lexical :=
  history_outer_beta_native selectedOuterBeta

/-- The encoded result has both signed faces of the actual outer
computation line. -/
theorem opened_code_beta_faces {d : Nat}
    (entry : state.compiled.display.total.context.At d) (side : Bool) :
    selectedOuterBeta.displayed.family.family.total.restrict
      ((selectedOuterBeta.betaFrame.encoded.apply entry).2.value) (CubeSub.close side) =
      (selectedOuterBeta.displayed.totalMotive.betaLine.endpoint side).apply entry :=
  selectedOuterBeta.beta_faces entry side

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedOpenedCodeBeta
