import CubicalSignatureKaposiKovacsDisplayedOpenedMemberBetaReplay
import CubicalSignatureKaposiKovacsDisplayedMemberJDisplaySpecialization
import CubicalSignatureKaposiKovacsDisplayedNativeMemberBetaCube
import CubicalSignatureKaposiKovacsDisplayedOpenedMemberBetaSelection

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedOpenedMemberBeta

open SignatureIdentityCompiler (Context MemberIdentity)
open SignatureSurface (MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example
  (host previous erase domain state observedPoint call betaFrame betaNative displayed_member_lifts)
open SignatureKaposiKovacsDisplayedGeneralMotiveIdentityExample
  (chosenPoint domainInMotive openedPoint opened_point_reads opened_domain_name opened_endpoint_specializes)
open SignatureKaposiKovacsDisplayedNestedMemberMotiveExample
  (innerStart nestedCall nestedResult nested_result_exists computedMotive)
open SignatureKaposiKovacsDisplayedMemberJNativeSpecialization
  (actualBody actualMethod actualOuterMotive native_identity_method_compatibility nativeBetaIdentity native_beta_code
    memberRead member_lift_reads beta_type_at_reflexivity old_beta_lower old_beta_upper reflexive_kernel_read outerBetaSource)
open SignatureKaposiKovacsDisplayedProofMotive (opened eraseOpening parameter opening_square erase_reflexivity originalRead endpointReading)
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

open SignatureKaposiKovacsDisplayedOpenedMemberBetaSelection
  (reflected oldCall oldNative oldResult old_result_reads nested_result_reads oldIdentity original_identity
    oldMember selectedOld selected_old_native selected_old_at selectedNext selected_next_at oldSelected newSelected
    oldPredicate openPredicate toOriginal ambient_family predicateProjection openedSelectedFamily
    selected_identity_cube opened_body_evaluation)

open SignatureKaposiKovacsDisplayedMemberJNativeSpecialization
  (readBetaAtIdentity actual_beta_identity_universal_cube)
open SignatureKaposiKovacsDisplayedPathOverChange (ambientMap equal)
open SignatureKaposiKovacsDisplayedOpenedMemberBetaReplay (history_outer_beta history_outer_beta_native)
open SignatureKaposiKovacsDisplayedBetaReading (Frame localMember)
open SignatureKaposiKovacsDisplayedGeneralMotive (Checked methodCode)

private abbrev selectedBeta := selectedBetaLine domain chosenPoint domain chosenPoint oldNative
private abbrev oldFrame := betaFrame chosenPoint
private abbrev oldCanonical :=
  (overLine (relativeLine domain oldResult chosenPoint) oldPredicate
    (relativeEnds domain oldResult chosenPoint)).precompose oldSelected
private abbrev newCanonical :=
  (overLine (relativeLine domainInMotive nestedResult openedPoint) openPredicate
    (relativeEnds domainInMotive nestedResult openedPoint)).precompose newSelected

private theorem old_member_is_selected_beta :
    oldMember = readBetaAtIdentity oldNative.reading.data oldIdentity original_identity.symm (betaNative chosenPoint).member :=
  rfl

set_option maxHeartbeats 1700000 in
private theorem beta_cube_to_original {d : Nat} (entry : state.compiled.display.total.context.At d) :
    (jointChart domain chosenPoint domain chosenPoint oldNative).apply (selectedBeta.line entry) =
      oldCanonical.line entry := by
  apply relative_member_ext erase domain.code
  · exact (selected_beta_base domain chosenPoint domain chosenPoint oldNative entry).trans
      (selected_relative_site domain oldResult chosenPoint selectedOld.term.name (Map.identityMap _) selected_old_at entry).symm
  · have selected := relative_proof_cube domain oldResult chosenPoint (selectedOld.term.name.apply entry)
    have method := congrArg (fun map => (oldIdentity.proofDecode.apply (map.apply entry)).2.value) selected_old_native
    have beta := actual_beta_identity_universal_cube oldResult (erase.apply entry)
    let read (proof : MemberAt oldIdentity.code) :=
      (originalRead domain.code.name).apply (oldIdentity.proofDecode.apply (proof.term.name.apply
        (erase.apply entry))).2.value
    have native := (congrArg read old_member_is_selected_beta).trans beta
    exact (selected_beta_reads domain chosenPoint domain chosenPoint oldNative entry).trans
      ((congrArg (originalRead domain.code.name).apply (selected.trans method)).trans native).symm

private theorem fibre_eq_of_sigma_eq {A : Type 1} {F : A → Type} {before after : Sigma F}
    (same : before = after) : HEq before.2 after.2 := by cases same; rfl

/-- Once the ordinary cube is known, the endpoint needs only the
retained displayed payload. Its base follows by signed restriction. -/
private theorem displayed_endpoint_of_cube {A B E : Context.{0}}
    (old : Fibrant.{1,0} A) (next : Fibrant.{1,0} B) (change : Map B A)
    (chosen : old.reindex change = next)
    (first : PathLine E old.family.projection) (second : PathLine E next.family.projection)
    {d : Nat} (entry : E.At d) (side : Bool)
    (cube : change.apply (second.line entry) = first.line entry)
    (payload : HEq ((second.endpoint side).apply entry).2 ((first.endpoint side).apply entry).2) :
    (ambientMap old next change chosen).value.apply ((second.endpoint side).apply entry) =
      (first.endpoint side).apply entry := by
  let endpoint := (second.endpoint side).apply entry
  let comparison := ambientMap old next change chosen
  have base := (comparison.over endpoint).trans
    ((congrArg change.apply (second.endpoint_at side entry)).trans
      ((change.natural (second.line entry) (CubeSub.close side)).symm.trans
        ((congrArg (fun value => A.restrict value (CubeSub.close side)) cube).trans (first.endpoint_at side entry).symm)))
  exact Sigma.ext base ((old.family.realizedMap_value change (congrArg Fibrant.family chosen) endpoint).trans payload)

private theorem old_endpoint_lower {d : Nat} (entry : state.compiled.display.total.context.At d) :
    (oldCanonical.endpoint false).apply entry = oldResult.lift.apply entry :=
  congrArg (fun map => map.apply entry)
    (selected_relative_endpoint domain oldResult chosenPoint selectedOld.term.name (Map.identityMap _) selected_old_at false)

private theorem old_endpoint_upper {d : Nat} (entry : state.compiled.display.total.context.At d) :
    (oldCanonical.endpoint true).apply entry = chosenPoint.lift.apply entry :=
  congrArg (fun map => map.apply entry)
    (selected_relative_endpoint domain oldResult chosenPoint selectedOld.term.name (Map.identityMap _) selected_old_at true)

set_option maxHeartbeats 1300000 in
private theorem beta_end_to_original {d : Nat} (entry : state.compiled.display.total.context.At d) (side : Bool) :
    (jointDisplayedChart domain chosenPoint domain chosenPoint oldNative).value.apply ((selectedBeta.endpoint side).apply entry) =
      (oldCanonical.endpoint side).apply entry := by
  refine displayed_endpoint_of_cube oldPredicate (motivePredicate domain chosenPoint domain chosenPoint oldNative)
    (jointChart domain chosenPoint domain chosenPoint oldNative)
    (joint_chart_family domain chosenPoint domain chosenPoint oldNative) oldCanonical selectedBeta entry side
    (beta_cube_to_original entry) ?_
  cases side
  · exact (selected_beta_lower_payload domain chosenPoint domain chosenPoint entry oldCall rfl old_result_reads).trans
      (fibre_eq_of_sigma_eq (old_endpoint_lower entry)).symm
  · exact (selected_beta_upper_payload domain chosenPoint domain chosenPoint oldNative entry).trans
      (fibre_eq_of_sigma_eq (old_endpoint_upper entry)).symm

private abbrev originalSelectedFamily := SmallDisplayedPaths.fibrant oldPredicate oldCanonical

/-- The actual written inner beta displays the original compact path
family at its full computation proof. -/
theorem actual_method_family : actualMethod.displayedCode = originalSelectedFamily.classify := by
  let selected := (localMember (betaNative chosenPoint) erase).term.name
  have oldRead : actualMethod.displayedCode = selected.thenMap oldFrame.compact.classify := by
    change (oldFrame.shown.thenMap oldFrame.domain.family.projection).thenMap oldFrame.domain.codeAt = _
    rw [oldFrame.shown_projects, oldFrame.code_classifies]
    rfl
  have first := StrictSmallDisplayedPaths.precompose_fibrant oldFrame.motive oldFrame.line selected
  have second := equal oldPredicate oldFrame.motive (jointChart domain chosenPoint domain chosenPoint oldNative)
    (joint_chart_family domain chosenPoint domain chosenPoint oldNative)
    oldCanonical selectedBeta beta_cube_to_original beta_end_to_original
  exact oldRead.trans ((StrictSmallDisplayedPaths.classify_change oldFrame.compact selected).symm.trans
    (congrArg Fibrant.classify (first.trans second.symm)))

private theorem payload_read {H : Host.{0}} {scope : Scope.{0}} {P : Context.{0}} {over : Map P scope.total}
    {source : RawTerm} (reading : Reading H over source) {d : Nat} (entry : P.At d) :
    HEq (reading.displayedValue.apply entry).2 (reading.displayed.apply entry).2 := by
  exact (fibre_eq_of_sigma_eq (congrArg (fun map => map.apply entry) (displayedValue_reads reading))).trans HEq.rfl

private theorem opened_lower_payload
    (shows : reflected.thenMap nestedCall.reading.displayedValue = oldCall.reading.displayedValue)
    {d : Nat} (entry : state.compiled.display.total.context.At d) :
    HEq (nestedResult.lift.apply (reflected.apply entry)).2 (oldResult.lift.apply entry).2 :=
  (try_lift_payload nestedCall.reading domainInMotive nested_result_reads (reflected.apply entry)).trans
    ((payload_read nestedCall.reading (reflected.apply entry)).symm.trans
      ((fibre_eq_of_sigma_eq (congrArg (fun map => map.apply entry) shows)).trans
        ((payload_read oldCall.reading entry).trans (try_lift_payload oldCall.reading domain old_result_reads entry).symm)))

private theorem opened_upper_payload {d : Nat} (entry : state.compiled.display.total.context.At d) :
    HEq (openedPoint.lift.apply (reflected.apply entry)).2 (chosenPoint.lift.apply entry).2 :=
  (try_lift_payload (endpointReading domain chosenPoint) domainInMotive opened_point_reads
    (reflected.apply entry)).trans
    (fibre_eq_of_sigma_eq (restrict_weaken_close (displayedPointed domain chosenPoint).total
      (chosenPoint.lift.apply entry) true))

private theorem new_endpoint_lower {d : Nat} (entry : state.compiled.display.total.context.At d) :
    (newCanonical.endpoint false).apply entry = nestedResult.lift.apply (reflected.apply entry) :=
  congrArg (fun map => map.apply entry)
    (selected_relative_endpoint domainInMotive nestedResult openedPoint selectedNext reflected selected_next_at false)

private theorem new_endpoint_upper {d : Nat} (entry : state.compiled.display.total.context.At d) :
    (newCanonical.endpoint true).apply entry = openedPoint.lift.apply (reflected.apply entry) :=
  congrArg (fun map => map.apply entry)
    (selected_relative_endpoint domainInMotive nestedResult openedPoint selectedNext reflected selected_next_at true)

set_option maxHeartbeats 1300000 in
private theorem opened_end_to_original
    (shows : reflected.thenMap nestedCall.reading.displayedValue = oldCall.reading.displayedValue)
    {d : Nat} (entry : state.compiled.display.total.context.At d) (side : Bool) :
    predicateProjection.value.apply ((newCanonical.endpoint side).apply entry) =
      (oldCanonical.endpoint side).apply entry := by
  refine displayed_endpoint_of_cube oldPredicate openPredicate toOriginal.value ambient_family
    oldCanonical newCanonical entry side (selected_identity_cube entry) ?_
  cases side
  · exact (fibre_eq_of_sigma_eq (new_endpoint_lower entry)).trans
      ((opened_lower_payload shows entry).trans (fibre_eq_of_sigma_eq (old_endpoint_lower entry)).symm)
  · exact (fibre_eq_of_sigma_eq (new_endpoint_upper entry)).trans
      ((opened_upper_payload entry).trans (fibre_eq_of_sigma_eq (old_endpoint_upper entry)).symm)

/-- Strict family comparison at the actual whole native proof.
The lower endpoint is the selected displayed nested elimination. -/
theorem identity_method_compatible
    (shows : reflected.thenMap nestedCall.reading.displayedValue = oldCall.reading.displayedValue) :
    actualMethod.displayedCode = methodCode domain chosenPoint actualBody actualOuterMotive := by
  let compiled := SmallDisplayedPaths.fibrant openPredicate
    (overLine (relativeLine domainInMotive nestedResult openedPoint) openPredicate
      (relativeEnds domainInMotive nestedResult openedPoint))
  have related := equal oldPredicate openPredicate toOriginal.value ambient_family oldCanonical newCanonical
    selected_identity_cube (opened_end_to_original shows)
  have recheck := (compiled.reindex_compose (relativeProof domainInMotive nestedResult openedPoint) selectedNext).trans
      (StrictSmallDisplayedPaths.precompose_fibrant _ _ newSelected)
  exact actual_method_family.trans ((congrArg Fibrant.classify (related.trans recheck.symm)).trans opened_body_evaluation.symm)

section Readback

variable (shows : reflected.thenMap nestedCall.reading.displayedValue = oldCall.reading.displayedValue)

def checkedOuterBeta : Checked domain chosenPoint actualBody actualMethod :=
  ⟨actualOuterMotive, identity_method_compatible shows⟩

theorem opened_member_beta_reads :
    state.accepted.memberExpression outerBetaSource = some (checkedOuterBeta shows).beta :=
  history_outer_beta (checkedOuterBeta shows)

theorem opened_member_beta_native :
    RawTerm.elaborate host previous outerBetaSource = some (checkedOuterBeta shows).beta.lexical :=
  history_outer_beta_native (checkedOuterBeta shows)

/-- Both signed faces are those of the checked displayed computation. -/
theorem opened_member_beta_faces {d : Nat}
    (entry : state.compiled.display.total.context.At d) (side : Bool) :
    (checkedOuterBeta shows).displayed.family.family.total.restrict
      (((checkedOuterBeta shows).betaFrame.encoded.apply entry).2.value) (CubeSub.close side) =
      ((checkedOuterBeta shows).displayed.totalMotive.betaLine.endpoint side).apply entry :=
  (checkedOuterBeta shows).beta_faces entry side

end Readback

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedOpenedMemberBeta
