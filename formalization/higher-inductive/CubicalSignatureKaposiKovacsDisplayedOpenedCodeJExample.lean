import CubicalSignatureKaposiKovacsDisplayedGeneralCodeMotiveJExample
import CubicalSignatureKaposiKovacsDisplayedScopedEvaluation

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedOpenedCodeJExample

open SignatureKaposiKovacsDisplayedRecursiveJ.Example (host previous erase domain observedPoint point_lift_exists state initial start)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive.Example (inheritedBody)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive
  (openedScope openedErase Checked PathInput atReflexivity evaluation_fits at_reflexivity_predicate original_code
   shownCode methodCode method_native_read method_code_evaluates readJ read_j_replays read_j_checks)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode ScopeWeakening Locals CodeWitness)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open SignatureKaposiKovacsDisplayedRecursiveArgument
  (Source identityDomain identity_site_reads tryLiftAt run_lift_code_exact predicate_agreement)
open SignatureKaposiKovacsDisplayedSmallIdentity (memberInPrefix memberInPrefix_parameter memberIdentityChecked)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading CoreRead)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead)
open SignatureKaposiKovacsDisplayedVaryingJ
  (binder displayedPointed universalPredicates promoteWitness promotedPoint evaluateUniversal_promote evaluate_universal_agrees apply_universal_body)
open SignatureKaposiKovacsDisplayedCodeMotiveScope
  (motiveParameter opening_square opening openedCodes boundEndpointCode boundCodeProof bound_endpoint_promoted read_reflexive_path_variable)
open SignatureKaposiKovacsSyntax (RawTerm Host)
open SignatureLexicalTypeClosure (Value)

open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (fieldErase DisplayedFields)
open SignatureKaposiKovacsDisplayedUniverse (universeDisplay)
open SignatureKaposiKovacsDisplayedDerivedMember (canonicalStep compileField_expected)
open SignatureKaposiKovacsDisplayedCompilationTrace (FieldSuffix Trace)
open SignatureKaposiKovacsDisplayedLocalCompiler (noOtherCodes noCodeIdentities compileField)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsDisplayedOlderPositive (Point)
open SignatureLexicalTypeClosure (TypeForm)

open SignatureKaposiKovacsDisplayedCodeScopes (Environment)
open SignatureKaposiKovacsDisplayedRecursiveAtoms (Readback readCode)

open SignatureKaposiKovacsDisplayedScopedEvaluation
  (readCode_variable readMember_variable readCode_boundEndpoint readCodePath_boundCode readMember_codeJ_succ readCode_memberIdentity)

noncomputable section

private abbrev outerScope := openedScope domain
private abbrev outerErase := openedErase domain

private abbrev startCode := inheritedBody

private abbrev endpoint := boundEndpointCode domain

private def inheritedMethod : Reading host outerErase (.variable 2) :=
  observedPoint.weakenVariable (ScopeWeakening.motive previous (binder domain))
    (motiveParameter domain) (opening_square domain)

private def body : CheckedCode host (openedErase startCode) (.variable 5) :=
  startCode.weaken (ScopeWeakening.motive outerScope (binder startCode))
    (motiveParameter startCode) (opening_square startCode)

private theorem start_code_name :
    startCode.code.name = (binder domain).forget.thenMap domain.code.name :=
  (Classical.choose_spec ((ScopeWeakening.motive previous (binder domain)).variable_code domain.checked)).2

private theorem method_ordinary_name : inheritedMethod.ordinaryCode = startCode.code.name := by
  obtain ⟨lifted, _⟩ := point_lift_exists
  have read := lifted.reads
  unfold Host.atMember at read
  rw [observedPoint.checked, Option.bind_some, observedPoint.erases] at read
  have before : observedPoint.ordinaryCode = domain.code.name :=
    (host.identity.member_exists observedPoint.ordinaryMember).mp ⟨lifted.member, read⟩
  exact (congrArg (binder domain).forget.thenMap before).trans start_code_name.symm

private theorem body_name :
    body.code.name = (binder startCode).forget.thenMap startCode.code.name :=
  (Classical.choose_spec ((ScopeWeakening.motive outerScope (binder startCode)).variable_code startCode.checked)).2

private theorem specialized_name :
    (binder startCode).refl.thenMap body.code.name = startCode.code.name :=
  (congrArg (binder startCode).refl.thenMap body_name).trans
    (Map.equal_of_apply_eq fun entry => congrArg startCode.code.name.apply ((binder startCode).refl_over entry))

private theorem native_exists : Nonempty (BasedRead host outerScope (binder startCode) (.variable 5) (.variable 2)) := by
  let input := SignatureSurface.Synthesized.member inheritedMethod.ordinaryCode inheritedMethod.ordinaryMember
  have compatible : SignatureSurface.Binding.MethodPremise host.identity (binder startCode) body.code input :=
    method_ordinary_name.trans specialized_name.symm
  obtain ⟨⟨data, code, method⟩, prepared⟩ := (SignatureSurface.Binding.motive_succeeds host.identity
    (binder startCode) body.code input).mpr compatible
  exact ⟨⟨body.code, body.checked, input,
    Option.bind_eq_some_iff.mpr ⟨_, inheritedMethod.checked, inheritedMethod.erases⟩, data, code, method, prepared⟩⟩

private def native := Classical.choice native_exists

private theorem promoted_reflexivity :
    (displayedPointed startCode).reflexivity.thenMap (shownCode startCode body) = promoteWitness startCode.witness :=
  rfl

private theorem normalized_method :
    methodCode startCode body native = inheritedMethod.displayedCode := by
  let reflected := atReflexivity startCode native
  let member := inheritedMethod.universal
  have fits : member.thenMap Russell.decoded.projection = (Map.identityMap _).thenMap (outerErase.thenMap startCode.code.name) :=
    (congrArg (fun name => name.thenMap Russell.decoded.projection) (method_native_read startCode inheritedMethod native).symm).trans
      ((congrArg reflected.thenMap (evaluation_fits startCode body native)).trans
        ((congrArg (fun name => name.thenMap (universalPredicates.{0}).family.projection)
          ((at_reflexivity_predicate startCode body native).trans promoted_reflexivity)).trans startCode.witness.over))
  have specialize := (method_code_evaluates startCode body inheritedMethod native).trans
    ((evaluate_universal_agrees promoted_reflexivity rfl _ (fits.trans startCode.witness.over.symm)).trans
      (evaluateUniversal_promote startCode.witness (Map.identityMap _) member fits))
  have same : PredicateAt.ofWitness startCode.witness (Map.identityMap _) = inheritedMethod.predicateAt := rfl
  have selected := predicate_agreement startCode.witness inheritedMethod.domain.witness (Map.identityMap _)
    (inheritedMethod.parameter.thenMap inheritedMethod.domain.parameters) member member same rfl fits
    (congrArg inheritedMethod.parameter.thenMap inheritedMethod.domain.universal_over)
  exact specialize.trans (selected.trans
    (inheritedMethod.domain.witness.apply_substitute inheritedMethod.parameter inheritedMethod.domain.parameters
      inheritedMethod.domain.universal inheritedMethod.domain.universal_over))

private def checkedMotive : Checked startCode body inheritedMethod := ⟨native, normalized_method.symm⟩

private theorem lower_type :
    host.identity.converts (boundCodeProof domain).native.codeIdentity.first startCode.code.name :=
  start_code_name.symm

private theorem upper_type :
    host.identity.converts (boundCodeProof domain).native.codeIdentity.next endpoint.code.name :=
  rfl

private theorem lower_display : (boundCodeProof domain).face false = promotedPoint startCode := rfl

private theorem upper_display : (boundCodeProof domain).face true = promotedPoint endpoint :=
  (bound_endpoint_promoted domain).symm

def boundInput : PathInput startCode endpoint (.variable 0) :=
  (boundCodeProof domain).toInput startCode endpoint lower_type upper_type lower_display

theorem bound_input_reads : (boundCodeProof domain).checkInput startCode endpoint = some boundInput :=
  (boundCodeProof domain).checkInput_replays startCode endpoint lower_type upper_type lower_display upper_display

def written : RawTerm :=
  .codeJ (.variable 3) (.variable 5) (.variable 2) (.variable 1) (.variable 0)

/-- The code eliminator uses the actual path bound by the outer
universe motive, with the inherited method and the opened endpoint. -/
theorem actual_bound_code_j :
    ∃ result : Reading host outerErase written,
      readJ startCode body inheritedMethod endpoint boundInput = some result ∧
        RawTerm.elaborate host outerScope written = some result.lexical := by
  have present : (readJ startCode body inheritedMethod endpoint boundInput).isSome :=
    (read_j_replays startCode body inheritedMethod endpoint boundInput checkedMotive).symm ▸
      checkedMotive.read_j_accepts endpoint boundInput
  obtain ⟨result, found⟩ := Option.isSome_iff_exists.mp present
  exact ⟨result, found, read_j_checks startCode body inheritedMethod endpoint boundInput found⟩

private abbrev firstErase := fieldErase (universeDisplay initial start)
private def initialAnnotation : CheckedCode host firstErase (.variable 0) := CheckedCode.ofUniverse start
private def initialLocals : Locals host firstErase := (Locals.empty (host := host) (over := start)).bindUniverse
private def initialPoint := canonicalStep initialAnnotation initialLocals

private theorem initial_point_checked :
    compileField noOtherCodes noCodeIdentities initialLocals (Recipe.ofDerives (.decode initialAnnotation.checked)) =
      some initialPoint :=
  compileField_expected initialAnnotation noOtherCodes noCodeIdentities initialLocals rfl

private def pointSuffix : Fields host previous [] := .empty _
private def pointDisplay : DisplayedFields pointSuffix erase := .empty _
private def pointReference : FieldSuffix (host := host) noOtherCodes noCodeIdentities previous _ erase :=
  ⟨⟨initial.bind .universeType, _, firstErase, initialLocals, .decode (.variable 0), .decoded initialAnnotation.code,
    .decode initialAnnotation.checked, initialPoint, initial_point_checked⟩, [], pointSuffix, pointDisplay, rfl, rfl, HEq.rfl⟩

private def selectedPoint : Point (host := host) erase 0 :=
  Point.fromSuffix firstErase initialAnnotation.code initialAnnotation.witness pointSuffix pointDisplay

private theorem selected_point :
    pointReference.decodedPoint (token := .variable 0) rfl = some selectedPoint :=
  FieldSuffix.decodedPoint_known initialAnnotation initialLocals pointSuffix pointDisplay initial_point_checked (found := rfl)

private theorem history_point :
    state.accepted.members (.variable 0) = some observedPoint := by
  have present : 0 < state.written.length := by decide
  have found : state.accepted.points 0 = some selectedPoint :=
    state.accepted.points_of_decodedPoint 0 present (source := .variable 0) rfl
      (reference := pointReference) rfl rfl rfl selected_point
  change (state.accepted.points 0).map Reading.ofPoint = _
  rw [found]
  rfl

theorem opened_method_reads :
    (opening domain).members state.accepted.members (.variable 2) = some inheritedMethod :=
  (opening domain).inherited_variable state.accepted.members history_point

private def beforeEnvironment : Environment host erase :=
  ⟨state.compiled.locals, readCode state.accepted.roots state.accepted.atomCodes state.accepted.members⟩

private theorem open_start_reads :
    (openedCodes domain beforeEnvironment).locals 3 = some startCode := by
  have old : beforeEnvironment.locals 1 = some domain := rfl
  change beforeEnvironment.locals.weaken (ScopeWeakening.motive previous (binder domain))
    (motiveParameter domain) (opening_square domain) (1 + (ScopeWeakening.motive previous (binder domain)).offset) = _
  rw [beforeEnvironment.locals.weaken_lookup (ScopeWeakening.motive previous (binder domain))
    (motiveParameter domain) (opening_square domain) 1, old]
  rfl

private def outerEnvironment := openedCodes domain beforeEnvironment

abbrev readers := state.accepted.scopedReader

abbrev openedReaders := readers.openCode domain

theorem lower_available : openedReaders.codes (.variable 3) = some startCode := by
  change ((openedCodes domain beforeEnvironment).locals 3).orElse
    (fun _ => (openedCodes domain beforeEnvironment).codes (.variable 3)) = _
  rw [open_start_reads]
  rfl

private theorem upper_available : openedReaders.codes (.variable 1) = some endpoint := rfl

private theorem method_available : openedReaders.members (.variable 2) = some inheritedMethod :=
  opened_method_reads

private theorem second_local : ((openedReaders.openCode startCode).environment.locals 5) = some body := by
  change outerEnvironment.locals.weaken (ScopeWeakening.motive outerScope (binder startCode))
    (motiveParameter startCode) (opening_square startCode)
    (3 + (ScopeWeakening.motive outerScope (binder startCode)).offset) = _
  have old : outerEnvironment.locals 3 = some startCode := open_start_reads
  rw (config := { transparency := .default }) [outerEnvironment.locals.weaken_lookup
    (ScopeWeakening.motive outerScope (binder startCode)) (motiveParameter startCode) (opening_square startCode) 3, old]
  rfl

private theorem second_available : (openedReaders.openCode startCode).codes (.variable 5) = some body := by
  change ((openedReaders.openCode startCode).environment.locals 5).orElse
    (fun _ => (openedReaders.openCode startCode).environment.codes (.variable 5)) = _
  rw [second_local]
  rfl

private theorem prior_member_has_no_code : beforeEnvironment.codes (.variable 0) = none := by
  change ((((state.accepted.atomCodes (.variable 0)).map Readback.code).orElse
    (fun _ => (state.accepted.members (.variable 0)).map Readback.member)).orElse
      (fun _ => (state.accepted.roots 0).map Readback.stage)).bind Readback.asCode = _
  rw [history_point]
  rfl

private theorem method_has_no_code : openedReaders.codes (.variable 2) = none := by
  change (outerEnvironment.locals 2).orElse (fun _ => outerEnvironment.codes (.variable 2)) = _
  have absent : outerEnvironment.locals 2 = none := rfl
  rw [absent, Option.orElse_none]
  change (beforeEnvironment.codes (.variable 0)).bind _ = none
  rw [prior_member_has_no_code]
  rfl


/-- The nested elimination reads the inherited code and method and the
outer motive's own bound code path through the scoped evaluator. -/
theorem scoped_bound_code_j (depth : Nat) {result : Reading host outerErase written}
    (found : readJ startCode body inheritedMethod endpoint boundInput = some result) :
    SignatureKaposiKovacsDisplayedScopedEvaluation.readMember (depth + 1) openedReaders written = some result := by
  have path : (SignatureKaposiKovacsDisplayedCodeMotiveScope.readReflexivePath startCode endpoint (.variable 0)).orElse
      (fun _ => (SignatureKaposiKovacsDisplayedScopedEvaluation.readCodePath (depth + 1) openedReaders (.variable 0)).bind
        fun proof => proof.checkInput startCode endpoint) = some boundInput := by
    rw [read_reflexive_path_variable, Option.orElse_none, readCodePath_boundCode readers (depth + 1) domain,
      Option.bind_some]
    exact bound_input_reads
  exact readMember_codeJ_succ openedReaders depth (readCode_variable openedReaders (depth + 1) 3 lower_available)
    (readMember_variable openedReaders (depth + 1) 2 method_has_no_code method_available)
    (readCode_boundEndpoint readers (depth + 1) domain) (readCode_variable (openedReaders.openCode startCode) depth 5 second_available)
    path found

/-- The nested raw J and its source checks agree at the actual bound
proof in the outer motive context. -/
theorem actual_scoped_bound_code_j :
    ∃ result : Reading host outerErase written,
      SignatureKaposiKovacsDisplayedScopedEvaluation.readMember 1 openedReaders written = some result ∧
        RawTerm.elaborate host outerScope written = some result.lexical := by
  obtain ⟨result, found, native⟩ := actual_bound_code_j
  exact ⟨result, scoped_bound_code_j 0 found, native⟩

/-- The inner elimination is also read at the depth determined by its
source size, as in the default history evaluator. -/
theorem actual_scoped_bound_code_j_at_source_size :
    ∃ result : Reading host outerErase written,
      SignatureKaposiKovacsDisplayedScopedEvaluation.readMember (sizeOf written) openedReaders written = some result ∧
        RawTerm.elaborate host outerScope written = some result.lexical := by
  obtain ⟨result, found, native⟩ := actual_bound_code_j
  have depth : sizeOf written - 1 + 1 = sizeOf written := Nat.sub_add_cancel (by decide)
  exact ⟨result, depth ▸ scoped_bound_code_j (sizeOf written - 1) found, native⟩

private theorem call_accepts : (checkedMotive.readJCall endpoint boundInput).isSome := by
  simpa only [Checked.readJ, Option.isSome_map] using checkedMotive.read_j_accepts endpoint boundInput

private def selectedCall := Classical.choose (Option.isSome_iff_exists.mp call_accepts)

private theorem selected_call_reads : checkedMotive.readJCall endpoint boundInput = some selectedCall :=
  Classical.choose_spec (Option.isSome_iff_exists.mp call_accepts)

private abbrev value := selectedCall.reading

private theorem selected_value_reads : readJ startCode body inheritedMethod endpoint boundInput = some value := by
  rw [read_j_replays startCode body inheritedMethod endpoint boundInput checkedMotive]
  unfold Checked.readJ
  rw [selected_call_reads]
  rfl

private theorem value_code :
    value.ordinaryCode = startCode.code.name :=
  (congrArg selectedCall.result.arguments.identity.thenMap
    ((original_code startCode body native).trans body_name)).trans
    (Map.equal_of_apply_eq fun entry => congrArg startCode.code.name.apply (selectedCall.result.arguments.parameter_at entry))

private theorem withDisplay_parameter {H : Host.{0}} {scope : SignatureKaposiKovacsSyntax.Scope.{0}} {E : Context.{0}}
    {over : Map E scope.total} {raw : RawTerm} (core : CoreRead H scope raw) (witness : CodeWitness (over.thenMap core.code))
    (shown : Map E (core.domain witness).family.total)
    (agrees : shown.thenMap (core.domain witness).family.projection = Map.identityMap E) :
    (core.withDisplay witness shown agrees).parameter = Map.identityMap E := agrees

private theorem value_parameter : value.parameter = Map.identityMap _ := by
  change selectedCall.reading.parameter = Map.identityMap _
  unfold Checked.JCall.reading
  exact withDisplay_parameter _ _ _ _

private theorem value_predicate :
    selectedCall.atResult = promoteWitness startCode.witness := rfl

private def valueSource : Source value startCode.code (Map.identityMap outerScope.total) := ⟨value_code⟩
private abbrev originalDomain := identityDomain startCode
private abbrev valueSite := memberInPrefix outerErase startCode.code valueSource.member

private theorem value_site_parameter : valueSite.thenMap originalDomain.parameters = Map.identityMap _ :=
  Map.equal_of_apply_eq (memberInPrefix_parameter outerErase startCode.code valueSource.member)

private theorem value_site_read : valueSite.thenMap originalDomain.universal = value.universal :=
  (congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap startCode.code.name).value)
    (identity_site_reads valueSource)).trans valueSource.universal_read

private theorem original_fit :
    value.universal.thenMap Russell.decoded.projection = (Map.identityMap _).thenMap (outerErase.thenMap startCode.code.name) :=
  (congrArg (fun map => map.thenMap Russell.decoded.projection) value_site_read.symm).trans
    ((congrArg valueSite.thenMap originalDomain.universal_over).trans
      (congrArg (fun map => map.thenMap (outerErase.thenMap startCode.code.name)) value_site_parameter))

private theorem original_code_at_value :
    valueSite.thenMap originalDomain.codeAt = startCode.witness.apply (Map.identityMap _) value.universal original_fit :=
  (startCode.witness.apply_substitute valueSite originalDomain.parameters originalDomain.universal originalDomain.universal_over).symm.trans
    (predicate_agreement startCode.witness startCode.witness (valueSite.thenMap originalDomain.parameters) (Map.identityMap _)
      (valueSite.thenMap originalDomain.universal) value.universal
      (congrArg (PredicateAt.ofWitness startCode.witness) value_site_parameter) value_site_read _ original_fit)

private theorem value_code_at_value :
    value.displayedCode = startCode.witness.apply (Map.identityMap _) value.universal original_fit := by
  let display := selectedCall.core.domain selectedCall.witness
  have exactParameter : value.parameter = Map.identityMap _ := value_parameter
  have exactMember : value.universal = display.universal := congrArg (fun map => map.thenMap display.universal) exactParameter
  have atDisplay : value.displayedCode = display.codeAt :=
    congrArg (fun map => map.thenMap display.codeAt) exactParameter
  have computed := apply_universal_body (outerErase.thenMap selectedCall.core.code)
    selectedCall.atResult selectedCall.result_code (Map.identityMap _) display.universal display.universal_over
  exact atDisplay.trans (computed.trans
    ((evaluate_universal_agrees value_predicate exactMember.symm _ (original_fit.trans startCode.witness.over.symm)).trans
      (evaluateUniversal_promote startCode.witness (Map.identityMap _) value.universal original_fit)))

private theorem value_lifts :
    ∃ result, tryLiftAt startCode value = some result := by
  have agrees := original_code_at_value.trans value_code_at_value.symm
  have lifted : (tryLiftAt startCode value).isSome := by
    unfold tryLiftAt
    rw [Source.check_exact valueSource]
    dsimp only
    rw [run_lift_code_exact originalDomain valueSource valueSite (identity_site_reads valueSource) agrees]
    rfl
  exact Option.isSome_iff_exists.mp lifted

def identityBody : RawTerm := .memberIdentity (.variable 3) written written


/-- Every positive depth reads the same surrounding identity from the
two occurrences of the recursively eliminated inner term. -/
theorem scoped_identity_body :
    ∃ result : CheckedCode host outerErase identityBody,
      (∀ depth : Nat,
        SignatureKaposiKovacsDisplayedScopedEvaluation.readCode (depth + 1) openedReaders identityBody = some result) ∧
        RawTerm.code host outerScope identityBody = some result.code := by
  obtain ⟨lifted, valid⟩ := value_lifts
  let result := memberIdentityChecked startCode lifted lifted
  refine ⟨result, ?_, result.checked⟩
  intro depth
  have checked := scoped_bound_code_j depth selected_value_reads
  exact readCode_memberIdentity openedReaders (depth + 1) (readCode_variable openedReaders (depth + 1) 3 lower_available)
    checked checked valid valid

theorem actual_scoped_identity_body :
    ∃ result : CheckedCode host outerErase identityBody,
      SignatureKaposiKovacsDisplayedScopedEvaluation.readCode 1 openedReaders identityBody = some result ∧
        RawTerm.code host outerScope identityBody = some result.code := by
  obtain ⟨result, found, native⟩ := scoped_identity_body
  exact ⟨result, found 0, native⟩

/-- The surrounding identity also reads at the default source-size depth. -/
theorem actual_scoped_identity_body_at_source_size :
    ∃ result : CheckedCode host outerErase identityBody,
      SignatureKaposiKovacsDisplayedScopedEvaluation.readCode (sizeOf identityBody) openedReaders identityBody = some result ∧
        RawTerm.code host outerScope identityBody = some result.code := by
  obtain ⟨result, found, native⟩ := scoped_identity_body
  have depth : sizeOf identityBody - 1 + 1 = sizeOf identityBody := Nat.sub_add_cancel (by decide)
  exact ⟨result, depth ▸ found (sizeOf identityBody - 1), native⟩

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedOpenedCodeJExample
