import CubicalSignatureKaposiKovacsDisplayedMemberJNativeSpecialization

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedOpenedMemberBetaReplay

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode Locals ScopeWeakening)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember)
open SignatureKaposiKovacsDisplayedProofMotive (opened eraseOpening)
open SignatureKaposiKovacsDisplayedGeneralMotive (Checked readBeta read_beta_replays)
open SignatureKaposiKovacsDisplayedScopedEvaluation
  (Reader BodyReader memberBetas memberCalls scopedRules readCode_variable readMember_variable)
open SignatureKaposiKovacsDisplayedRecursiveArgument (Roots Members tryLiftAt tryLiftAtCompatible)
open SignatureKaposiKovacsDisplayedRecursiveAtoms
  (MemberBetas MemberJs CodeRules Readback Codes noMemberBetas noMemberJs noCodeRules
    readCodeWith readMemberWith readMember evaluateWith evaluate readCode readMemberBeta evaluate_member_beta_hook)
open SignatureKaposiKovacsDisplayedCompilationTrace (FieldSuffix)
open SignatureKaposiKovacsDisplayedTelescope (DisplayedFields fieldErase)
open SignatureKaposiKovacsDisplayedUniverse (universeDisplay)
open SignatureKaposiKovacsDisplayedLocalCompiler (compileField noOtherCodes noCodeIdentities)
open SignatureKaposiKovacsDisplayedDerivedMember (canonicalStep compileField_expected)
open SignatureKaposiKovacsDisplayedOlderPositive (Point)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)

universe u

noncomputable section

section ScopedReplay

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}

theorem scoped_member_beta_succ (reader : Reader host over) (depth : Nat) {type center motive method : RawTerm}
    {domain : CheckedCode host over type} {start : Reading host over center} {methodValue : Reading host over method}
    {point : LiftedMember over domain.code domain.witness host center}
    {body : CheckedCode host (scope := opened domain point) (eraseOpening domain point) motive}
    {result : Reading host over (.memberBeta type center motive method)}
    (typeRead : SignatureKaposiKovacsDisplayedScopedEvaluation.readCode (depth+1) reader type = some domain)
    (startRead : SignatureKaposiKovacsDisplayedScopedEvaluation.readMember (depth+1) reader center = some start)
    (methodRead : SignatureKaposiKovacsDisplayedScopedEvaluation.readMember (depth+1) reader method = some methodValue)
    (pointRead : tryLiftAtCompatible domain start = some point)
    (bodyRead : SignatureKaposiKovacsDisplayedScopedEvaluation.readCode depth (reader.openMember domain point) motive = some body)
    (builtIn : readMemberBeta reader.roots reader.codes domain start methodValue motive = none)
    (computed : readBeta domain point body methodValue = some result) :
    SignatureKaposiKovacsDisplayedScopedEvaluation.readMember (depth+1) reader (.memberBeta type center motive method) =
      some result := by
  let readBody : BodyReader host := fun opened source => SignatureKaposiKovacsDisplayedScopedEvaluation.readCode depth opened source
  have hook : memberBetas reader readBody domain start methodValue motive = some result := by
    change (tryLiftAtCompatible domain start).bind (fun selected =>
      (SignatureKaposiKovacsDisplayedScopedEvaluation.readCode depth (reader.openMember domain selected) motive).bind
        (fun body => readBeta domain selected body methodValue)) = _
    rw [pointRead, Option.bind_some, bodyRead, Option.bind_some, computed]
  exact congrArg (fun outcome => outcome.bind Readback.asMember)
    (evaluate_member_beta_hook reader.roots reader.codes reader.members (memberBetas reader readBody)
      (calls := memberCalls reader readBody) (codeRules := scopedRules reader readBody)
      typeRead startRead methodRead builtIn hook)

end ScopedReplay

section Actual

open SignatureKaposiKovacsDisplayedRecursiveJ.Example
  (host previous erase domain observedPoint state initial start code_available point_available betaSource)
open SignatureKaposiKovacsDisplayedGeneralMotiveIdentityExample (chosenPoint chosen_point_reads domainInMotive)
open SignatureKaposiKovacsDisplayedNestedMemberMotiveExample (nestedSource sourceAtMotive)
open SignatureKaposiKovacsDisplayedMemberJNativeSpecialization (outerBetaSource actualBody actualMethod)

private abbrev history := state.accepted
private abbrev reader := history.scopedReader
private abbrev openedReader := reader.openMember domain chosenPoint
private abbrev betas : MemberBetas host (scope := previous) erase := history.proofMotiveReads
private abbrev calls : MemberJs host (scope := previous) erase := history.proofMotiveCalls
private abbrev rules : CodeRules host (scope := previous) erase := history.codeMotiveRules

private theorem compatible_point : tryLiftAtCompatible domain observedPoint = some chosenPoint := by
  unfold tryLiftAtCompatible
  rw [chosen_point_reads]
  rfl

private theorem actual_method_with (roots : Roots host erase) (codes : Codes host erase) (members : Members host erase)
    (betas : MemberBetas host erase) (calls : MemberJs host erase) (rules : CodeRules host erase)
    (resultRead : codes (.variable 1) = some domain)
    (domainRead : readCodeWith roots codes members betas (.variable 1) calls rules = some domain)
    (pointRead : readMemberWith roots codes members betas (.variable 0) calls rules = some observedPoint) :
    readMemberWith roots codes members betas betaSource calls rules = some actualMethod := by
  unfold readCodeWith at domainRead
  unfold readMemberWith at pointRead ⊢
  change (evaluateWith roots codes members betas (.memberBeta (.variable 1) (.variable 0) (.variable 3) (.variable 0))
    calls rules).bind Readback.asMember = _
  rw [evaluateWith]
  simp only [Option.bind_eq_bind, domainRead, Option.bind_some, pointRead, readMemberBeta, resultRead, chosen_point_reads,
    Option.pure_def, Option.orElse_some]
  rfl

private theorem current_type :
    readCodeWith history.roots history.atomCodes history.members betas (.variable 1) calls rules = some domain := code_available

private theorem current_point :
    readMemberWith history.roots history.atomCodes history.members betas (.variable 0) calls rules = some observedPoint := point_available

theorem current_method_reads :
    readMemberWith history.roots history.atomCodes history.members betas betaSource calls rules = some actualMethod :=
  actual_method_with history.roots history.atomCodes history.members betas calls rules rfl current_type current_point

private theorem base_method_reads :
    readMember history.roots history.atomCodes history.members betaSource = some actualMethod :=
  actual_method_with history.roots history.atomCodes history.members noMemberBetas noMemberJs noCodeRules rfl
    code_available point_available

theorem actual_method_native :
    RawTerm.elaborate host previous betaSource = some actualMethod.lexical := actualMethod.checked

theorem outer_body_native :
    RawTerm.code host (opened domain chosenPoint) sourceAtMotive = some actualBody.code := actualBody.checked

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
    history.members (.variable 0) = some observedPoint := by
  have present : 0 < state.written.length := by decide
  have found : history.points 0 = some selectedPoint :=
    history.points_of_decodedPoint 0 present (source := .variable 0) rfl
      (reference := pointReference) rfl rfl rfl selected_point
  change (history.points 0).map Reading.ofPoint = _
  rw [found]
  rfl

private theorem scoped_point (depth : Nat) :
    SignatureKaposiKovacsDisplayedScopedEvaluation.readMember depth reader (.variable 0) = some observedPoint := by
  apply readMember_variable reader depth 0 _ history_point
  have missing : state.compiled.locals 0 = none := rfl
  change ((state.compiled.locals 0).orElse (fun _ =>
    readCode history.roots history.atomCodes history.members (.variable 0))) = _
  rw [missing, Option.orElse_none]
  change (((history.members (.variable 0)).map Readback.member).orElse
    fun _ => (history.roots 0).map Readback.stage).bind Readback.asCode = _
  rw [history_point]
  rfl

private theorem scoped_type (depth : Nat) :
    SignatureKaposiKovacsDisplayedScopedEvaluation.readCode depth reader (.variable 1) = some domain :=
  readCode_variable reader depth 1 rfl

theorem scoped_method_reads (depth : Nat) :
    SignatureKaposiKovacsDisplayedScopedEvaluation.readMember (depth+1) reader betaSource = some actualMethod := by
  let readBody : BodyReader host := fun opened source => SignatureKaposiKovacsDisplayedScopedEvaluation.readCode depth opened source
  exact actual_method_with reader.roots reader.codes reader.members (memberBetas reader readBody)
    (memberCalls reader readBody) (scopedRules reader readBody) rfl (scoped_type (depth+1)) (scoped_point (depth+1))

private theorem outer_base_declines :
    readMember history.roots history.atomCodes history.members outerBetaSource = none := by
  have tag := code_available
  have point := point_available
  have method := base_method_reads
  unfold readCode evaluate at tag
  unfold readMember evaluate at point method ⊢
  rw [outerBetaSource, evaluateWith]
  simp only [Option.bind_eq_bind, tag, point, method, readMemberBeta, sourceAtMotive,
    Option.orElse_none, noMemberBetas, Option.bind_none]
  rfl

open SignatureKaposiKovacsDisplayedProofMotive
  (parameter opening_square openedCodeReads openedMembers openedRoots inherited_variable proofReading)
open SignatureKaposiKovacsDisplayedDerivedJ (binder)
open SignatureKaposiKovacsDisplayedNestedMemberMotiveExample
  (startReading reachedReading boundProof outerReader nestedCall inner_builtin reached_reads nested_result_exists)
open SignatureKaposiKovacsDisplayedScopedEvaluation
  (readMember_memberJ_succ_ofBuiltin readCode_memberIdentity readMember_boundEndpoint readMember_boundProof)
open SignatureKaposiKovacsDisplayedRecursiveAtoms (readMemberJ evaluate_identity)
open SignatureKaposiKovacsDisplayedGeneralMotiveIdentityExample (openedPoint)

private abbrev current := opened domain chosenPoint
private abbrev currentErase := eraseOpening domain chosenPoint
private abbrev inheritedCodes := openedCodeReads domain chosenPoint reader.environment
private abbrev inheritedMembers := openedMembers domain chosenPoint history.members (proofReading domain chosenPoint)
private abbrev inheritedRoots := openedRoots domain chosenPoint history.roots

private theorem inherited_domain :
    inheritedCodes (.variable 3) = some domainInMotive := by
  have first : reader.environment.locals 1 = some domain := rfl
  have shifted := Locals.weaken_lookup reader.environment.locals (ScopeWeakening.motive previous (binder domain chosenPoint))
    (parameter domain chosenPoint) (opening_square domain chosenPoint) 1
  rw [first] at shifted
  exact shifted

private theorem inherited_point :
    inheritedMembers (.variable 2) = some startReading :=
  inherited_variable domain chosenPoint history.members history_point

private theorem opened_reader_domain :
    openedReader.codes (.variable 3) = some domainInMotive := by
  change (openedReader.environment.locals 3).orElse (fun _ => openedReader.environment.codes (.variable 3)) = _
  have found : openedReader.environment.locals 3 = some domainInMotive := inherited_domain
  rw [found]
  rfl

private theorem start_has_no_code : RawTerm.code host current (.variable 2) = none := by
  unfold RawTerm.code
  rw (config := { transparency := .default }) [startReading.checked, Option.bind_some]
  rfl

private theorem no_start_code (codes : Codes host (scope := current) currentErase) :
    codes (.variable 2) = none := by
  cases result : codes (.variable 2) with
  | none => rfl
  | some value => cases start_has_no_code.symm.trans value.checked

private theorem fixture_reader_domain : outerReader.codes (.variable 3) = some domainInMotive := by
  change (outerReader.environment.locals 3).orElse (fun _ => outerReader.environment.codes (.variable 3)) = _
  have found : outerReader.environment.locals 3 = some domainInMotive := inherited_domain
  rw [found]
  rfl

private theorem inner_builtin_for (codes : Codes host (scope := current) currentErase)
    (typed : codes (.variable 3) = some domainInMotive) :
    readMemberJ codes domainInMotive startReading startReading (.variable 5) (.variable 1) (.variable 0)
      (fun _ => some reachedReading) (fun _ => some boundProof) = some nestedCall.reading := by
  have same : readMemberJ codes domainInMotive startReading startReading (.variable 5) (.variable 1) (.variable 0)
      (fun _ => some reachedReading) (fun _ => some boundProof) =
        readMemberJ outerReader.codes domainInMotive startReading startReading (.variable 5) (.variable 1) (.variable 0)
          (fun _ => some reachedReading) (fun _ => some boundProof) := by
    simp only [readMemberJ, Option.bind_eq_bind, typed, fixture_reader_domain, Option.bind_some]
  exact same.trans inner_builtin

private theorem opened_scoped_j (depth : Nat) :
    SignatureKaposiKovacsDisplayedScopedEvaluation.readMember (depth+1) openedReader nestedSource = some nestedCall.reading := by
  have startRead := readMember_variable openedReader (depth+1) 2 (no_start_code openedReader.codes) inherited_point
  exact readMember_memberJ_succ_ofBuiltin openedReader depth
    (readCode_variable openedReader (depth+1) 3 opened_reader_domain) startRead startRead
    (readMember_boundEndpoint reader (depth+1) domain chosenPoint) (readMember_boundProof reader (depth+1) domain chosenPoint)
    (inner_builtin_for openedReader.codes opened_reader_domain)

theorem outer_body_reads (depth : Nat) :
    SignatureKaposiKovacsDisplayedScopedEvaluation.readCode (depth+1) openedReader sourceAtMotive = some actualBody := by
  exact readCode_memberIdentity openedReader (depth+1) (readCode_variable openedReader (depth+1) 3 opened_reader_domain)
    (opened_scoped_j depth) (readMember_boundEndpoint reader (depth+1) domain chosenPoint)
    (Classical.choose_spec nested_result_exists) reached_reads

private theorem opened_legacy_type : readCode inheritedRoots inheritedCodes inheritedMembers (.variable 3) = some domainInMotive := by
  change ((((inheritedCodes (.variable 3)).map Readback.code).orElse (fun _ => (inheritedMembers (.variable 3)).map Readback.member)).orElse
    (fun _ => (inheritedRoots 3).map Readback.stage)).bind Readback.asCode = _
  rw [inherited_domain]
  rfl

private theorem opened_legacy_start : readMember inheritedRoots inheritedCodes inheritedMembers (.variable 2) = some startReading := by
  change ((((inheritedCodes (.variable 2)).map Readback.code).orElse (fun _ => (inheritedMembers (.variable 2)).map Readback.member)).orElse
    (fun _ => (inheritedRoots 2).map Readback.stage)).bind Readback.asMember = _
  rw [no_start_code inheritedCodes, inherited_point]
  rfl

private theorem opened_legacy_endpoint : readMember inheritedRoots inheritedCodes inheritedMembers (.variable 1) = some reachedReading := rfl
private theorem opened_legacy_proof : readMember inheritedRoots inheritedCodes inheritedMembers (.variable 0) = some boundProof := rfl

private theorem opened_legacy_j :
    readMember inheritedRoots inheritedCodes inheritedMembers nestedSource = some nestedCall.reading := by
  have typeRead := opened_legacy_type
  have selected := opened_legacy_start
  have reached := opened_legacy_endpoint
  have path := opened_legacy_proof
  unfold readCode evaluate at typeRead
  unfold readMember evaluate at selected reached path ⊢
  change (evaluateWith inheritedRoots inheritedCodes inheritedMembers noMemberBetas
    (.memberJ (.variable 3) (.variable 2) (.variable 5) (.variable 2) (.variable 1) (.variable 0))).bind Readback.asMember = _
  erw [evaluateWith.eq_def]
  simp only [Option.bind_eq_bind, typeRead, Option.bind_some, selected, reached, path, inner_builtin_for inheritedCodes inherited_domain,
    Option.orElse_some, Option.pure_def]
  rfl

theorem actual_legacy_body_reads :
    history.readMotiveBody domain chosenPoint sourceAtMotive = some actualBody :=
  congrArg (fun outcome => outcome.bind Readback.asCode)
    (evaluate_identity inheritedRoots inheritedCodes inheritedMembers opened_legacy_type opened_legacy_j opened_legacy_endpoint
      (Classical.choose_spec nested_result_exists) reached_reads)

private theorem scoped_outer_beta_of_body (depth : Nat)
    (openedBody : SignatureKaposiKovacsDisplayedScopedEvaluation.readCode (depth+1) openedReader sourceAtMotive = some actualBody)
    (selected : Checked domain chosenPoint actualBody actualMethod) :
    SignatureKaposiKovacsDisplayedScopedEvaluation.readMember (depth+1+1) reader outerBetaSource = some selected.beta :=
  scoped_member_beta_succ reader (depth+1) (scoped_type (depth+1+1)) (scoped_point (depth+1+1))
    (scoped_method_reads (depth+1)) compatible_point openedBody rfl
    (read_beta_replays domain chosenPoint actualBody actualMethod selected)

private theorem history_outer_beta_of_body
    (openedBody : history.readMotiveBody domain chosenPoint sourceAtMotive = some actualBody)
    (selected : Checked domain chosenPoint actualBody actualMethod) :
    history.memberExpression outerBetaSource = some selected.beta :=
  history.memberExpression_ofMemberBeta outer_base_declines current_type current_point current_method_reads rfl
    (history.proofMotiveReads_ofOpened domain observedPoint actualMethod compatible_point openedBody rfl
      (read_beta_replays domain chosenPoint actualBody actualMethod selected))

/-- The proof-producing evaluator computes the actual outer β with
the exact nested motive and the original inner computation method. -/
theorem scoped_outer_beta (depth : Nat) (selected : Checked domain chosenPoint actualBody actualMethod) :
    SignatureKaposiKovacsDisplayedScopedEvaluation.readMember (depth+1+1) reader outerBetaSource = some selected.beta :=
  scoped_outer_beta_of_body depth (outer_body_reads depth) selected

/-- The ordinary history replays the written β with its actual
nested motive and independently read inner computation proof. -/
theorem history_outer_beta (selected : Checked domain chosenPoint actualBody actualMethod) :
    history.memberExpression outerBetaSource = some selected.beta :=
  history_outer_beta_of_body actual_legacy_body_reads selected

theorem history_outer_beta_native (selected : Checked domain chosenPoint actualBody actualMethod) :
    RawTerm.elaborate host previous outerBetaSource = some selected.beta.lexical :=
  selected.beta_checks

end Actual

end

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedOpenedMemberBetaReplay
