import CubicalSignatureKaposiKovacsDisplayedOpenedCodeBetaNative

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedOpenedCodeBetaReplay

open SignatureKaposiKovacsSyntax (RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode ScopeWeakening Locals)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example (host previous erase domain observedPoint state initial start code_available point_available)
open SignatureKaposiKovacsDisplayedOpenedCodeJExample (identityBody readers openedReaders scoped_identity_body)
open SignatureKaposiKovacsDisplayedOpenedCodeBetaNative (methodSource methodReading reflectedMethod)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive (Checked openedScope openedErase read_beta_replays)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive.Example (actual_code_j history_opened_body inheritedBody)
open SignatureKaposiKovacsDisplayedCodeJNativeSpecialization (reflexiveInput)
open SignatureKaposiKovacsDisplayedCodeMotiveScope
  (read_reflexive_path_replays opening openedCodeReads opening_square motiveParameter)
open SignatureKaposiKovacsDisplayedScopedEvaluation
  (readCode_variable readMember_variable readMember_codeJ_succ readMember_codeBeta_succ
   memberBetas memberCalls scopedRules)
open SignatureKaposiKovacsDisplayedRecursiveAtoms
  (Readback MemberBetas MemberJs CodeRules noMemberBetas noCodeRules readCode readMember
   readCodeWith readMemberWith readCodePathWith evaluate evaluateWith evaluate_code_j_hook evaluate_reflexive_with
   readCodeBeta)
open SignatureKaposiKovacsDisplayedVaryingJ (binder)
open SignatureKaposiKovacsDisplayedTelescope (DisplayedFields fieldErase)
open SignatureKaposiKovacsDisplayedUniverse (universeDisplay)
open SignatureKaposiKovacsDisplayedLocalCompiler (compileField noOtherCodes noCodeIdentities)
open SignatureKaposiKovacsDisplayedDerivedMember (canonicalStep compileField_expected)
open SignatureKaposiKovacsDisplayedCompilationTrace (FieldSuffix)
open SignatureKaposiKovacsDisplayedOlderPositive (Point)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)

noncomputable section

private abbrev history := state.accepted
private abbrev betas : MemberBetas host (scope := previous) erase := history.proofMotiveReads
private abbrev calls : MemberJs host (scope := previous) erase := history.proofMotiveCalls
private abbrev rules : CodeRules host (scope := previous) erase := history.codeMotiveRules
private abbrev reflectedTerm := SignatureKaposiKovacsDisplayedGeneralCodeMotive.Example.written

/-- The exact motive body read in the checked universe extension. -/
def outerBody : CheckedCode host (openedErase domain) identityBody :=
  Classical.choose scoped_identity_body

theorem outer_body_reads (depth : Nat) :
    SignatureKaposiKovacsDisplayedScopedEvaluation.readCode (depth + 1) openedReaders identityBody = some outerBody :=
  (Classical.choose_spec scoped_identity_body).1 depth

theorem outer_body_native :
    RawTerm.code host (openedScope domain) identityBody = some outerBody.code :=
  (Classical.choose_spec scoped_identity_body).2

def written : RawTerm := .codeBeta (.variable 1) identityBody methodSource

private theorem current_code :
    readCodeWith history.roots history.atomCodes history.members betas (.variable 1) calls rules = some domain :=
  code_available

private theorem current_point :
    readMemberWith history.roots history.atomCodes history.members betas (.variable 0) calls rules = some observedPoint :=
  point_available

private theorem current_method :
    readMemberWith history.roots history.atomCodes history.members betas methodSource calls rules = some methodReading :=
  congrArg (fun answer => answer.bind Readback.asMember)
    (evaluate_reflexive_with history.roots history.atomCodes history.members betas calls rules
      current_code reflectedMethod.innerRead reflectedMethod.lifted)

private theorem reflected_read :
    SignatureKaposiKovacsDisplayedGeneralCodeMotive.readJ domain inheritedBody observedPoint domain reflexiveInput =
      some reflectedMethod.inner := by
  obtain ⟨value, found, _⟩ := actual_code_j
  have result := history.codeMotiveCalls_ofOpened domain observedPoint domain history_opened_body
    (read_reflexive_path_replays (domain := domain) rfl) found
  have computed := history.codeMotiveCallsWith_ofAtomic domain observedPoint domain
    (fun _ => readCodePathWith history.roots history.atomCodes history.members betas (.codeRefl (.variable 1)) calls rules)
    result
  have actual : readMemberWith history.roots history.atomCodes history.members betas reflectedTerm calls rules = some value :=
    congrArg (fun answer => answer.bind Readback.asMember)
      (evaluate_code_j_hook history.roots history.atomCodes history.members betas calls rules
        current_code current_point current_code computed)
  exact found.trans (actual.symm.trans reflectedMethod.innerRead)

private theorem scoped_start (depth : Nat) :
    SignatureKaposiKovacsDisplayedScopedEvaluation.readCode depth readers (.variable 1) = some domain :=
  readCode_variable readers depth 1 rfl

private theorem scoped_inherited_code (depth : Nat) :
    SignatureKaposiKovacsDisplayedScopedEvaluation.readCode depth openedReaders (.variable 3) = some inheritedBody := by
  apply readCode_variable
  have found : readers.environment.locals 1 = some domain := rfl
  change (((opening domain).codes readers.environment).locals 3).orElse
    (fun _ => (((opening domain).codes readers.environment).codes (.variable 3))) = _
  change (readers.environment.locals.weaken (ScopeWeakening.motive previous (binder domain))
    (motiveParameter domain) (opening_square domain) (1 + (ScopeWeakening.motive previous (binder domain)).offset)).orElse _ = _
  rw [Locals.weaken_lookup readers.environment.locals (ScopeWeakening.motive previous (binder domain))
    (motiveParameter domain) (opening_square domain) 1, found]
  rfl

private theorem legacy_inner_declines :
    readMember history.roots history.atomCodes history.members reflectedTerm = none := by
  unfold readMember evaluate
  change (evaluateWith history.roots history.atomCodes history.members noMemberBetas
    (.codeJ (.variable 1) (.variable 3) (.variable 0) (.variable 1) (.codeRefl (.variable 1)))).bind Readback.asMember = _
  rw [evaluateWith]
  simp only [noCodeRules, Option.bind_eq_bind, Option.bind_none, Option.bind_fun_none, Option.orElse_none]
  rfl

private theorem legacy_method_declines :
    readMember history.roots history.atomCodes history.members methodSource = none := by
  have inner := legacy_inner_declines
  unfold readMember evaluate at inner ⊢
  rw [methodSource, evaluateWith]
  simp only [Option.bind_eq_bind, inner, Option.bind_none, Option.bind_fun_none, Option.orElse_none]
  rfl

theorem legacy_declines :
    readMember history.roots history.atomCodes history.members written = none := by
  have method := legacy_method_declines
  unfold readMember evaluate at method ⊢
  change (evaluateWith history.roots history.atomCodes history.members noMemberBetas
    (.codeBeta (.variable 1) identityBody methodSource)).bind Readback.asMember = _
  rw [evaluateWith]
  simp only [Option.bind_eq_bind, method, Option.bind_none, Option.bind_fun_none, Option.orElse_none]
  rfl

private theorem old_body_declines : history.readCodeMotiveBody domain identityBody = none := by
  let roots := (opening domain).roots history.roots
  let codes := openedCodeReads domain readers.environment
  let members := (opening domain).members history.members
  let scopedInner := SignatureKaposiKovacsDisplayedOpenedCodeJExample.written
  have inner : readMember roots codes members scopedInner = none := by
    unfold readMember evaluate
    change (evaluateWith roots codes members noMemberBetas
      (.codeJ (.variable 3) (.variable 5) (.variable 2) (.variable 1) (.variable 0))).bind Readback.asMember = _
    erw [evaluateWith.eq_def]
    simp only [noCodeRules, Option.bind_eq_bind, Option.bind_none, Option.bind_fun_none, Option.orElse_none]
    rfl
  change readCode roots codes members identityBody = none
  unfold readCode evaluate
  unfold readMember evaluate at inner
  change (evaluateWith roots codes members noMemberBetas
    (.memberIdentity (.variable 3) scopedInner scopedInner)).bind Readback.asCode = _
  erw [evaluateWith.eq_def]
  simp only [Option.bind_eq_bind]
  erw [inner]
  rfl

theorem legacy_hooks_decline :
    readMemberWith history.roots history.atomCodes history.members betas written calls rules = none := by
  have old : rules.beta domain methodReading identityBody = none := by
    change (history.readCodeMotiveBody domain identityBody).bind _ = none
    rw [old_body_declines]
    rfl
  have domainRead := current_code
  have methodRead := current_method
  unfold readCodeWith at domainRead
  unfold readMemberWith at methodRead ⊢
  change (evaluateWith history.roots history.atomCodes history.members betas
    (.codeBeta (.variable 1) identityBody methodSource) calls rules).bind Readback.asMember = _
  erw [evaluateWith.eq_def]
  simp only [Option.bind_eq_bind, domainRead, methodRead]
  have builtIn : readCodeBeta domain methodReading identityBody = none := rfl
  change ((((readCodeBeta domain methodReading identityBody).orElse (fun _ => rules.beta domain methodReading identityBody)).bind
    fun value => some (Readback.member value)).orElse _).bind Readback.asMember = _
  erw [builtIn, Option.orElse_none, old]
  rfl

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

private theorem scoped_point (depth : Nat) :
    SignatureKaposiKovacsDisplayedScopedEvaluation.readMember depth readers (.variable 0) = some observedPoint := by
  apply readMember_variable readers depth 0 _ history_point
  have missing : state.compiled.locals 0 = none := rfl
  change ((state.compiled.locals 0).orElse (fun _ =>
    readCode history.roots history.atomCodes history.members (.variable 0))) = _
  rw [missing, Option.orElse_none]
  change (((history.members (.variable 0)).map Readback.member).orElse
    fun _ => (history.roots 0).map Readback.stage).bind Readback.asCode = _
  rw [history_point]
  rfl

private theorem scoped_method_inner (depth : Nat) :
    SignatureKaposiKovacsDisplayedScopedEvaluation.readMember (depth + 1) readers reflectedTerm =
      some reflectedMethod.inner := by
  apply readMember_codeJ_succ readers depth (scoped_start (depth + 1)) (scoped_point (depth + 1))
    (scoped_start (depth + 1)) (scoped_inherited_code depth) _ reflected_read
  erw [read_reflexive_path_replays (domain := domain) rfl]
  rfl

theorem scoped_method_reads (depth : Nat) :
    SignatureKaposiKovacsDisplayedScopedEvaluation.readMember (depth + 1) readers methodSource = some methodReading := by
  let bodyAt : SignatureKaposiKovacsDisplayedScopedEvaluation.BodyReader host :=
    fun opened source => SignatureKaposiKovacsDisplayedScopedEvaluation.readCode depth opened source
  have typeRead := scoped_start (depth + 1)
  have pointRead := scoped_method_inner depth
  exact congrArg (fun answer => answer.bind Readback.asMember)
    (evaluate_reflexive_with readers.roots readers.codes readers.members (memberBetas readers bodyAt)
      (memberCalls readers bodyAt) (scopedRules readers bodyAt) typeRead pointRead reflectedMethod.lifted)

/-- Structural replay in the universe motive opening uses the same
checked method and the same nested body carried by the compatibility witness. -/
theorem scoped_outer_beta (depth : Nat) (selected : Checked domain outerBody methodReading) :
    SignatureKaposiKovacsDisplayedScopedEvaluation.readMember (depth + 1 + 1) readers written = some selected.beta :=
  readMember_codeBeta_succ readers (depth + 1)
    (scoped_start (depth + 1 + 1)) (scoped_method_reads (depth + 1)) (outer_body_reads depth) rfl
    (read_beta_replays domain outerBody methodReading selected)

/-- The ordinary history starts at the written source, declines its
older rules, then reads the whole computation at the source-size depth. -/
theorem history_outer_beta (selected : Checked domain outerBody methodReading) :
    history.memberExpression written = some selected.beta := by
  apply history.memberExpression_ofScoped legacy_declines legacy_hooks_decline
  have budget : sizeOf written - 2 + 1 + 1 = sizeOf written := by
    rw [Nat.add_assoc]
    exact Nat.sub_add_cancel (by decide)
  exact budget ▸ scoped_outer_beta (sizeOf written - 2) selected

theorem history_outer_beta_native (selected : Checked domain outerBody methodReading) :
    RawTerm.elaborate host previous written = some selected.beta.lexical :=
  selected.beta_checks

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedOpenedCodeBetaReplay
