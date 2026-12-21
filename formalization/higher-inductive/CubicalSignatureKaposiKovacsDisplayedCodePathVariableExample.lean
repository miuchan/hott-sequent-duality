import CubicalSignatureKaposiKovacsDisplayedCodePathField
import CubicalSignatureKaposiKovacsDisplayedProgressiveRecursive
import CubicalSignatureKaposiKovacsDisplayedRecursiveJExample

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCodePathVariableExample

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (fieldErase fieldPrefix field_commutes DisplayedFields)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example
  (host initial start previous erase domain state observedPoint point_lift_exists)
open SignatureKaposiKovacsDisplayedUniverse (universeDisplay)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode Locals ScopeWeakening)
open SignatureKaposiKovacsDisplayedLocalCompiler
  (Step compileField evaluatedCode noOtherCodes noCodeIdentities)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe fieldValue)
open SignatureKaposiKovacsDisplayedCodeIdentityCompiler (fromCodes)
open SignatureKaposiKovacsDisplayedCompilationTrace (FieldSuffix Trace History)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedOlderPositive (Point PredicateAt)
open SignatureKaposiKovacsDisplayedCodePathField (DeclaredPath declared readDeclared readDeclared_replays declared_face_lower declared_face_upper)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive
  (PathInput openedScope openedDisplay openedErase shownCode methodCode method_code_evaluates Checked
   atReflexivity at_reflexivity_predicate evaluation_fits method_native_read readJ read_j_replays read_j_checks)
open SignatureKaposiKovacsDisplayedVaryingJ
  (binder displayedPointed promotedPoint universalPredicates promoteWitness evaluateUniversal_promote evaluate_universal_agrees)
open SignatureKaposiKovacsDisplayedCodeMotiveScope (motiveParameter opening_square opening openedCodeReads readOpened)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead)
open SignatureKaposiKovacsDisplayedRecursiveArgument (predicate_agreement)
open SignatureLexicalTypeClosure (TypeForm Value)

open SignatureKaposiKovacsDisplayedCodeScopes (Environment)
open SignatureKaposiKovacsDisplayedDerivedMember (canonicalStep compileField_expected)
open SignatureKaposiKovacsDisplayedRecursiveAtoms
  (MemberBetas MemberJs CodeRules Readback readCode readMember readCodeWith readMemberWith evaluate evaluateWith)

noncomputable section

private def universeStep : Step (host := host) .universeType erase :=
  ⟨universeDisplay previous erase, state.compiled.locals.bindUniverse⟩

private theorem universe_accepted :
    compileField noOtherCodes noCodeIdentities state.compiled.locals (Recipe.ofDerives (.typeUniverse previous)) =
      some universeStep :=
  (Recipe.universeType (host := host) previous).ofDerives_replay (.typeUniverse previous) ▸ rfl

private def beforePath :=
  state.installWith noOtherCodes noCodeIdentities (.typeUniverse previous) universe_accepted

private abbrev beforeScope := previous.bind .universeType
private abbrev beforeErase := fieldErase universeStep.family

private def firstCode : CheckedCode host beforeErase (.variable 2) :=
  domain.weaken (ScopeWeakening.bind previous .universeType) (fieldPrefix universeStep.family) (field_commutes universeStep.family)

private def nextCode : CheckedCode host beforeErase (.variable 0) := CheckedCode.ofUniverse erase

private theorem first_used :
    evaluatedCode noOtherCodes beforePath.compiled.locals firstCode.checked = some firstCode.witness := rfl

private theorem next_used :
    evaluatedCode noOtherCodes beforePath.compiled.locals nextCode.checked = some nextCode.witness := rfl

def pathSource : RawType := .codeIdentity (.variable 2) (.variable 0)

private abbrev pathFormation := TypeForm.codeIdentity firstCode.code nextCode.code

private theorem pathDerives : RawType.Derives host beforeScope pathSource pathFormation :=
  .codeIdentity firstCode.checked nextCode.checked

private def pathFamily :=
  SignatureKaposiKovacsDisplayedCodeIdentityCompiler.display beforeErase firstCode.code nextCode.code
    (fieldValue pathFormation beforeErase) firstCode.witness nextCode.witness

private def pathStep : Step (host := host) pathFormation beforeErase :=
  ⟨pathFamily, beforePath.compiled.locals.bind pathFamily none⟩

private theorem path_accepted :
    compileField noOtherCodes (fromCodes noOtherCodes) beforePath.compiled.locals
      (Recipe.ofDerives pathDerives) = some pathStep := by
  have recipe : Recipe.ofDerives pathDerives = Recipe.identity firstCode.checked nextCode.checked :=
    eq_of_heq ((Recipe.ofDerives pathDerives).source_unique (Recipe.identity firstCode.checked nextCode.checked))
  rw (config := { transparency := .default }) [recipe]
  unfold compileField
  change (fromCodes noOtherCodes firstCode.checked nextCode.checked beforePath.compiled.locals
    (fieldValue pathFormation beforeErase)).map
      (fun family => (⟨family, beforePath.compiled.locals.bind family none⟩ : Step (host := host) pathFormation beforeErase)) =
    some pathStep
  rfl

/-- The two universes and their path are ordinary progressively
checked declarations in the existing cubical host. -/
def program :=
  beforePath.installWith noOtherCodes (fromCodes noOtherCodes) pathDerives path_accepted

private abbrev afterScope := beforeScope.bind pathFormation
private abbrev afterErase := fieldErase pathFamily

theorem signature_checks :
    SignatureKaposiKovacsSyntax.checkSignature host initial
      [.typeUniverse, .decode (.variable 0), .typeUniverse, pathSource] = some program.fields.finish :=
  program.fields.checks

private def startCode : CheckedCode host afterErase (.variable 3) :=
  firstCode.weaken (ScopeWeakening.bind beforeScope pathFormation) (fieldPrefix pathFamily) (field_commutes pathFamily)

private def endpointCode : CheckedCode host afterErase (.variable 1) :=
  nextCode.weaken (ScopeWeakening.bind beforeScope pathFormation) (fieldPrefix pathFamily) (field_commutes pathFamily)

private theorem start_code_name :
    startCode.code.name = (ScopeWeakening.bind beforeScope pathFormation).map.thenMap firstCode.code.name :=
  (Classical.choose_spec ((ScopeWeakening.bind beforeScope pathFormation).variable_code firstCode.checked)).2

private theorem endpoint_code_name :
    endpointCode.code.name = (ScopeWeakening.bind beforeScope pathFormation).map.thenMap nextCode.code.name :=
  (Classical.choose_spec ((ScopeWeakening.bind beforeScope pathFormation).variable_code nextCode.checked)).2

private def emptyTail : Fields host afterScope [] := .empty _

private def emptyDisplay : DisplayedFields emptyTail afterErase := .empty _

private def pathReference : FieldSuffix (host := host) noOtherCodes (fromCodes noOtherCodes)
    afterScope pathFamily.total afterErase :=
  ⟨⟨beforeScope, _, beforeErase, beforePath.compiled.locals, pathSource, pathFormation,
    pathDerives, pathStep, path_accepted⟩, [], emptyTail, emptyDisplay, rfl, rfl, HEq.rfl⟩

def selectedPath : DeclaredPath (host := host) (over := afterErase) (.variable 0) :=
  declared beforeErase firstCode.code nextCode.code firstCode.witness nextCode.witness emptyTail emptyDisplay

theorem path_field_reads : readDeclared noOtherCodes pathReference = some selectedPath :=
  @readDeclared_replays host noOtherCodes beforeScope universeStep.family.total beforeErase beforePath.compiled.locals
    (.variable 2) (.variable 0) firstCode.code nextCode.code firstCode.checked nextCode.checked
    firstCode.witness nextCode.witness first_used next_used path_accepted [] emptyTail emptyDisplay

private theorem lower_converts :
    host.identity.converts selectedPath.native.codeIdentity.first startCode.code.name :=
  start_code_name.symm

private theorem upper_converts :
    host.identity.converts selectedPath.native.codeIdentity.next endpointCode.code.name :=
  endpoint_code_name.symm

private def methodBeforePath : Reading host beforeErase (.variable 1) :=
  observedPoint.weakenVariable (ScopeWeakening.bind previous .universeType)
    (fieldPrefix universeStep.family) (field_commutes universeStep.family)

private def actualMethod : Reading host afterErase (.variable 2) :=
  methodBeforePath.weakenVariable (ScopeWeakening.bind beforeScope pathFormation)
    (fieldPrefix pathFamily) (field_commutes pathFamily)

private theorem method_ordinary_name : actualMethod.ordinaryCode = startCode.code.name := by
  obtain ⟨lifted, _⟩ := point_lift_exists
  have read := lifted.reads
  unfold Host.atMember at read
  rw [observedPoint.checked, Option.bind_some, observedPoint.erases] at read
  have old : observedPoint.ordinaryCode = domain.code.name :=
    (host.identity.member_exists observedPoint.ordinaryMember).mp ⟨lifted.member, read⟩
  have before : methodBeforePath.ordinaryCode = firstCode.code.name :=
    (congrArg (ScopeWeakening.bind previous .universeType).map.thenMap old).trans
      (Classical.choose_spec ((ScopeWeakening.bind previous .universeType).variable_code domain.checked)).2.symm
  exact (congrArg (ScopeWeakening.bind beforeScope pathFormation).map.thenMap before).trans start_code_name.symm

private def inheritedBody : CheckedCode host (openedErase startCode) (.variable 5) :=
  startCode.weaken (ScopeWeakening.motive afterScope (binder startCode))
    (motiveParameter startCode) (opening_square startCode)

private theorem inherited_name :
    inheritedBody.code.name = (binder startCode).forget.thenMap startCode.code.name :=
  (Classical.choose_spec ((ScopeWeakening.motive afterScope (binder startCode)).variable_code startCode.checked)).2

private theorem specialized_name :
    (binder startCode).refl.thenMap inheritedBody.code.name = startCode.code.name :=
  (congrArg (binder startCode).refl.thenMap inherited_name).trans
    (Map.equal_of_apply_eq fun entry => congrArg startCode.code.name.apply ((binder startCode).refl_over entry))

private theorem native_exists : Nonempty (BasedRead host afterScope (binder startCode) (.variable 5) (.variable 2)) := by
  let input := SignatureSurface.Synthesized.member actualMethod.ordinaryCode actualMethod.ordinaryMember
  have compatible : SignatureSurface.Binding.MethodPremise host.identity (binder startCode) inheritedBody.code input :=
    method_ordinary_name.trans specialized_name.symm
  obtain ⟨⟨data, body, method⟩, prepared⟩ := (SignatureSurface.Binding.motive_succeeds host.identity
    (binder startCode) inheritedBody.code input).mpr compatible
  exact ⟨⟨inheritedBody.code, inheritedBody.checked, input,
    Option.bind_eq_some_iff.mpr ⟨_, actualMethod.checked, actualMethod.erases⟩, data, body, method, prepared⟩⟩

private def native := Classical.choice native_exists

private theorem promoted_reflexivity :
    (displayedPointed startCode).reflexivity.thenMap (shownCode startCode inheritedBody) = promoteWitness startCode.witness :=
  rfl

private theorem normalized_method :
    methodCode startCode inheritedBody native = actualMethod.displayedCode := by
  let reflected := atReflexivity startCode native
  let member := actualMethod.universal
  have fits : member.thenMap Russell.decoded.projection = (Map.identityMap _).thenMap (afterErase.thenMap startCode.code.name) :=
    (congrArg (fun name => name.thenMap Russell.decoded.projection) (method_native_read startCode actualMethod native).symm).trans
      ((congrArg reflected.thenMap (evaluation_fits startCode inheritedBody native)).trans
        ((congrArg (fun name => name.thenMap (universalPredicates.{0}).family.projection)
          ((at_reflexivity_predicate startCode inheritedBody native).trans promoted_reflexivity)).trans startCode.witness.over))
  have specialize := (method_code_evaluates startCode inheritedBody actualMethod native).trans
    ((evaluate_universal_agrees promoted_reflexivity rfl _
      (fits.trans startCode.witness.over.symm)).trans
      (evaluateUniversal_promote startCode.witness (Map.identityMap _) member fits))
  have same : PredicateAt.ofWitness startCode.witness (Map.identityMap _) = actualMethod.predicateAt := rfl
  have selected := predicate_agreement startCode.witness actualMethod.domain.witness (Map.identityMap _)
    (actualMethod.parameter.thenMap actualMethod.domain.parameters) member member same rfl fits
    (congrArg actualMethod.parameter.thenMap actualMethod.domain.universal_over)
  exact specialize.trans (selected.trans
    (actualMethod.domain.witness.apply_substitute actualMethod.parameter actualMethod.domain.parameters
      actualMethod.domain.universal actualMethod.domain.universal_over))

private def checkedMotive : Checked startCode inheritedBody actualMethod := ⟨native, normalized_method.symm⟩

private theorem lower_display :
    selectedPath.face false = promotedPoint startCode :=
  declared_face_lower beforeErase firstCode.code nextCode.code firstCode.witness nextCode.witness emptyTail emptyDisplay

private theorem upper_display :
    selectedPath.face true = promotedPoint endpointCode :=
  declared_face_upper beforeErase firstCode.code nextCode.code firstCode.witness nextCode.witness emptyTail emptyDisplay

def variableInput : PathInput startCode endpointCode (.variable 0) :=
  selectedPath.toInput startCode endpointCode lower_converts upper_converts lower_display

theorem path_input_reads : selectedPath.checkInput startCode endpointCode = some variableInput :=
  DeclaredPath.checkInput_replays startCode selectedPath endpointCode lower_converts upper_converts lower_display upper_display

def written : RawTerm := .codeJ (.variable 3) (.variable 5) (.variable 2) (.variable 1) (.variable 0)

/-- An independently declared universe path supplies the complete proof
argument to the native code eliminator. -/
theorem actual_variable_path_j :
    ∃ result : Reading host afterErase written,
      readJ startCode inheritedBody actualMethod endpointCode variableInput = some result ∧
        RawTerm.elaborate host afterScope written = some result.lexical := by
  have present : (readJ startCode inheritedBody actualMethod endpointCode variableInput).isSome :=
    (read_j_replays startCode inheritedBody actualMethod endpointCode variableInput checkedMotive).symm ▸
      checkedMotive.read_j_accepts endpointCode variableInput
  obtain ⟨result, found⟩ := Option.isSome_iff_exists.mp present
  exact ⟨result, found, read_j_checks startCode inheritedBody actualMethod endpointCode variableInput found⟩

private abbrev history := program.accepted

theorem history_path :
    history.declaredCodePathAt 0 = some selectedPath := by
  have present : 0 < program.written.length := by change 0 < 4; decide
  have field : History.canonicalCodePath ((history.locate (Trace.slotIndex 0 present)).2.2) = some selectedPath := by
    change History.canonicalCodePath pathReference = _
    exact (History.canonicalCodePath_replays pathReference).trans path_field_reads
  exact history.declaredCodePathAt_replays 0 present field

theorem history_path_input :
    history.codePathInput startCode endpointCode (.variable 0) = some variableInput :=
  (history.codePathInput_of_declared startCode endpointCode history_path).trans path_input_reads

private def prior : Environment host afterErase :=
  ⟨program.compiled.locals, readCode history.roots history.atomCodes history.members⟩

private theorem opened_local :
    openedCodeReads startCode prior (.variable 5) = some inheritedBody := by
  have inherited : prior.locals 3 = some startCode := rfl
  change prior.locals.weaken (ScopeWeakening.motive afterScope (binder startCode))
    (motiveParameter startCode) (opening_square startCode) (3 + (ScopeWeakening.motive afterScope (binder startCode)).offset) = _
  have selected := Locals.weaken_lookup prior.locals (ScopeWeakening.motive afterScope (binder startCode))
    (motiveParameter startCode) (opening_square startCode) 3
  rw [selected, inherited]
  rfl

private theorem opened_body :
    readOpened startCode prior history.roots history.members (.variable 5) = some inheritedBody := by
  change ((((openedCodeReads startCode prior (.variable 5)).map Readback.code).orElse
    (fun _ => (((opening startCode).members history.members) (.variable 5)).map Readback.member)).orElse
      (fun _ => (((opening startCode).roots history.roots) 5).map Readback.stage)).bind Readback.asCode = _
  rw [opened_local]
  rfl

theorem history_opened_body :
    history.readCodeMotiveBody startCode (.variable 5) = some inheritedBody := opened_body

private abbrev firstErase := fieldErase (universeDisplay initial start)
private def oldAnnotation : CheckedCode host firstErase (.variable 0) := CheckedCode.ofUniverse start
private def oldLocals : Locals host firstErase := (Locals.empty (host := host) (over := start)).bindUniverse

private def oldPointStep := canonicalStep oldAnnotation oldLocals

private theorem old_point_accepted :
    compileField noOtherCodes noCodeIdentities oldLocals (Recipe.ofDerives (.decode oldAnnotation.checked)) = some oldPointStep :=
  compileField_expected oldAnnotation noOtherCodes noCodeIdentities oldLocals rfl

private def pointTail : Fields host previous [.typeUniverse, pathSource] :=
  .extend .universeType (.typeUniverse previous) (.extend pathFormation pathDerives (.empty _))

private def pointDisplay : DisplayedFields pointTail erase :=
  .extend universeStep.family (.extend pathFamily (.empty _))

private def pointReference : FieldSuffix (host := host) noOtherCodes noCodeIdentities afterScope pathFamily.total afterErase :=
  ⟨⟨initial.bind .universeType, _, firstErase, oldLocals, .decode (.variable 0), .decoded oldAnnotation.code,
      .decode oldAnnotation.checked, oldPointStep, old_point_accepted⟩, _, pointTail, pointDisplay, rfl, rfl, HEq.rfl⟩

private def selectedPoint : Point (host := host) afterErase 2 :=
  Point.fromSuffix firstErase oldAnnotation.code oldAnnotation.witness pointTail pointDisplay

private theorem point_field_reads :
    pointReference.decodedPoint (token := .variable 0) rfl = some selectedPoint :=
  FieldSuffix.decodedPoint_known oldAnnotation oldLocals pointTail pointDisplay old_point_accepted (found := rfl)

private theorem history_method :
    history.members (.variable 2) = some actualMethod := by
  have present : 2 < program.written.length := by change 2 < 4; decide
  have found : history.points 2 = some selectedPoint :=
    history.points_of_decodedPoint 2 present (source := .variable 0) rfl (reference := pointReference) rfl rfl rfl point_field_reads
  change (history.points 2).map Reading.ofPoint = _
  rw [found]
  rfl

private theorem start_operand (betas : MemberBetas host (scope := afterScope) afterErase) (calls : MemberJs host (scope := afterScope) afterErase)
    (rules : CodeRules host (scope := afterScope) afterErase) :
    readCodeWith history.roots history.atomCodes history.members betas (.variable 3) calls rules = some startCode := rfl

private theorem endpoint_operand (betas : MemberBetas host (scope := afterScope) afterErase) (calls : MemberJs host (scope := afterScope) afterErase)
    (rules : CodeRules host (scope := afterScope) afterErase) :
    readCodeWith history.roots history.atomCodes history.members betas (.variable 1) calls rules = some endpointCode := rfl

private theorem method_operand (betas : MemberBetas host (scope := afterScope) afterErase) (calls : MemberJs host (scope := afterScope) afterErase)
    (rules : CodeRules host (scope := afterScope) afterErase) :
    readMemberWith history.roots history.atomCodes history.members betas (.variable 2) calls rules = some actualMethod := by
  change ((((history.atomCodes (.variable 2)).map Readback.code).orElse
    (fun _ => (history.members (.variable 2)).map Readback.member)).orElse
      (fun _ => (history.roots 2).map Readback.stage)).bind Readback.asMember = _
  rw [history_method]
  rfl


private theorem ordinary_declines :
    readMember history.roots history.atomCodes history.members written = none := by
  unfold readMember evaluate
  rw [written, evaluateWith]
  simp only [SignatureKaposiKovacsDisplayedRecursiveAtoms.noCodeRules, Option.bind_eq_bind,
    Option.bind_none, Option.bind_fun_none, Option.orElse_none]
  rfl

set_option maxHeartbeats 1500000 in
/-- The ordinary history recovers the opened method and path variable
and checks the written code J using their complete argument data. -/
theorem actual_history_variable_path_j :
    ∃ result : Reading host afterErase written,
      history.memberExpression written = some result ∧
        RawTerm.elaborate host afterScope written = some result.lexical := by
  obtain ⟨result, computed, native⟩ := actual_variable_path_j
  let betas : MemberBetas host (scope := afterScope) afterErase := history.proofMotiveReads
  let calls : MemberJs host (scope := afterScope) afterErase := history.proofMotiveCalls
  let rules : CodeRules host (scope := afterScope) afterErase := history.codeMotiveRules
  have selected := history.codeMotiveCalls_ofPath startCode actualMethod endpointCode history_opened_body
    history_path_input computed
  exact ⟨result, history.memberExpression_ofCodeJ ordinary_declines (start_operand betas calls rules)
    (method_operand betas calls rules) (endpoint_operand betas calls rules) selected, native⟩

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCodePathVariableExample
