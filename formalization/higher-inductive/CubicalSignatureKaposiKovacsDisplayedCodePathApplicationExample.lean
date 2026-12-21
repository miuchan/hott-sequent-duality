import CubicalSignatureKaposiKovacsDisplayedCodePathField
import CubicalSignatureKaposiKovacsDisplayedProgressiveRecursive
import CubicalSignatureKaposiKovacsDisplayedRecursiveJExample

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCodePathApplicationExample

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (fieldErase fieldPrefix field_commutes FieldContext DisplayedFields)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example
  (host initial start previous erase domain state observedPoint point_lift_exists)
open SignatureKaposiKovacsDisplayedUniverse (universeDisplay)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode CodeWitness Locals ScopeWeakening)
open SignatureKaposiKovacsDisplayedLocalCompiler
  (Step compileField evaluatedCode decoded rules noOtherCodes noCodeIdentities)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe Rules fieldValue genericValue)
open SignatureKaposiKovacsDisplayedCodeIdentityCompiler (fromCodes)
open SignatureKaposiKovacsDisplayedCompilationTrace (FieldSuffix Trace History)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedOlderPositive (Point PredicateAt)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive
  (PathInput openedScope openedDisplay openedErase shownCode methodCode method_code_evaluates Checked
   atReflexivity at_reflexivity_predicate evaluation_fits method_native_read readJ read_j_replays read_j_checks)
open SignatureKaposiKovacsDisplayedVaryingJ
  (binder displayedPointed promotedPoint universalPredicates promoteWitness evaluateUniversal_promote evaluate_universal_agrees)
open SignatureKaposiKovacsDisplayedCodeMotiveScope (motiveParameter opening_square opening openedCodeReads readOpened)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead)
open SignatureKaposiKovacsDisplayedRecursiveArgument (predicate_agreement)
open SignatureKaposiKovacsDisplayedDerivedMember (canonicalStep compileField_expected)
open SignatureKaposiKovacsDisplayedRecursiveAtoms
  (MemberBetas MemberJs CodeRules Readback readCode readMember readCodeWith readMemberWith readCodePathWith evaluate evaluateWith)
open SignatureKaposiKovacsDisplayedPositive (ContextualData PositiveData)
open SignatureKaposiKovacsDisplayedMixedArgument (Domain)
open SignatureLargeFormations (Formed)
open SignatureLexicalTypeClosure (TypeForm Value)

open SignatureKaposiKovacsDisplayedCodePathField
  (CanonicalDisplay DeclaredPath readTerminal_replays)
open SignatureKaposiKovacsDisplayedDecodedSpine
  (Shape Plan Cursor rootCursor PositiveInput)
open SignatureKaposiKovacsDisplayedRecursiveArgument (Source Matches lift run_lift_exact MemberStage Stage)

open SignatureKaposiKovacsDisplayedCodeScopes (Environment)

noncomputable section

private def universeStep : Step (host := host) .universeType erase :=
  ⟨universeDisplay previous erase, state.compiled.locals.bindUniverse⟩

private theorem universe_accepted :
    compileField noOtherCodes noCodeIdentities state.compiled.locals (Recipe.ofDerives (.typeUniverse previous)) =
      some universeStep :=
  (Recipe.universeType (host := host) previous).ofDerives_replay (.typeUniverse previous) ▸ rfl

private def beforeFunction :=
  state.installWith noOtherCodes noCodeIdentities (.typeUniverse previous) universe_accepted

private abbrev beforeScope := previous.bind .universeType
private abbrev beforeErase := fieldErase universeStep.family

private def firstCode : CheckedCode host beforeErase (.variable 2) :=
  domain.weaken (ScopeWeakening.bind previous .universeType) (fieldPrefix universeStep.family) (field_commutes universeStep.family)

private def nextCode : CheckedCode host beforeErase (.variable 0) := CheckedCode.ofUniverse erase

private theorem first_used :
    evaluatedCode noOtherCodes beforeFunction.compiled.locals firstCode.checked = some firstCode.witness := rfl

private theorem next_used :
    evaluatedCode noOtherCodes beforeFunction.compiled.locals nextCode.checked = some nextCode.witness := rfl


private abbrev argumentScope := beforeScope.decoded firstCode.code

private abbrev argumentWeakening := ScopeWeakening.decoded beforeScope firstCode.code

private def innerFirst : Term argumentScope.total russellUniverse.{0} :=
  Classical.choose (argumentWeakening.variable_code firstCode.checked)

private theorem inner_first_read :
    RawTerm.code host argumentScope (.variable 3) = some innerFirst :=
  (Classical.choose_spec (argumentWeakening.variable_code firstCode.checked)).1

private def innerNext : Term argumentScope.total russellUniverse.{0} :=
  Classical.choose (argumentWeakening.variable_code nextCode.checked)

private theorem inner_next_read :
    RawTerm.code host argumentScope (.variable 1) = some innerNext :=
  (Classical.choose_spec (argumentWeakening.variable_code nextCode.checked)).1

def functionSource : RawType :=
  .positiveProduct (.variable 2) (.codeIdentity (.variable 3) (.variable 1))

private abbrev resultType := TypeForm.codeIdentity innerFirst innerNext

private abbrev functionType := TypeForm.inductiveProduct firstCode.code resultType

private def recipe : Recipe host beforeScope functionSource functionType :=
  .positive firstCode.checked (.identity inner_first_read inner_next_read)

private abbrev functionValue := fieldValue functionType beforeErase

private abbrev ordinaryArgument := Rules.ordinaryArgument functionValue

private def argumentDisplay : Formed (PositiveData.ordinary (Term.named functionValue.value)).family.total :=
  .small (Russell.decodeFibrant (Domain.ofValue ordinaryArgument firstCode.witness).codeAt)

private theorem argument_read : decoded noOtherCodes beforeFunction.compiled.locals firstCode.checked ordinaryArgument =
    some argumentDisplay := rfl

private abbrev argumentParameters := argumentDisplay.projection.thenMap ordinaryArgument.prior

private abbrev argumentErase : Map argumentDisplay.total argumentScope.total := argumentDisplay.projection.thenMap ordinaryArgument.value

private theorem argument_square :
    argumentParameters.thenMap beforeErase = argumentErase.thenMap argumentWeakening.map :=
  congrArg argumentDisplay.projection.thenMap ordinaryArgument.agrees.symm

private def shownFirst : CheckedCode host argumentErase (.variable 3) :=
  firstCode.weaken argumentWeakening argumentParameters argument_square

private def shownNext : CheckedCode host argumentErase (.variable 1) :=
  nextCode.weaken argumentWeakening argumentParameters argument_square

private abbrev resultValue := genericValue resultType argumentErase

private def resultFamily :=
  SignatureKaposiKovacsDisplayedCodeIdentityCompiler.display argumentErase innerFirst innerNext resultValue
    shownFirst.witness shownNext.witness

private def functionFamily : Formed (FieldContext functionType beforeErase) :=
  .large ((⟨argumentDisplay, resultFamily⟩ : ContextualData (Term.named functionValue.value)).displayed)

private def functionStep : Step (host := host) functionType beforeErase :=
  ⟨functionFamily, beforeFunction.compiled.locals.bind functionFamily none⟩

private theorem terminal_accepted :
    fromCodes noOtherCodes inner_first_read inner_next_read
      ((rules noOtherCodes (fromCodes noOtherCodes)).enterPositive firstCode.checked beforeFunction.compiled.locals ordinaryArgument
        argumentDisplay) resultValue = some resultFamily := rfl

/-- The ordinary compiler checks the endpoint-dependent path type at
the recursively opened positive argument. -/
theorem function_accepted : compileField noOtherCodes (fromCodes noOtherCodes) beforeFunction.compiled.locals
    (Recipe.ofDerives recipe.derives) = some functionStep := by
  rw (config := { transparency := .default }) [recipe.ofDerives_replay recipe.derives]
  unfold compileField
  change ((((rules noOtherCodes (fromCodes noOtherCodes)).display recipe beforeFunction.compiled.locals
    functionValue)).map _) = _
  simp only [recipe, Rules.display]
  have atDomain : (rules noOtherCodes (fromCodes noOtherCodes)).decoded firstCode.checked
      beforeFunction.compiled.locals ordinaryArgument = some argumentDisplay := argument_read
  rw (config := { transparency := .default }) [atDomain]
  change (Option.map _ (fromCodes noOtherCodes inner_first_read inner_next_read
    ((rules noOtherCodes (fromCodes noOtherCodes)).enterPositive firstCode.checked beforeFunction.compiled.locals
      ordinaryArgument argumentDisplay) resultValue)).map _ = some functionStep
  rw (config := { transparency := .default }) [terminal_accepted]
  rfl

def program :=
  beforeFunction.installWith noOtherCodes (fromCodes noOtherCodes) recipe.derives function_accepted

private abbrev afterScope := beforeScope.bind functionType
private abbrev afterErase := fieldErase functionFamily

theorem signature_checks :
    SignatureKaposiKovacsSyntax.checkSignature host initial
      [.typeUniverse, .decode (.variable 0), .typeUniverse, functionSource] = some program.fields.finish :=
  program.fields.checks

private def startCode : CheckedCode host afterErase (.variable 3) :=
  firstCode.weaken (ScopeWeakening.bind beforeScope functionType) (fieldPrefix functionFamily) (field_commutes functionFamily)

private def endpointCode : CheckedCode host afterErase (.variable 1) :=
  nextCode.weaken (ScopeWeakening.bind beforeScope functionType) (fieldPrefix functionFamily) (field_commutes functionFamily)

private theorem start_code_name :
    startCode.code.name = (ScopeWeakening.bind beforeScope functionType).map.thenMap firstCode.code.name :=
  (Classical.choose_spec ((ScopeWeakening.bind beforeScope functionType).variable_code firstCode.checked)).2

private theorem endpoint_code_name :
    endpointCode.code.name = (ScopeWeakening.bind beforeScope functionType).map.thenMap nextCode.code.name :=
  (Classical.choose_spec ((ScopeWeakening.bind beforeScope functionType).variable_code nextCode.checked)).2

private def methodBeforePath : Reading host beforeErase (.variable 1) :=
  observedPoint.weakenVariable (ScopeWeakening.bind previous .universeType)
    (fieldPrefix universeStep.family) (field_commutes universeStep.family)

private def actualMethod : Reading host afterErase (.variable 2) :=
  methodBeforePath.weakenVariable (ScopeWeakening.bind beforeScope functionType)
    (fieldPrefix functionFamily) (field_commutes functionFamily)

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
  exact (congrArg (ScopeWeakening.bind beforeScope functionType).map.thenMap before).trans start_code_name.symm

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

private abbrev history := program.accepted

private abbrev firstErase := fieldErase (universeDisplay initial start)
private def oldAnnotation : CheckedCode host firstErase (.variable 0) := CheckedCode.ofUniverse start
private def oldLocals : Locals host firstErase := (Locals.empty (host := host) (over := start)).bindUniverse

private def oldPointStep := canonicalStep oldAnnotation oldLocals

private theorem old_point_accepted :
    compileField noOtherCodes noCodeIdentities oldLocals (Recipe.ofDerives (.decode oldAnnotation.checked)) = some oldPointStep :=
  compileField_expected oldAnnotation noOtherCodes noCodeIdentities oldLocals rfl

private def pointTail : Fields host previous [.typeUniverse, functionSource] :=
  .extend .universeType (.typeUniverse previous) (.extend functionType recipe.derives (.empty _))

private def pointDisplay : DisplayedFields pointTail erase :=
  .extend universeStep.family (.extend functionFamily (.empty _))

private def pointReference : FieldSuffix (host := host) noOtherCodes noCodeIdentities afterScope functionFamily.total afterErase :=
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



private def terminalShape : Shape host argumentScope (.codeIdentity (.variable 3) (.variable 1)) resultType :=
  .identity inner_first_read inner_next_read

private def functionShape : Shape host beforeScope functionSource functionType :=
  .positive firstCode.checked terminalShape

private def terminalCanonical : CanonicalDisplay resultValue resultFamily :=
  ⟨shownFirst.witness, shownNext.witness, rfl⟩

private def terminalPlan : Plan terminalShape resultValue :=
  .identity resultFamily (some terminalCanonical)

private def functionPlan : Plan functionShape functionValue :=
  .positive firstCode.witness terminalPlan

private abbrev argumentLocals : Locals host (scope := argumentScope) argumentErase :=
  (rules noOtherCodes (fromCodes noOtherCodes)).enterPositive firstCode.checked beforeFunction.compiled.locals
    ordinaryArgument argumentDisplay

private theorem terminal_plan_reads :
    Plan.read noOtherCodes (fromCodes noOtherCodes) terminalShape argumentLocals resultValue = some terminalPlan := by
  change (SignatureKaposiKovacsDisplayedCodePathField.readTerminal inner_first_read inner_next_read resultValue
    noOtherCodes (fromCodes noOtherCodes) argumentLocals).map (fun pair => Plan.identity (readFirst := inner_first_read) (readNext := inner_next_read) (value := resultValue) pair.1 pair.2) = _
  rw [readTerminal_replays inner_first_read inner_next_read resultValue noOtherCodes argumentLocals
    (left := shownFirst.witness) (right := shownNext.witness) rfl rfl]
  rfl

private theorem function_plan_reads :
    Plan.read noOtherCodes (fromCodes noOtherCodes) functionShape beforeFunction.compiled.locals functionValue =
      some functionPlan := by
  simp only [functionShape, Plan.read, Option.bind_eq_bind]
  change (Plan.read noOtherCodes (fromCodes noOtherCodes) terminalShape argumentLocals resultValue).map _ = _
  rw [terminal_plan_reads]
  rfl

private def afterTail : Fields host afterScope [] := .empty _
private def afterDisplay : DisplayedFields afterTail afterErase := .empty _

private def functionReference : FieldSuffix (host := host) noOtherCodes (fromCodes noOtherCodes)
    afterScope functionFamily.total afterErase :=
  ⟨⟨beforeScope, _, beforeErase, beforeFunction.compiled.locals, functionSource, functionType,
    recipe.derives, functionStep, function_accepted⟩, [], afterTail, afterDisplay, rfl, rfl, HEq.rfl⟩

private def fnRoot : Cursor functionPlan afterErase (.variable 0) :=
  rootCursor functionPlan afterTail afterDisplay

private def operandSource : Source actualMethod firstCode.code fnRoot.change :=
  ⟨method_ordinary_name.trans start_code_name⟩

private def operandInput : PositiveInput host firstCode.code fnRoot.change (.variable 2) :=
  ⟨actualMethod.lexical, actualMethod.checked, actualMethod.ordinaryCode, actualMethod.ordinaryMember, actualMethod.erases,
    operandSource.member, operandSource.converted⟩

private abbrev operandSite := fnRoot.positiveSite operandInput
private abbrev operandDomain := Domain.ofValue ordinaryArgument firstCode.witness

private theorem site_prior :
    operandSite.thenMap operandDomain.parameters = fieldPrefix functionFamily :=
  Map.equal_of_apply_eq fun _ => rfl

private theorem operand_matches : Matches (reading := actualMethod) operandDomain operandSite :=
  (congrArg (PredicateAt.ofWitness firstCode.witness) site_prior).trans (show _ = actualMethod.predicateAt from rfl)

private def liftedOperand : operandDomain.Lift operandSite :=
  lift operandDomain operandSource operandSite (fnRoot.positive_site_read operandInput) operand_matches

def proofSource : RawTerm := .positiveApply (.variable 0) (.variable 2)

private def finalCursor : Cursor terminalPlan afterErase proofSource :=
  fnRoot.positiveStep operandInput liftedOperand

def applied : SignatureKaposiKovacsDisplayedCodePathField.DeclaredPath (host := host) (over := afterErase) proofSource :=
  finalCursor.finishPath

private theorem applied_parameters :
    finalCursor.change.thenMap argumentWeakening.map = fnRoot.change :=
  Map.equal_of_apply_eq (operandInput.argument_over)

private theorem lower_converts :
    host.identity.converts applied.native.codeIdentity.first startCode.code.name := by
  let changed := finalCursor.change
  have opened : innerFirst.name = argumentWeakening.map.thenMap firstCode.code.name :=
    (Classical.choose_spec (argumentWeakening.variable_code firstCode.checked)).2
  exact (congrArg changed.thenMap opened).trans
    ((congrArg (fun map => map.thenMap firstCode.code.name) applied_parameters).trans start_code_name.symm)

private theorem upper_converts :
    host.identity.converts applied.native.codeIdentity.next endpointCode.code.name := by
  let changed := finalCursor.change
  have opened : innerNext.name = argumentWeakening.map.thenMap nextCode.code.name :=
    (Classical.choose_spec (argumentWeakening.variable_code nextCode.checked)).2
  exact (congrArg changed.thenMap opened).trans
    ((congrArg (fun map => map.thenMap nextCode.code.name) applied_parameters).trans endpoint_code_name.symm)

private theorem result_argument :
    (finalCursor.displayed.thenMap resultFamily.projection).thenMap resultValue.prior = liftedOperand.name := by
  have reads := fnRoot.positive_step_argument operandInput liftedOperand
  exact (congrArg (fun map => map.thenMap resultValue.prior) reads).trans (Map.equal_of_apply_eq fun _ => rfl)

private theorem read_prefix :
    liftedOperand.name.thenMap argumentParameters = fieldPrefix functionFamily :=
  (congrArg (fun map => map.thenMap ordinaryArgument.prior) liftedOperand.over).trans site_prior

private theorem lower_display :
    applied.face false = promotedPoint startCode :=
  (congrArg (fun map => map.thenMap (promoteWitness shownFirst.witness)) result_argument).trans
    (congrArg (fun map => map.thenMap (promoteWitness firstCode.witness)) read_prefix)

private theorem upper_display :
    applied.face true = promotedPoint endpointCode :=
  (congrArg (fun map => map.thenMap (promoteWitness shownNext.witness)) result_argument).trans
    (congrArg (fun map => map.thenMap (promoteWitness nextCode.witness)) read_prefix)

def appliedInput : PathInput startCode endpointCode proofSource :=
  applied.toInput startCode endpointCode lower_converts upper_converts lower_display

theorem applied_input_reads : applied.checkInput startCode endpointCode = some appliedInput :=
  applied.checkInput_replays startCode endpointCode lower_converts upper_converts lower_display upper_display

def written : RawTerm := .codeJ (.variable 3) (.variable 5) (.variable 2) (.variable 1) proofSource

theorem actual_applied_path_j :
    ∃ result : Reading host afterErase written,
      readJ startCode inheritedBody actualMethod endpointCode appliedInput = some result ∧
        RawTerm.elaborate host afterScope written = some result.lexical := by
  have present : (readJ startCode inheritedBody actualMethod endpointCode appliedInput).isSome :=
    (read_j_replays startCode inheritedBody actualMethod endpointCode appliedInput checkedMotive).symm ▸
      checkedMotive.read_j_accepts endpointCode appliedInput
  obtain ⟨result, found⟩ := Option.isSome_iff_exists.mp present
  exact ⟨result, found, read_j_checks startCode inheritedBody actualMethod endpointCode appliedInput found⟩

private theorem reference_code_declines : functionReference.openCodeStage = none := by
  unfold FieldSuffix.openCodeStage
  dsimp only [functionReference]
  simp only [recipe.ofDerives_replay recipe.derives, recipe,
    SignatureKaposiKovacsDisplayedMixedSpine.Shape.ofRecipe, Option.map_none]
  rfl

private theorem reference_member_opens :
    functionReference.openMemberStage = some (MemberStage.ofCursor fnRoot) := by
  unfold FieldSuffix.openMemberStage FieldSuffix.withDecodedSpine
  dsimp only [functionReference]
  simp only [recipe.ofDerives_replay recipe.derives, recipe, Shape.ofRecipe, Option.map_some]
  dsimp only [Option.bind]
  have read : Plan.read noOtherCodes (fromCodes noOtherCodes) functionShape beforeFunction.compiled.locals functionValue =
      some functionPlan := function_plan_reads
  split
  · rename_i missing
    cases read.symm.trans missing
  · rename_i chosen found
    have same := Option.some.inj (found.symm.trans read)
    subst chosen
    rfl

private theorem reference_opens :
    functionReference.openRecursiveStage = some (.decoded (MemberStage.ofCursor fnRoot)) := by
  unfold FieldSuffix.openRecursiveStage
  rw [reference_code_declines, reference_member_opens]
  rfl

private theorem function_root : history.roots 0 = some (.decoded (MemberStage.ofCursor fnRoot)) := by
  unfold History.roots
  have present : 0 < program.written.length := by change 0 < 4; decide
  rw (config := { transparency := .default }) [dite_eq_left present]
  exact reference_opens

private theorem stage_applies : (MemberStage.ofCursor fnRoot).positive actualMethod =
    some (MemberStage.ofCursor finalCursor) := by
  unfold MemberStage.positive
  dsimp only [MemberStage.ofCursor, functionPlan]
  rw [Source.check_exact operandSource]
  change (SignatureKaposiKovacsDisplayedRecursiveArgument.runLift operandDomain operandSource operandSite
    (fnRoot.positive_site_read operandInput)).map _ = _
  rw [run_lift_exact operandDomain operandSource operandSite (fnRoot.positive_site_read operandInput) operand_matches]
  rfl

private theorem stage_finishes :
    (Stage.decoded (MemberStage.ofCursor finalCursor)).finishCodePath = some applied := rfl

/-- The default recursive operand reader follows the compiled positive
cut and returns the native and displayed path of that actual application. -/
theorem applied_path_reads :
    history.appliedCodePath proofSource = some applied := by
  unfold History.appliedCodePath readCodePathWith
  let betas : MemberBetas host (scope := afterScope) afterErase := history.proofMotiveReads
  let calls : MemberJs host (scope := afterScope) afterErase := history.proofMotiveCalls
  let codeRules : CodeRules host (scope := afterScope) afterErase := history.codeMotiveRules
  have head :
      (evaluateWith history.roots history.atomCodes history.members betas (.variable 0) calls codeRules).bind Readback.asStage =
        some (.decoded (MemberStage.ofCursor fnRoot)) := by
    change ((((history.atomCodes (.variable 0)).map Readback.code).orElse
      (fun _ => (history.members (.variable 0)).map Readback.member)).orElse
        (fun _ => (history.roots 0).map Readback.stage)).bind Readback.asStage = _
    rw [function_root]
    rfl
  have operand := method_operand betas calls codeRules
  unfold readMemberWith at operand
  have cut : Stage.positive (.decoded (MemberStage.ofCursor fnRoot)) actualMethod =
      some (.decoded (MemberStage.ofCursor finalCursor)) :=
    congrArg (fun stage => stage.map Stage.decoded) stage_applies
  let run := evaluateWith history.roots history.atomCodes history.members betas
    (.positiveApply (.variable 0) (.variable 2)) calls codeRules
  change (run.bind Readback.asCodePath).orElse _ = _
  suffices found : run.bind Readback.asCodePath = some applied by
    rw [found]
    rfl
  unfold run
  rw (config := { transparency := .default }) [evaluateWith.eq_3]
  simp only [Option.bind_eq_bind, head, Option.bind_some, operand, Option.pure_def]
  change (((Stage.positive (.decoded (MemberStage.ofCursor fnRoot)) actualMethod).bind
    (fun result => some (Readback.stage result))).orElse _).bind Readback.asCodePath = _
  rw (config := { transparency := .default }) [cut] <;> exact stage_finishes

private theorem atomic_declines : history.codePathInput startCode endpointCode proofSource = none :=
  history.codePathInput_application startCode endpointCode (Or.inr ⟨.variable 0, .variable 2, rfl⟩)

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

private theorem ordinary_declines :
    readMember history.roots history.atomCodes history.members written = none := by
  unfold readMember evaluate
  rw [written, evaluateWith]
  simp only [SignatureKaposiKovacsDisplayedRecursiveAtoms.noCodeRules, Option.bind_eq_bind,
    Option.bind_none, Option.bind_fun_none, Option.orElse_none]
  rfl


set_option maxHeartbeats 1500000 in
/-- The default reader checks J on the path computed by f(x) and
replays the original native term in that same scope. -/
theorem actual_history_applied_path_j :
    ∃ result : Reading host afterErase written,
      history.memberExpression written = some result ∧
        RawTerm.elaborate host afterScope written = some result.lexical := by
  obtain ⟨result, computed, native⟩ := actual_applied_path_j
  let betas : MemberBetas host (scope := afterScope) afterErase := history.proofMotiveReads
  let calls : MemberJs host (scope := afterScope) afterErase := history.proofMotiveCalls
  let codeRules : CodeRules host (scope := afterScope) afterErase := history.codeMotiveRules
  have selected := history.codeMotiveCallsWith_ofApplied startCode actualMethod endpointCode history_opened_body
    atomic_declines (fun _ => history.appliedCodePath proofSource) applied_path_reads applied_input_reads computed
  exact ⟨result, history.memberExpression_ofCodeJWith ordinary_declines (start_operand betas calls codeRules)
    (method_operand betas calls codeRules) (endpoint_operand betas calls codeRules) selected, native⟩

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCodePathApplicationExample
