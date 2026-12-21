import CubicalSignatureKaposiKovacsDisplayedCodePathField
import CubicalSignatureKaposiKovacsDisplayedProgressiveRecursive
import CubicalSignatureKaposiKovacsDisplayedDecodedSpineRuntime
import CubicalSignatureKaposiKovacsDisplayedRecursiveAtomsRuntime
import CubicalSignatureKaposiKovacsDisplayedRecursiveJExample
import CubicalPresheafNatElimination

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedExternalCodePathExample

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (fieldErase fieldPrefix field_commutes DisplayedFields)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example (initial start)
open SignatureKaposiKovacsDisplayedUniverse (universeDisplay)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode CodeWitness Locals ScopeWeakening)
open SignatureKaposiKovacsDisplayedLocalCompiler (Step compileField noOtherCodes noCodeIdentities evaluatedCode rules)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe fieldValue)
open SignatureKaposiKovacsDisplayedCodeIdentityCompiler (fromCodes display)
open SignatureKaposiKovacsDisplayedCompilationTrace (State History FieldSuffix)
open SignatureKaposiKovacsDisplayedDerivedMember (canonicalStep compileField_expected)
open SignatureKaposiKovacsDisplayedExternal (sourceDomain arguments retain)
open SignatureKaposiKovacsDisplayedDecodedSpine (Shape Plan Cursor rootCursor Reading)
open SignatureKaposiKovacsDisplayedMixedSpine.Shape (externalNext)
open SignatureKaposiKovacsDisplayedCodePathField (CanonicalDisplay DeclaredPath readTerminal readTerminal_replays)
open SignatureKaposiKovacsDisplayedNestedDerivedApplication (Input original_argument_at)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive
  (PathInput openedErase shownCode methodCode method_code_evaluates Checked atReflexivity
   at_reflexivity_predicate evaluation_fits method_native_read readJ read_j_replays read_j_checks)
open SignatureKaposiKovacsDisplayedVaryingJ
  (binder displayedPointed universalPredicates evaluateUniversal_promote evaluate_universal_agrees)
open SignatureKaposiKovacsDisplayedCodeMotiveScope (motiveParameter opening_square opening openedCodeReads readOpened)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead)
open SignatureKaposiKovacsDisplayedRecursiveArgument (MemberStage Stage predicate_agreement)
open SignatureKaposiKovacsDisplayedOlderPositive (Point PredicateAt)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsDisplayedCodeScopes (Environment)
open SignatureKaposiKovacsDisplayedRecursiveAtoms
  (MemberBetas MemberJs CodeRules Readback readCode readMember readCodeWith readMemberWith readCodePathWith
   evaluate evaluateWith)
open SignatureKaposiKovacsDisplayedVaryingJ (promotedPoint)
open SignatureExternalProducts (Argument)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureLargeFormations (Formed)
open SignatureKaposiKovacsDisplayedVaryingJ (promoteWitness)

noncomputable section

private def natFamily (X : Context.{0}) : Fibrant.{1,0} X :=
  PresheafNat.fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩

private theorem nat_pull {X Y : Context.{0}} (map : Map Y X) :
    (natFamily X).reindex map = natFamily Y :=
  PresheafNat.fibrantNat.reindex_compose _ _

private def numeral (X : Context.{0}) (n : Nat) : Argument (natFamily X) :=
  ⟨Term.named ⟨fun point => ⟨point, n⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def host : Host.{0} where
  external := {
    type := fun X token => if token = 2 then some (natFamily X) else none
    term := fun X token => if token ≤ 9 then some ⟨natFamily X, numeral X token⟩ else none }
  identity := SignatureKaposiKovacsDisplayedRecursiveJ.Example.host.identity
  smallProduct := fun _ _ => none

private abbrev locals : Locals host start := Locals.empty
private def entry : State locals := State.empty _

private def sort : Step (host := host) .universeType start :=
  ⟨universeDisplay initial start, locals.bindUniverse⟩

private theorem sort_accepted :
    compileField noOtherCodes noCodeIdentities locals (Recipe.ofDerives (.typeUniverse initial)) = some sort :=
  (Recipe.universeType (host := host) initial).ofDerives_replay (.typeUniverse initial) ▸ rfl

private def initialState := entry.installWith noOtherCodes noCodeIdentities (.typeUniverse initial) sort_accepted

private def annotation : CheckedCode host (fieldErase sort.family) (.variable 0) :=
  CheckedCode.ofUniverse start

private def pointStep := canonicalStep annotation sort.locals

private theorem point_accepted :
    compileField noOtherCodes noCodeIdentities sort.locals (Recipe.ofDerives (.decode annotation.checked)) = some pointStep :=
  compileField_expected annotation noOtherCodes noCodeIdentities sort.locals rfl

private def pointState := initialState.installWith noOtherCodes noCodeIdentities (.decode annotation.checked) point_accepted

private abbrev pointScope := (initial.bind .universeType).bind (.decoded annotation.code)
private abbrev pointErase := fieldErase pointStep.family

private def universeStep : Step (host := host) (.universeType (Γ := pointScope.total)) pointErase :=
  ⟨universeDisplay pointScope pointErase, pointState.compiled.locals.bindUniverse⟩

private theorem universe_accepted :
    compileField noOtherCodes noCodeIdentities pointState.compiled.locals (Recipe.ofDerives (.typeUniverse pointScope)) =
      some universeStep :=
  (Recipe.universeType (host := host) pointScope).ofDerives_replay (.typeUniverse pointScope) ▸ rfl

private def beforeFunction := pointState.installWith noOtherCodes noCodeIdentities (.typeUniverse pointScope) universe_accepted
private abbrev beforeScope := pointScope.bind .universeType
private abbrev beforeErase := fieldErase universeStep.family
private abbrev externalDomain := natFamily beforeScope.base
private abbrev externalScope := beforeScope.underExternal externalDomain

private def pointCode : CheckedCode host pointErase (.variable 1) :=
  annotation.weaken (ScopeWeakening.bind (initial.bind .universeType) (.decoded annotation.code))
    (fieldPrefix pointStep.family) (field_commutes pointStep.family)

private def firstCode : CheckedCode host beforeErase (.variable 2) :=
  pointCode.weaken (ScopeWeakening.bind pointScope .universeType)
    (fieldPrefix universeStep.family) (field_commutes universeStep.family)

private def nextCode : CheckedCode host beforeErase (.variable 0) :=
  CheckedCode.ofUniverse pointErase

private theorem first_local : beforeFunction.compiled.locals 2 = some firstCode := rfl
private theorem next_local : beforeFunction.compiled.locals 0 = some nextCode := rfl

private abbrev externalWeakening := ScopeWeakening.external beforeScope externalDomain
private abbrev ordinaryDomain := (sourceDomain beforeScope externalDomain)

private abbrev initialArgument := arguments beforeScope externalDomain beforeErase
private abbrev initialLift := retain beforeScope externalDomain beforeErase

private def initialFirst : CheckedCode host (scope := externalScope) initialLift.value (.variable 2) :=
  firstCode.weaken externalWeakening initialArgument.family.projection (Map.equal_of_apply_eq initialLift.over).symm

private def initialNext : CheckedCode host (scope := externalScope) initialLift.value (.variable 0) :=
  nextCode.weaken externalWeakening initialArgument.family.projection (Map.equal_of_apply_eq initialLift.over).symm

private abbrev bodyFormation := TypeForm.codeIdentity initialFirst.code initialNext.code
private abbrev functionFormation := TypeForm.externalProduct ordinaryDomain bodyFormation

def functionSource : RawType := .externalProduct 2 (.codeIdentity (.variable 2) (.variable 0))

private theorem domain_found : host.external.type beforeScope.base 2 = some externalDomain := rfl

private theorem functionDerives : RawType.Derives host beforeScope functionSource functionFormation :=
  .externalProduct domain_found (.codeIdentity initialFirst.checked initialNext.checked)

private def functionCoordinate := fieldValue functionFormation beforeErase
private abbrev bodyCoordinate := externalNext functionCoordinate
private abbrev chosenArgument := arguments beforeScope externalDomain (functionCoordinate.prior.thenMap beforeErase)
private abbrev chosenLift := retain beforeScope externalDomain (functionCoordinate.prior.thenMap beforeErase)
private abbrev chosenPrefix := chosenArgument.family.projection.thenMap functionCoordinate.prior
private theorem chosenSquare :
    chosenPrefix.thenMap beforeErase = chosenLift.value.thenMap ordinaryDomain.family.projection :=
  (Map.equal_of_apply_eq chosenLift.over).symm

private def enteredFirst : CheckedCode host (scope := externalScope) chosenLift.value (.variable 2) :=
  firstCode.weaken externalWeakening chosenPrefix chosenSquare

private def enteredNext : CheckedCode host (scope := externalScope) chosenLift.value (.variable 0) :=
  nextCode.weaken externalWeakening chosenPrefix chosenSquare

private theorem entered_first_name : enteredFirst.code = initialFirst.code :=
  Option.some.inj (enteredFirst.checked.symm.trans initialFirst.checked)

private theorem entered_next_name : enteredNext.code = initialNext.code :=
  Option.some.inj (enteredNext.checked.symm.trans initialNext.checked)

private def enteredLocals := beforeFunction.compiled.locals.weaken externalWeakening chosenPrefix chosenSquare

private theorem entered_first_local :
    enteredLocals 2 = some enteredFirst := by
  change beforeFunction.compiled.locals.weaken externalWeakening chosenPrefix chosenSquare (2 + externalWeakening.offset) = _
  rw [Locals.weaken_lookup beforeFunction.compiled.locals externalWeakening chosenPrefix chosenSquare 2,
    first_local]
  rfl

private theorem entered_next_local :
    enteredLocals 0 = some enteredNext := by
  change beforeFunction.compiled.locals.weaken externalWeakening chosenPrefix chosenSquare (0 + externalWeakening.offset) = _
  rw [Locals.weaken_lookup beforeFunction.compiled.locals externalWeakening chosenPrefix chosenSquare 0,
    next_local]
  rfl

private def reindexWitness {P X : Context.{0}} (over : Map P X)
    {first next : Term X russellUniverse.{0}} (equal : first = next)
    (witness : CodeWitness (over.thenMap first.name)) : CodeWitness (over.thenMap next.name) :=
  equal ▸ witness

private theorem promote_reindex_witness {P X : Context.{0}} (over : Map P X)
    {first next : Term X russellUniverse.{0}} (equal : first = next)
    (witness : CodeWitness (over.thenMap first.name)) :
    promoteWitness (reindexWitness over equal witness) = promoteWitness witness := by
  cases equal
  rfl

private def firstWitness : CodeWitness (chosenLift.value.thenMap initialFirst.code.name) :=
  reindexWitness chosenLift.value entered_first_name enteredFirst.witness

private def nextWitness : CodeWitness (chosenLift.value.thenMap initialNext.code.name) :=
  reindexWitness chosenLift.value entered_next_name enteredNext.witness

private theorem first_found :
    evaluatedCode noOtherCodes enteredLocals initialFirst.checked = some firstWitness := by
  unfold evaluatedCode
  rw [show SignatureKaposiKovacsDisplayedLocalCompiler.selectCode noOtherCodes enteredLocals (.variable 2) = some enteredFirst
    from entered_first_local]
  rfl

private theorem next_found :
    evaluatedCode noOtherCodes enteredLocals initialNext.checked = some nextWitness := by
  unfold evaluatedCode
  rw [show SignatureKaposiKovacsDisplayedLocalCompiler.selectCode noOtherCodes enteredLocals (.variable 0) = some enteredNext
    from entered_next_local]
  rfl

private def bodyDisplay :=
  display (scope := externalScope) chosenLift.value initialFirst.code initialNext.code bodyCoordinate firstWitness nextWitness

private def functionFamily : Formed (SignatureKaposiKovacsDisplayedTelescope.FieldContext functionFormation beforeErase) :=
  Plan.externalFamily functionCoordinate bodyDisplay

private def functionStep : Step (host := host) functionFormation beforeErase :=
  ⟨functionFamily, beforeFunction.compiled.locals.bind functionFamily none⟩

private def functionRecipe : Recipe host beforeScope functionSource functionFormation :=
  .external domain_found (.identity initialFirst.checked initialNext.checked)

private theorem body_accepted :
    fromCodes noOtherCodes initialFirst.checked initialNext.checked enteredLocals bodyCoordinate = some bodyDisplay := by
  exact (SignatureKaposiKovacsDisplayedCodeIdentityCompiler.fromCodes_iff (scope := externalScope) chosenLift.value noOtherCodes
    initialFirst.checked initialNext.checked enteredLocals bodyCoordinate bodyDisplay).mpr
    ⟨firstWitness, nextWitness, first_found, next_found, rfl⟩

private theorem function_accepted :
    compileField noOtherCodes (fromCodes noOtherCodes) beforeFunction.compiled.locals (Recipe.ofDerives functionDerives) =
      some functionStep := by
  rw (config := { transparency := .default }) [show Recipe.ofDerives functionDerives = functionRecipe from
    eq_of_heq ((Recipe.ofDerives functionDerives).source_unique functionRecipe)]
  unfold compileField
  change (((rules noOtherCodes (fromCodes noOtherCodes)).display functionRecipe beforeFunction.compiled.locals
    functionCoordinate).map fun family => (⟨family, beforeFunction.compiled.locals.bind family none⟩ :
      Step (host := host) functionFormation beforeErase)) = _
  unfold functionRecipe
  change ((fromCodes noOtherCodes initialFirst.checked initialNext.checked enteredLocals bodyCoordinate).map _).map _ = _
  rw [body_accepted]
  rfl

/-- Both endpoint codes are inherited through an actual external natural
binder. The checked field records their lifted predicates. -/
def program :=
  beforeFunction.installWith noOtherCodes (fromCodes noOtherCodes) functionDerives function_accepted

theorem signature_checks :
    SignatureKaposiKovacsSyntax.checkSignature host initial
      [.typeUniverse, .decode (.variable 0), .typeUniverse, functionSource] = some program.fields.finish :=
  program.fields.checks

private def bodyShape : Shape host externalScope (.codeIdentity (.variable 2) (.variable 0)) bodyFormation :=
  .identity initialFirst.checked initialNext.checked

private def functionShape : Shape host beforeScope functionSource functionFormation :=
  .external domain_found bodyShape

private def canonicalBody : CanonicalDisplay bodyCoordinate bodyDisplay :=
  ⟨firstWitness, nextWitness, rfl⟩

private def bodyPlan : Plan bodyShape bodyCoordinate :=
  .identity bodyDisplay (some canonicalBody)

private def functionPlan : Plan functionShape functionCoordinate := .external bodyPlan

private theorem body_plan_reads :
    Plan.read noOtherCodes (fromCodes noOtherCodes) bodyShape enteredLocals bodyCoordinate = some bodyPlan := by
  change (readTerminal initialFirst.checked initialNext.checked bodyCoordinate noOtherCodes (fromCodes noOtherCodes)
    enteredLocals).map _ = _
  rw [readTerminal_replays initialFirst.checked initialNext.checked bodyCoordinate noOtherCodes enteredLocals first_found next_found]
  rfl

private theorem function_plan_reads :
    Plan.read noOtherCodes (fromCodes noOtherCodes) functionShape beforeFunction.compiled.locals functionCoordinate =
      some functionPlan := by
  change (Plan.read noOtherCodes (fromCodes noOtherCodes) bodyShape enteredLocals bodyCoordinate).map _ = _
  rw [body_plan_reads]
  rfl

private abbrev afterScope := beforeScope.bind functionFormation
private abbrev afterErase := fieldErase functionFamily

private def tail : Fields host afterScope [] := .empty _
private def shown : DisplayedFields tail afterErase := .empty _
private def functionCursor := rootCursor functionPlan tail shown

private def input : Input (host := host) afterScope (ordinaryDomain.reindex functionCursor.change) 4 where
  external := natFamily afterScope.base
  term := numeral afterScope.base 4
  read := rfl
  compares := (nat_pull afterScope.parameters).trans
    (((congrArg (fun family => family.reindex functionCursor.change) (nat_pull beforeScope.parameters)).trans
      (nat_pull functionCursor.change))).symm

def proofSource : RawTerm := .externalApply (.variable 0) 4
private def pathCursor : Cursor bodyPlan afterErase proofSource := functionCursor.externalStep input

/-- The actual application at numeral 4 determines a native cube
and both displayed endpoint predicates. -/
def selectedPath : DeclaredPath (host := host) (over := afterErase) proofSource := pathCursor.finishPath

theorem proof_elaborates :
    (RawTerm.elaborate host afterScope proofSource).bind SignatureLexicalTypeClosure.Value.eraseCore =
      some (.codePath selectedPath.native.codeIdentity
        ⟨Term.named selectedPath.native.codeProof, fun _ => rfl⟩) :=
  selectedPath.checked

private abbrev functionWeakening := ScopeWeakening.bind beforeScope functionFormation

private def startCode : CheckedCode host afterErase (.variable 3) :=
  firstCode.weaken functionWeakening (fieldPrefix functionFamily) (field_commutes functionFamily)

private def endpointCode : CheckedCode host afterErase (.variable 1) :=
  nextCode.weaken functionWeakening (fieldPrefix functionFamily) (field_commutes functionFamily)

private theorem argument_projects : pathCursor.change.thenMap ordinaryDomain.family.projection = functionCursor.change :=
  Map.equal_of_apply_eq fun entry => original_argument_at afterScope ordinaryDomain functionCursor.change input entry

private theorem lower_converts :
    host.identity.converts selectedPath.native.codeIdentity.first startCode.code.name := by
  change pathCursor.change.thenMap initialFirst.code.name = startCode.code.name
  have entered := (Classical.choose_spec (externalWeakening.variable_code firstCode.checked)).2
  have uncut := (Classical.choose_spec (functionWeakening.variable_code firstCode.checked)).2
  exact (congrArg pathCursor.change.thenMap entered).trans
    ((congrArg (fun map => map.thenMap firstCode.code.name) argument_projects).trans uncut.symm)

private theorem upper_converts :
    host.identity.converts selectedPath.native.codeIdentity.next endpointCode.code.name := by
  change pathCursor.change.thenMap initialNext.code.name = endpointCode.code.name
  have entered := (Classical.choose_spec (externalWeakening.variable_code nextCode.checked)).2
  have uncut := (Classical.choose_spec (functionWeakening.variable_code nextCode.checked)).2
  exact (congrArg pathCursor.change.thenMap entered).trans
    ((congrArg (fun map => map.thenMap nextCode.code.name) argument_projects).trans uncut.symm)

private theorem path_parameter :
    pathCursor.displayed.thenMap (bodyDisplay.projection.thenMap (bodyCoordinate.prior.thenMap chosenPrefix)) =
      fieldPrefix functionFamily := by
  have reads := functionCursor.external_step_prefix input
  exact congrArg (fun map => map.thenMap functionCoordinate.prior) reads

private theorem lower_display :
    selectedPath.face false = promotedPoint startCode := by
  change (pathCursor.displayed.thenMap (bodyDisplay.projection.thenMap bodyCoordinate.prior)).thenMap
    (promoteWitness firstWitness) = _
  rw [show promoteWitness firstWitness = promoteWitness enteredFirst.witness from
    promote_reindex_witness chosenLift.value entered_first_name enteredFirst.witness]
  change (pathCursor.displayed.thenMap (bodyDisplay.projection.thenMap (bodyCoordinate.prior.thenMap chosenPrefix))).thenMap
    (promoteWitness firstCode.witness) = (fieldPrefix functionFamily).thenMap (promoteWitness firstCode.witness)
  exact congrArg (fun map => map.thenMap (promoteWitness firstCode.witness)) path_parameter

private theorem upper_display :
    selectedPath.face true = promotedPoint endpointCode := by
  change (pathCursor.displayed.thenMap (bodyDisplay.projection.thenMap bodyCoordinate.prior)).thenMap
    (promoteWitness nextWitness) = _
  rw [show promoteWitness nextWitness = promoteWitness enteredNext.witness from
    promote_reindex_witness chosenLift.value entered_next_name enteredNext.witness]
  change (pathCursor.displayed.thenMap (bodyDisplay.projection.thenMap (bodyCoordinate.prior.thenMap chosenPrefix))).thenMap
    (promoteWitness nextCode.witness) = (fieldPrefix functionFamily).thenMap (promoteWitness nextCode.witness)
  exact congrArg (fun map => map.thenMap (promoteWitness nextCode.witness)) path_parameter

def appliedInput : PathInput startCode endpointCode proofSource :=
  selectedPath.toInput startCode endpointCode lower_converts upper_converts lower_display

theorem input_reads :
    selectedPath.checkInput startCode endpointCode = some appliedInput :=
  DeclaredPath.checkInput_replays startCode selectedPath endpointCode lower_converts upper_converts lower_display upper_display

private def observedPoint : Reading host pointErase (.variable 0) :=
  Reading.ofPoint (Point.fromSuffix (fieldErase sort.family) annotation.code annotation.witness
    (.empty _) (.empty _))

private def methodBeforeFunction : Reading host beforeErase (.variable 1) :=
  observedPoint.weakenVariable (ScopeWeakening.bind pointScope .universeType)
    (fieldPrefix universeStep.family) (field_commutes universeStep.family)

private def actualMethod : Reading host afterErase (.variable 2) :=
  methodBeforeFunction.weakenVariable functionWeakening (fieldPrefix functionFamily) (field_commutes functionFamily)

private theorem method_ordinary_name : actualMethod.ordinaryCode = startCode.code.name := by
  let step := ScopeWeakening.bind (initial.bind .universeType) (.decoded annotation.code)
  have pointName : observedPoint.ordinaryCode = pointCode.code.name :=
    (Classical.choose_spec (step.variable_code annotation.checked)).2.symm
  have before : methodBeforeFunction.ordinaryCode = firstCode.code.name :=
    (congrArg (ScopeWeakening.bind pointScope .universeType).map.thenMap pointName).trans
      (Classical.choose_spec ((ScopeWeakening.bind pointScope .universeType).variable_code pointCode.checked)).2.symm
  exact (congrArg functionWeakening.map.thenMap before).trans
    (Classical.choose_spec (functionWeakening.variable_code firstCode.checked)).2.symm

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

def written : RawTerm := .codeJ (.variable 3) (.variable 5) (.variable 2) (.variable 1) proofSource

/-- The actual external application supplies the full proof of a
universe equality to the native code eliminator. -/
theorem actual_external_path_j :
    ∃ result : Reading host afterErase written,
      readJ startCode inheritedBody actualMethod endpointCode appliedInput = some result ∧
        RawTerm.elaborate host afterScope written = some result.lexical := by
  have present : (readJ startCode inheritedBody actualMethod endpointCode appliedInput).isSome :=
    (read_j_replays startCode inheritedBody actualMethod endpointCode appliedInput checkedMotive).symm ▸
      checkedMotive.read_j_accepts endpointCode appliedInput
  obtain ⟨result, found⟩ := Option.isSome_iff_exists.mp present
  exact ⟨result, found, read_j_checks startCode inheritedBody actualMethod endpointCode appliedInput found⟩

private abbrev history := program.accepted

private def functionReference : FieldSuffix (host := host) noOtherCodes (fromCodes noOtherCodes)
    afterScope functionFamily.total afterErase :=
  ⟨⟨beforeScope, _, beforeErase, beforeFunction.compiled.locals, functionSource, functionFormation,
    functionDerives, functionStep, function_accepted⟩, [], tail, shown, rfl, rfl, HEq.rfl⟩

private theorem function_recipe_exact : Recipe.ofDerives functionDerives = functionShape.recipe :=
  eq_of_heq ((Recipe.ofDerives functionDerives).source_unique functionShape.recipe)

private theorem function_not_code :
    functionReference.openCodeStage = none := by
  unfold FieldSuffix.openCodeStage
  dsimp only [functionReference]
  rw [function_recipe_exact]
  rfl

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem function_opened :
    functionReference.openRecursiveStage = some (.decoded (MemberStage.ofCursor functionCursor)) := by
  unfold FieldSuffix.openRecursiveStage
  rw [function_not_code]
  simp only [Option.map_none, Option.orElse_none]
  unfold FieldSuffix.openMemberStage FieldSuffix.withDecodedSpine
  dsimp only [functionReference]
  rw [function_recipe_exact, Shape.of_recipe, Option.bind_some]
  split
  · rename_i rejected
    cases function_plan_reads.symm.trans rejected
  · rename_i plan accepted
    have same : plan = functionPlan := Option.some.inj (accepted.symm.trans function_plan_reads)
    subst plan
    rfl

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem source_root :
    history.roots 0 = some (.decoded (MemberStage.ofCursor functionCursor)) := by
  unfold History.roots
  have inRange : 0 < program.written.length := by decide
  rw (config := { transparency := .default }) [dite_eq_left inRange]
  exact function_opened

private theorem source_external_step :
    (Stage.decoded (MemberStage.ofCursor functionCursor)).external 4 =
      some (.decoded (MemberStage.ofCursor pathCursor)) := by
  change (((Input.find afterScope host (ordinaryDomain.reindex functionCursor.change) 4).map
    (fun selected => MemberStage.ofCursor (functionCursor.externalStep selected))).map Stage.decoded) = _
  rw [input.find_exact]
  rfl

theorem history_applied_path :
    history.appliedCodePath proofSource = some selectedPath := by
  unfold History.appliedCodePath readCodePathWith
  let run := evaluateWith history.roots history.atomCodes history.members history.proofMotiveReads
    (.externalApply (.variable 0) 4) history.proofMotiveCalls history.codeMotiveRules
  change (run.bind Readback.asCodePath).orElse _ = _
  suffices found : run.bind Readback.asCodePath = some selectedPath by
    rw [found]
    rfl
  unfold run
  rw [evaluateWith]
  have head : evaluateWith history.roots history.atomCodes history.members history.proofMotiveReads
      (.variable 0) history.proofMotiveCalls history.codeMotiveRules =
        some (.stage (.decoded (MemberStage.ofCursor functionCursor))) := by
    change ((((history.atomCodes (.variable 0)).map Readback.code).orElse
      (fun _ => (history.members (.variable 0)).map Readback.member)).orElse
      (fun _ => (history.roots 0).map Readback.stage)) = _
    have code : history.atomCodes (.variable 0) = none := rfl
    have member : history.members (.variable 0) = none := rfl
    rw [code, member, source_root]
    rfl
  simp only [Option.bind_eq_bind, head, Option.bind_some, Readback.asStage, Option.pure_def]
  rw (config := { transparency := .default }) [source_external_step]
  rfl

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


private def pointTail : Fields host pointScope [.typeUniverse, functionSource] :=
  .extend .universeType (.typeUniverse pointScope) (.extend functionFormation functionDerives (.empty _))

private def pointDisplay : DisplayedFields pointTail pointErase :=
  .extend universeStep.family (.extend functionFamily (.empty _))

private def pointReference : FieldSuffix (host := host) noOtherCodes noCodeIdentities afterScope functionFamily.total afterErase :=
  ⟨⟨initial.bind .universeType, _, fieldErase sort.family, sort.locals, .decode (.variable 0),
     .decoded annotation.code, .decode annotation.checked, pointStep, point_accepted⟩, _, pointTail, pointDisplay, rfl, rfl, HEq.rfl⟩

private def selectedPoint : Point (host := host) afterErase 2 :=
  Point.fromSuffix (fieldErase sort.family) annotation.code annotation.witness pointTail pointDisplay

private theorem point_field_reads :
    pointReference.decodedPoint (token := .variable 0) rfl = some selectedPoint :=
  FieldSuffix.decodedPoint_known annotation sort.locals pointTail pointDisplay point_accepted (found := rfl)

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
/-- Default history applies the declared external function at numeral 4
and supplies its native and displayed path to the written code eliminator. -/
theorem actual_history_external_path_j :
    ∃ result : Reading host afterErase written,
      history.memberExpression written = some result ∧
        RawTerm.elaborate host afterScope written = some result.lexical := by
  obtain ⟨result, computed, native⟩ := actual_external_path_j
  let betas : MemberBetas host (scope := afterScope) afterErase := history.proofMotiveReads
  let calls : MemberJs host (scope := afterScope) afterErase := history.proofMotiveCalls
  let rules : CodeRules host (scope := afterScope) afterErase := history.codeMotiveRules
  have none := history.codePathInput_application startCode endpointCode (Or.inl ⟨.variable 0, 4, rfl⟩)
  have selected := history.codeMotiveCallsWith_ofApplied startCode actualMethod endpointCode history_opened_body none
    (fun _ => history.appliedCodePath proofSource) history_applied_path input_reads computed
  exact ⟨result, history.memberExpression_ofCodeJWith ordinary_declines (start_operand betas calls rules)
    (method_operand betas calls rules) (endpoint_operand betas calls rules) selected, native⟩

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedExternalCodePathExample
