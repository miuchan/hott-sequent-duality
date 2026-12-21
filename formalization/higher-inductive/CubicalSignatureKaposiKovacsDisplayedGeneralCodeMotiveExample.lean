import CubicalSignatureKaposiKovacsDisplayedGeneralCodeMotive
import CubicalSignatureKaposiKovacsDisplayedCodeMotiveScope
import CubicalSignatureKaposiKovacsDisplayedRecursiveJExample
import CubicalSignatureKaposiKovacsDisplayedProgressiveRecursive

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedGeneralCodeMotiveExample

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Scope RawType RawTerm)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example (host initial start)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (DisplayedFields fieldErase fieldPrefix field_commutes)
open SignatureKaposiKovacsDisplayedLocalCodes (Locals CheckedCode ScopeWeakening)
open SignatureKaposiKovacsDisplayedLocalCompiler (Step compileField noOtherCodes noCodeIdentities)
open SignatureKaposiKovacsDisplayedCompilationTrace (State History FieldSuffix Trace)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsDisplayedUniverse (universeDisplay)
open SignatureKaposiKovacsDisplayedDerivedMember (formation canonicalStep compileField_expected weakenedDomain weakenedDomain_name)
open SignatureKaposiKovacsDisplayedOlderPositive (Point PredicateAt)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedVaryingJ (binder displayedPointed)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive
  (openedScope openedDisplay openedErase Checked check readBeta methodCode)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead readBased)
open SignatureKaposiKovacsDisplayedCodeMotiveScope (opening motiveParameter opening_square openedCodeReads readOpened)
open SignatureKaposiKovacsDisplayedCodeScopes (Environment)

noncomputable section

private def initialLocals : Locals host start := Locals.empty

private abbrev DeclarationState := State initialLocals

private def newUniverse (state : DeclarationState) : Step (host := host) .universeType state.compiled.display.total.erase :=
  ⟨universeDisplay state.fields.finish state.compiled.display.total.erase, state.compiled.locals.bindUniverse⟩

private theorem universe_compiles (state : DeclarationState) :
    compileField noOtherCodes noCodeIdentities state.compiled.locals (Recipe.ofDerives (.typeUniverse state.fields.finish)) =
      some (newUniverse state) :=
  (Recipe.universeType (host := host) state.fields.finish).ofDerives_replay (.typeUniverse state.fields.finish) ▸ rfl

private def appendUniverse (state : DeclarationState) : DeclarationState :=
  state.installWith noOtherCodes noCodeIdentities (.typeUniverse state.fields.finish) (universe_compiles state)

private def emptyState := State.empty initialLocals
private def one := appendUniverse emptyState
private def two := appendUniverse one

private abbrev firstScope := initial.bind .universeType
private abbrev firstErase := fieldErase (newUniverse emptyState).family
private abbrev secondScope := firstScope.bind .universeType
private abbrev secondErase := fieldErase (newUniverse one).family

private def originalA : CheckedCode host firstErase (.variable 0) := CheckedCode.ofUniverse start

private def olderA : CheckedCode host secondErase (.variable 1) :=
  originalA.weaken (ScopeWeakening.bind firstScope .universeType)
    (fieldPrefix (newUniverse one).family) (field_commutes (newUniverse one).family)

private def originalB : CheckedCode host secondErase (.variable 0) := CheckedCode.ofUniverse firstErase

private def methodField := canonicalStep originalB two.compiled.locals

private theorem method_field_accepts :
    compileField noOtherCodes noCodeIdentities two.compiled.locals (Recipe.ofDerives (.decode originalB.checked)) = some methodField :=
  compileField_expected originalB noOtherCodes noCodeIdentities two.compiled.locals rfl

/-- The actual compiled declarations are A : U, B : U and b : El B. -/
def program : DeclarationState :=
  two.installWith noOtherCodes noCodeIdentities (.decode originalB.checked) method_field_accepts

theorem signature_reads :
    SignatureKaposiKovacsSyntax.checkSignature host initial [.typeUniverse, .typeUniverse, .decode (.variable 0)] = some program.fields.finish :=
  program.fields.checks

private abbrev methodScope := secondScope.bind (formation originalB)
private abbrev methodErase := fieldErase methodField.family

def codeA : CheckedCode host methodErase (.variable 2) :=
  olderA.weaken (ScopeWeakening.bind secondScope (formation originalB)) (fieldPrefix methodField.family) (field_commutes methodField.family)

def codeB : CheckedCode host methodErase (.variable 1) := weakenedDomain originalB

private def emptyTail : Fields host methodScope [] := .empty _
private def emptyDisplay : DisplayedFields emptyTail methodErase := .empty _

private def nativePoint : Point (host := host) methodErase 0 :=
  Point.fromSuffix secondErase originalB.code originalB.witness emptyTail emptyDisplay

def actualMethod : Reading host methodErase (.variable 0) := Reading.ofPoint nativePoint

private abbrev codeBinder := binder codeA
private abbrev bodyScope := openedScope codeA
private abbrev bodyErase := openedErase codeA

/-- The opened body uses the weakened ordinary parameter, so it
retains the independent universe B through the endpoint and proof. -/
def bodyCode : CheckedCode host (scope := bodyScope) bodyErase (.variable 3) :=
  codeB.weaken (ScopeWeakening.motive methodScope codeBinder) (motiveParameter codeA) (opening_square codeA)

theorem body_name :
    bodyCode.code.name = codeBinder.forget.thenMap codeB.code.name :=
  (Classical.choose_spec ((ScopeWeakening.motive methodScope codeBinder).variable_code codeB.checked)).2

theorem body_specializes : codeBinder.refl.thenMap bodyCode.code.name = codeB.code.name :=
  (congrArg codeBinder.refl.thenMap body_name).trans (Map.equal_of_apply_eq fun _ => rfl)

private theorem method_type : actualMethod.ordinaryCode = codeB.code.name :=
  (weakenedDomain_name originalB).symm

private theorem method_synthesizes :
    (RawTerm.elaborate host methodScope (.variable 0)).bind Value.eraseCore =
      some (.member actualMethod.ordinaryCode actualMethod.ordinaryMember) :=
  Option.bind_eq_some_iff.mpr ⟨actualMethod.lexical, actualMethod.checked, actualMethod.erases⟩

private theorem native_exists : Nonempty (BasedRead host methodScope codeBinder (.variable 3) (.variable 0)) := by
  let method := Synthesized.member actualMethod.ordinaryCode actualMethod.ordinaryMember
  have fits : SignatureSurface.Binding.MethodPremise host.identity codeBinder bodyCode.code method :=
    method_type.trans body_specializes.symm
  obtain ⟨⟨data, inferred, converted⟩, prepared⟩ :=
    (SignatureSurface.Binding.motive_succeeds host.identity codeBinder bodyCode.code method).mpr fits
  exact ⟨⟨bodyCode.code, bodyCode.checked, method, method_synthesizes, data, inferred, converted, prepared⟩⟩

def actualMotive : BasedRead host methodScope codeBinder (.variable 3) (.variable 0) := Classical.choice native_exists

theorem native_motive_reads : readBased host methodScope codeBinder (.variable 3) (.variable 0) = some actualMotive :=
  actualMotive.replay

open SignatureKaposiKovacsDisplayedGeneralCodeMotive (shownCode method_code_evaluates read_beta_replays)
open SignatureKaposiKovacsDisplayedVaryingJ
  (promoteWitness evaluate_universal_agrees evaluateUniversal_promote)
open SignatureKaposiKovacsDisplayedRecursiveArgument (predicate_agreement)

private theorem method_fits :
    actualMethod.universal.thenMap Russell.decoded.projection = methodErase.thenMap codeB.code.name := by
  refine (congrArg (fun map => map.thenMap Russell.decoded.projection) actualMethod.universal_reads).trans ?_
  have atParameter : ((methodErase.thenMap actualMethod.term.name).thenMap
      (Russell.decoded.reindexFamilyMap actualMethod.code.name).value).thenMap Russell.decoded.projection =
      methodErase.thenMap actualMethod.ordinaryCode := by
    apply Map.equal_of_apply_eq
    intro d entry
    exact congrArg actualMethod.code.name.apply (actualMethod.atChange (methodErase.apply entry))
  exact atParameter.trans (congrArg methodErase.thenMap method_type)

private theorem reflected_predicate :
    (displayedPointed codeA).reflexivity.thenMap (shownCode codeA bodyCode) = promoteWitness codeB.witness :=
  Map.equal_of_apply_eq fun _ => rfl

private theorem expected_method_code :
    methodCode codeA bodyCode actualMotive =
      codeB.witness.apply (Map.identityMap methodField.family.total) actualMethod.universal method_fits :=
  (method_code_evaluates codeA bodyCode actualMethod actualMotive).trans
    ((evaluate_universal_agrees reflected_predicate rfl _ _).trans
      (evaluateUniversal_promote codeB.witness (Map.identityMap methodField.family.total) actualMethod.universal method_fits))

private theorem retained_predicate :
    actualMethod.predicateAt = PredicateAt.ofWitness codeB.witness (Map.identityMap methodField.family.total) := rfl

/-- The actual installed method occupies exactly the fibre computed
by specializing the earlier universe predicate at reflexivity. -/
theorem method_compatible : actualMethod.displayedCode = methodCode codeA bodyCode actualMotive := by
  have actual := (actualMethod.domain.witness.apply_substitute actualMethod.parameter actualMethod.domain.parameters
    actualMethod.domain.universal actualMethod.domain.universal_over).symm
  have same := predicate_agreement actualMethod.domain.witness codeB.witness
    (actualMethod.parameter.thenMap actualMethod.domain.parameters) (Map.identityMap methodField.family.total)
    actualMethod.universal actualMethod.universal retained_predicate rfl
    (congrArg actualMethod.parameter.thenMap actualMethod.domain.universal_over) method_fits
  exact actual.trans (same.trans expected_method_code.symm)

def selectedMotive : Checked codeA bodyCode actualMethod :=
  ⟨actualMotive, method_compatible⟩

theorem motive_checks : check codeA bodyCode actualMethod = some selectedMotive :=
  selectedMotive.replay

def writtenBeta : RawTerm := .codeBeta (.variable 2) (.variable 3) (.variable 0)

theorem displayed_beta_reads : readBeta codeA bodyCode actualMethod = some selectedMotive.beta :=
  read_beta_replays codeA bodyCode actualMethod selectedMotive

theorem native_beta_reads : RawTerm.elaborate host methodScope writtenBeta = some selectedMotive.beta.lexical :=
  selectedMotive.beta_checks

open BoundSides (CubeSub)

theorem displayed_beta_faces {d : Nat} (entry : methodField.family.total.At d) (side : Bool) :
    selectedMotive.displayed.family.family.total.restrict ((selectedMotive.betaFrame.encoded.apply entry).2.value)
      (CubeSub.close side) = (selectedMotive.displayed.totalMotive.betaLine.endpoint side).apply entry :=
  selectedMotive.beta_faces entry side

open SignatureKaposiKovacsDisplayedLocalCompiler (evaluatedCode)

theorem history_code_a : program.accepted.atomCodes (.variable 2) = some codeA := rfl

theorem history_code_b : program.accepted.atomCodes (.variable 1) = some codeB := rfl

private theorem opened_local_b (locals : Locals host methodErase)
    (selected : locals 1 = some codeB) :
    (locals.weaken (ScopeWeakening.motive methodScope codeBinder) (motiveParameter codeA) (opening_square codeA)) 3 = some bodyCode := by
  have read := locals.weaken_lookup (ScopeWeakening.motive methodScope codeBinder) (motiveParameter codeA) (opening_square codeA) 1
  rw [selected] at read
  exact read

private def methodReference : FieldSuffix (host := host) noOtherCodes noCodeIdentities methodScope _ methodErase :=
  ⟨⟨secondScope, _, secondErase, two.compiled.locals, .decode (.variable 0), .decoded originalB.code,
    .decode originalB.checked, methodField, method_field_accepts⟩, _, emptyTail, emptyDisplay, rfl, rfl, HEq.rfl⟩

theorem history_method : program.accepted.members (.variable 0) = some actualMethod := by
  have existsAt : 0 < program.written.length := by decide
  have chosen : evaluatedCode noOtherCodes two.compiled.locals originalB.checked = some originalB.witness := rfl
  have field := FieldSuffix.decodedPoint_known originalB two.compiled.locals emptyTail emptyDisplay method_field_accepts chosen
  have result := program.accepted.points_of_decodedPoint 0 existsAt (source := .variable 0)
    rfl (reference := methodReference) rfl rfl rfl field
  exact congrArg (fun value => value.map Reading.ofPoint) result

open SignatureKaposiKovacsDisplayedRecursiveAtoms (Readback readCode readMember evaluate evaluateWith)

private abbrev history := program.accepted

private def priorEnvironment : Environment host methodErase :=
  ⟨program.compiled.locals, readCode history.roots history.atomCodes history.members⟩

theorem opened_body_reads :
    readOpened codeA priorEnvironment history.roots history.members (.variable 3) = some bodyCode := by
  have found : openedCodeReads codeA priorEnvironment (.variable 3) = some bodyCode :=
    opened_local_b priorEnvironment.locals history_code_b
  change ((((openedCodeReads codeA priorEnvironment (.variable 3)).map Readback.code).orElse
    (fun _ => (((opening codeA).members history.members) (.variable 3)).map Readback.member)).orElse
      (fun _ => (((opening codeA).roots history.roots) 3).map Readback.stage)).bind Readback.asCode = _
  rw [found]
  rfl

theorem history_opened_body :
    history.readCodeMotiveBody codeA (.variable 3) = some bodyCode :=
  opened_body_reads

private theorem prior_code_reads :
    readCode history.roots history.atomCodes history.members (.variable 2) = some codeA := rfl

private theorem prior_method_reads :
    readMember history.roots history.atomCodes history.members (.variable 0) = some actualMethod := by
  change ((((history.atomCodes (.variable 0)).map Readback.code).orElse
    (fun _ => (history.members (.variable 0)).map Readback.member)).orElse
      (fun _ => (history.roots 0).map Readback.stage)).bind Readback.asMember = _
  rw [history_method]
  rfl

private theorem builtin_reader_declines :
    readMember history.roots history.atomCodes history.members writtenBeta = none := by
  have annotation := prior_code_reads
  have method := prior_method_reads
  unfold readCode evaluate at annotation
  unfold readMember evaluate at method
  unfold readMember evaluate
  rw [writtenBeta, evaluateWith]
  simp only [Option.bind_eq_bind, annotation, method]
  rfl

open SignatureKaposiKovacsDisplayedRecursiveAtoms
  (MemberBetas MemberJs CodeRules readCodeWith readMemberWith)

private theorem code_operand_with (betas : MemberBetas host methodErase) (calls : MemberJs host methodErase)
    (rules : CodeRules host methodErase) :
    readCodeWith history.roots history.atomCodes history.members betas (.variable 2) calls rules = some codeA :=
  prior_code_reads

private theorem method_operand_with (betas : MemberBetas host methodErase) (calls : MemberJs host methodErase)
    (rules : CodeRules host methodErase) :
    readMemberWith history.roots history.atomCodes history.members betas (.variable 0) calls rules = some actualMethod :=
  prior_method_reads

/-- Default history opens the previously declared universe and
combines it with the actual selected method in the general β rule. -/
theorem history_beta_reads :
    program.accepted.memberExpression writtenBeta = some selectedMotive.beta :=
  history.memberExpression_ofCodeBeta builtin_reader_declines
    (code_operand_with history.proofMotiveReads history.proofMotiveCalls history.codeMotiveRules)
    (method_operand_with history.proofMotiveReads history.proofMotiveCalls history.codeMotiveRules)
    rfl (history.codeMotiveBetas_ofOpened codeA actualMethod history_opened_body displayed_beta_reads)

end

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedGeneralCodeMotiveExample
