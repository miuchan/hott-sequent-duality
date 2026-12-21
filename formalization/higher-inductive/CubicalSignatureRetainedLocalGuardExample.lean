import CubicalSignatureGeneratedBasedMethods
import CubicalSignatureOutputGeneratedGuardDriver
import CubicalSignatureBasedJExample
import CubicalSignatureOrdinalRawCompiler
import CubicalSignatureConstructorObservation

namespace NatCubical.Glue.Sections.SignatureRetainedLocalGuardExample

open PrincipalMatching PrincipalMatching.DecodedConstructors
open ProfileCompiler ProfileCompiler.Independent
open AppendConstruction.AdaptiveSequential
open SignatureIdentityCompiler SignatureSurface SignatureLexicalTypeClosure
open SignatureGeneratedComputations SignatureBasedJReplay
open SignatureInferredParameters
open SignatureConstructorObservation (Chart)
open SignatureUnifiedSurface (InfinitaryEnvironment)
open SignatureComputationScopes (State)
open SignatureOutputInferredSites (Request)
open ConstructorOperands (Layout)
open FiniteRawScope (WrittenLayouts)
open DeclarativeRaw.Named (Names)
open LedgerIteration
open BoundSides (CubeSub)

noncomputable section

private abbrev sorts := UnboundedProfile.sorts
private abbrev chain := UnboundedProfile.chain
private def context : Context.{0} where
  At _ := PUnit
  restrict _ _ := PUnit.unit
  identity value := by cases value; rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

private def sortNames : Names Unit sorts.Obj where
  lookup _ := some ()
  denotes _ sort := () = sort
  exact _ _ := ⟨Option.some.inj, congrArg some⟩

private def diagram : Diagram sorts where
  carrier _ := PresheafNat.naturals
  arrow _ := Map.identityMap PresheafNat.naturals
  identity _ := rfl
  compose _ _ := by intros; rfl

private def sortEq : DecidableEq sorts.Obj := inferInstanceAs (DecidableEq Unit)
private def arrowEq (i k : sorts.Obj) : DecidableEq (sorts.Hom i k) := inferInstanceAs (DecidableEq Unit)

private def emptyTable : Table Unit Nat Unit PEmpty Unit where
  names := { lookup := fun _ => none, denotes := fun _ _ => False, exact := by simp }
  declare root := root.elim

private def emptyBody : Independent.Body (J := sorts) emptyTable where
  arguments name := name.1.elim
  IndexLaw _ _ := PEmpty
  index name := name.elim
  Identity := PEmpty
  identity name := name.elim

private def emptyLayouts : WrittenLayouts emptyBody where
  roots := Layout.empty
  binders root := root.elim
  indices := ⟨[], fun address => address.2.2.elim⟩
  cells := AdaptiveGuards.ArityLayout.cover Layout.empty

private def emptyCompilation := emptyLayouts.compile chain sortNames sortEq arrowEq

private theorem empty_accepts : emptyCompilation.isSome := by decide

private def earlier : Stage (VarLabel := Nat) (Token := Unit) chain sortNames sortEq :=
  ⟨PEmpty, Unit, emptyTable, emptyBody, emptyCompilation.get empty_accepts⟩

private def rows : earlier.Rows diagram where
  Row op := op.1.elim
  input {op} _ _ := op.1.elim
  output {op} _ := op.1.elim

private def current : SignatureDynamicComputationSource.State chain sortNames sortEq Nat Unit :=
  ⟨earlier, diagram, rows⟩

private def stagePrinting : SignatureOutputInheritedMethodReader.Printing earlier :=
  ⟨fun _ => (), fun _ => ()⟩

private abbrev registry : HeadResolution.Registry current.stage.compiled.headers.interleaved :=
  stagePrinting.registry earlier

private abbrev domains := current.stage.written.domains

private theorem full : FullTarget current.rows (domains.templates chain) where
  functional {op} := op.1.elim
  eligible {op} := op.1.elim
  reverse {op} := op.1.elim

private def identityHost : Host.{0} where
  lookup _ _ := none
  names _ _ _ := False
  lookup_exact _ _ _ := by simp
  converts := Eq
  decide _ _ := Classical.propDecidable _
  sound := id

private def localCompiler : SignatureUnifiedSurface.LocalCompiler.{0} :=
  ⟨identityHost, fun _ _ => none⟩

private abbrev chart : Chart PresheafNat.naturals := .member PresheafNat.natKan

private def readOperand (Γ : Context.{0}) {d : Nat} (entry : Synthesized Γ) :
    Option (PresheafNat.naturals.At d) := by
  classical
  exact if found : Nonempty (Γ.At d) then chart.read identityHost (Classical.choice found) entry else none

private def environment : InfinitaryEnvironment.{0,0} domains rows where
  localCompiler := localCompiler
  host Γ := ⟨readOperand Γ, fun entry value => readOperand Γ entry = some value,
    fun _ _ => Iff.rfl, fun op => op.1.elim⟩
  result _ op := op.1.elim

private def external : SignatureExternalProducts.Host.{0} :=
  ⟨localCompiler, fun _ _ => none, fun _ _ _ => none, fun _ _ => none⟩

private abbrev supply := SignatureCompleteTerms.Supplier.classical (Value := Value) registry environment
private abbrev adapter := SignatureCompleteSignature.termAdapter identityHost external
private abbrev output : SignatureCompleteTerms.OutputReader environment Value :=
  SignatureCompleteTerms.ordinaryOutput environment full adapter

private abbrev motiveCode (Γ : Context.{0}) :=
  SignatureInferredResultRealization.code PresheafNat.natKan Γ

private def seven (Γ : Context.{0}) : Map Γ PresheafNat.naturals :=
  ⟨fun _ => 7, fun _ _ => rfl⟩

private def nativeMethod : MemberAt (motiveCode context) :=
  SignatureInferredResultRealization.name PresheafNat.natKan (seven context)

private def start : Term context russellUniverse.{0} := Term.named (motiveCode context)
private abbrev atStart : Synthesized context := .code start
private abbrev retainedMethod : Synthesized context := .member (motiveCode context) nativeMethod
private abbrev locals : List (Value context) := [.core atStart, .core retainedMethod]
private abbrev state : State.{0} Value := ⟨context, locals⟩

private abbrev binder := Binder.codes start.name
private abbrev opened := SignatureLargeApplication.weakenTerm binder.forget start

private theorem constant_code {Γ Δ : Context.{0}} (change : Map Δ Γ) :
    change.thenMap (motiveCode Γ) = motiveCode Δ :=
  Map.equal_of_apply_eq fun _ => rfl

private theorem native_prepares :
    ∃ data, Binding.motive identityHost binder opened retainedMethod = some data ∧ data.1.code = opened.name := by
  have same : binder.refl.thenMap opened.name = motiveCode context :=
    Map.equal_of_apply_eq fun point => congrArg (motiveCode context).apply (binder.refl_over point)
  let method : MemberAt (binder.refl.thenMap opened.name) := same.symm ▸ nativeMethod
  have reads : identityHost.member (expected := binder.refl.thenMap opened.name) nativeMethod = some method :=
    (identityHost.member_eq_some nativeMethod method).mpr ⟨same.symm, rfl⟩
  unfold Binding.motive
  change ∃ data, (identityHost.member (expected := binder.refl.thenMap opened.name) nativeMethod).bind _ = _ ∧ _
  rw [reads]
  exact ⟨_, rfl, rfl⟩

private def prepared := Classical.choose native_prepares

private def beta : CheckedBetaWithOutput registry environment external full supply adapter output locals
    (.localVar 0) (.localVar 2) (.localVar 1)
    (.core (Binding.beta prepared.1 prepared.2.1 prepared.2.2)) :=
  ⟨⟨atStart, rfl, binder, rfl, opened, rfl, retainedMethod, rfl,
      prepared.1, prepared.2.1, prepared.2.2, (Classical.choose_spec native_prepares).1⟩, rfl⟩

private abbrev source : Occurrence registry := .jBeta (.localVar 0) (.localVar 2) (.localVar 1)
private abbrev reading : ReadingWithOutput environment external full supply adapter output locals source :=
  .computation beta

theorem written_beta_replays :
    SignatureCompleteTerms.elaborateWithOutput registry environment external full supply adapter output context locals
      (SignatureBasedJExample.rawBeta (registry := registry)) = some reading.lexicalValue :=
  reading.lexical_exact

private def resultCandidate : SignatureInferredResultSorts.Candidate sortNames diagram reading.binder.scope where
  token := ()
  sort := ()
  declared := rfl
  code := motiveCode _
  project := SignatureInferredResultRealization.projection PresheafNat.natKan _

private theorem motive_exact : reading.motive.code = resultCandidate.code :=
  (Classical.choose_spec native_prepares).2.trans (constant_code _)

private def classify (dimension : Nat) :
    Classifies (J := sorts) (SortLabel := Unit) (VarLabel := Nat) context :=
  fun _ _ _ _ core shape profile => core = retainedMethod ∧ shape = .literal () dimension ∧ profile = ((), dimension)

private def keep (_ : Nat) : Synthesized context → Bool
  | .member _ _ => true
  | _ => false

private def request (dimension : Nat) : Request sortNames diagram Nat state reading :=
  ⟨⟨0, PUnit.unit⟩, Labels.numeric, classify dimension, keep, inferInstanceAs (DecidableEq Unit), [resultCandidate]⟩

private def declaredSlot (dimension : Nat) :
    Unique sortNames (classify dimension) (PrefixState.empty (J := sorts) (VarLabel := Nat)) 1 retainedMethod :=
  ⟨⟨.literal () dimension, ((), dimension), .literal rfl, rfl, rfl, rfl⟩,
    fun ⟨_, _, _, _, rfl, rfl⟩ => rfl⟩

private def trace (dimension : Nat) : (request dimension).Trace :=
  .retained (.core retainedMethod) rfl retainedMethod rfl rfl (declaredSlot dimension)
    (.omitted (.core atStart) rfl atStart rfl rfl .done)

private theorem result_infers (dimension : Nat) : ∃ result, (request dimension).readSort = some result := by
  have accepted := (SignatureInferredResultSorts.resolve_iff identityHost reading.motive.code
    (request dimension).sortEq (request dimension).catalog).mpr ?_
  · exact ⟨_, (Option.some_get accepted).symm⟩
  · exact ⟨resultCandidate, List.mem_singleton_self _, motive_exact, fun other found _ =>
      congrArg SignatureInferredResultSorts.Candidate.sort (List.mem_singleton.mp found)⟩

private def checked (dimension : Nat) : (request dimension).Checked :=
  ⟨trace dimension, infer_replay (request dimension).labels sortNames state (request dimension).classes
    (request dimension).retain (trace dimension), Classical.choose (result_infers dimension),
    Classical.choose_spec (result_infers dimension)⟩

theorem infers_retained_method (dimension : Nat) : (request dimension).infer = some (checked dimension) :=
  (request dimension).infer_replay (checked dimension)

private theorem reads_seven (dimension : Nat) :
    readOperand context (d := dimension) retainedMethod = some 7 := by
  let present : Nonempty (context.At dimension) := ⟨PUnit.unit⟩
  unfold readOperand
  rw [dite_eq_left present]
  let point := Classical.choice present
  apply (chart.read_exact identityHost point retainedMethod 7).mpr
  exact ⟨rfl, congrArg (fun map : Map context PresheafNat.naturals => map.apply point)
    (SignatureInferredResultRealization.forget_name PresheafNat.natKan (seven context))⟩

private theorem provides (dimension : Nat) : (request dimension).ProvidesInputs := by
  intro _ _ _ _ _ core shape profile classified
  change core = retainedMethod ∧ shape = .literal () dimension ∧ profile = ((), dimension) at classified
  obtain ⟨rfl, rfl, rfl⟩ := classified
  exact ⟨(7 : Nat), reads_seven dimension⟩

open SignatureOutputRetainedMethod

private def fit : Fit (checked 0) 1 :=
  ⟨(checked 0).trace.typedSlot (.inr PUnit.unit), rfl, rfl⟩

theorem method_slot_found : findFit (checked 0) 1 = some fit :=
  findFit_replay (checked 0) fit

theorem wrong_degree_rejected : findFit (checked 1) 1 = none :=
  reject_profile (checked 1) 1 (.inr PUnit.unit) rfl (by intro wrong; cases wrong)

theorem retained_operand_is_seven : (checked 0).operandTuple (provides 0) fit.slot = (7 : Nat) := by
  have uses := retained_method_operand (state := state) (request := request 0) beta (checked 0) fit (provides 0)
  change readOperand context (d := 0) retainedMethod = some _ at uses
  exact Option.some.inj (uses.symm.trans (reads_seven 0))

private abbrev rawRoot : SignatureCompleteTerms.Raw registry := .letE source.raw (.localVar 1)

private def written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry)) :=
  [.decode rawRoot]

private def declaration : SignatureGeneratedDeclarationProgram.DeclarationAddress written rawRoot :=
  .first .decode

private def position : Position rawRoot source.raw := .descend .here .letValue

private abbrev declarationHost :=
  SignatureOutputAwareDeclarations.fullHostWithOutput registry environment external full supply output

private theorem root_reads :
    SignatureCompleteTerms.elaborateWithOutput registry environment external full supply adapter output context locals rawRoot =
      some (.core (.code start)) := by
  change (SignatureCompleteTerms.elaborateWithOutput registry environment external full supply adapter output context locals
    source.raw).bind (fun value => some ((value :: locals)[1])) = _
  rw [reading.lexical_exact]
  rfl

private theorem type_reads :
    declarationHost.code context locals rawRoot = some start := by
  change Option.bind (SignatureCompleteTerms.elaborateWithOutput registry environment external full supply
    adapter output context locals rawRoot) _ = _
  rw [root_reads]
  rfl

theorem written_declaration_checks :
    (SignatureCompleteSignature.elaborate declarationHost context locals written).isSome := by
  apply Option.isSome_of_eq_some
  apply (SignatureCompleteSignature.elaborate_iff declarationHost).mpr
  exact .extend ⟨_, .decode type_reads, rfl⟩ (.empty _ _)

private abbrev exactLocated : SignatureOutputInferredSites.ScopedReading
    (external := external) (full := full) (supplier := supply) (output := output) source :=
  ⟨state, reading⟩

theorem actual_location_replays :
    SignatureOutputDeclarationScope.locateComputation registry environment external full supply output state declaration position =
      some exactLocated := by
  unfold SignatureOutputDeclarationScope.locateComputation
  change (some state).bind _ = _
  let stamp (found : ReadingWithOutput environment external full supply adapter output locals source) :
      SignatureOutputInferredSites.ScopedReading
        (external := external) (full := full) (supplier := supply) (output := output) source := ⟨state, found⟩
  exact congrArg (Option.map stamp)
    (readWithOutput_replay environment external full supply adapter output locals reading)

open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles)
open SignatureOutputGeneratedGuardDriver (Prepared)

private abbrev locations (_ : PUnit) : Location current (registry := registry) written :=
  ⟨rawRoot, declaration, source, position⟩

private abbrev ActualLocation (index : PUnit) :=
  Located current (environment := environment) (external := external)
    (full := full) (supplier := supply) (output := output) state locations index

private def foundLocation (index : PUnit) : ActualLocation index := ⟨exactLocated, actual_location_replays⟩

private def actualRequests (index : PUnit) (located : ActualLocation index) :
    Request sortNames diagram Nat located.val.1 located.val.2 :=
  congrArg Subtype.val (Located.unique current state locations (foundLocation index) located) ▸ request 0

private theorem actualProvides (index : PUnit) (located : ActualLocation index) :
    (actualRequests index located).ProvidesInputs := by
  have same := Located.unique current state locations (foundLocation index) located
  subst located
  change (request 0).ProvidesInputs
  exact provides 0

private def profiles : Profiles current state locations actualRequests :=
  fun index => ⟨foundLocation index, checked 0⟩

private theorem profiles_inferred :
    SignatureOutputDeclarationAppend.Exact.inferAll current state locations actualRequests = some profiles :=
  SignatureOutputDeclarationAppend.Exact.inferAll_of_profiles current state locations actualRequests profiles

private def reifyFamily (inferred : Profiles current state locations actualRequests) :
    SignatureOutputGeneratedGuardDriver.Reification current state locations actualRequests inferred :=
  fun _ _ _ _ _ _ field => field = .free

open SignatureInferredComputationAssembly (BetaSites generatedPair)
open SignatureOutputGuardAssembly (NamedPlans)

private abbrev selectedScope (_ : PUnit) : State.{0} Value := state
private abbrev selectedSource (_ : PUnit) : Occurrence registry := source
private abbrev selectedReading (_ : PUnit) :
    ReadingWithOutput environment external full supply adapter output locals source := reading
private abbrev selectedRequest (_ : PUnit) : Request sortNames diagram Nat state reading := request 0
private abbrev selectedCheck (_ : PUnit) : (request 0).Checked := checked 0
private abbrev sites := SignatureOutputGuardAssembly.sites selectedScope (source := selectedSource)
  selectedReading selectedRequest selectedCheck
private abbrev expanded := withCompanions sites
private abbrev header := Allocated.appendedHeader (Token := Unit) expanded earlier.compiled.headers

private def spelling (atBeta : BetaSites sites) :=
  SignatureOutputGuardAssembly.spellings (Token := Unit) selectedScope selectedReading selectedRequest selectedCheck atBeta

private def chosenUpper (atBeta : BetaSites sites) :=
  upperWithSpelling (state := state) (request := request 0) beta (checked 0) fit
    earlier sites atBeta.val rfl (spelling atBeta)

private def upperMethod (atBeta : BetaSites sites) :
    SignatureOutputGeneratedGuardDriver.UpperMethod earlier sites atBeta (spelling atBeta) :=
  ⟨chosenUpper atBeta, upperWithSpelling_licensed (state := state) (request := request 0)
    beta (checked 0) fit earlier sites atBeta.val rfl (spelling atBeta)⟩

theorem upper_is_inferred (atBeta : BetaSites sites) :
    SignatureOutputGeneratedGuardDriver.inferUpper (state := state) (request := request 0)
      earlier sites atBeta (spelling atBeta) (checked 0) rfl = some (upperMethod atBeta) := by
  have selected :
    inferUpperWithSpelling (state := state) (request := request 0) beta (checked 0) earlier sites atBeta.val rfl
      (spelling atBeta) = some (chosenUpper atBeta) := by
    let synth (chosen : Fit (checked 0) 1) :=
      upperWithSpelling (state := state) (request := request 0) beta (checked 0) chosen
        earlier sites atBeta.val rfl (spelling atBeta)
    exact congrArg (Option.map synth) method_slot_found
  let upper (found : {method // inferUpperWithSpelling (state := state) (request := request 0)
      beta (checked 0) earlier sites atBeta.val rfl (spelling atBeta) = some method}) :
      SignatureOutputGeneratedGuardDriver.UpperMethod earlier sites atBeta (spelling atBeta) :=
    ⟨found.val, inferUpperWithSpelling_licensed (state := state) (request := request 0)
      (beta := beta) (checked := checked 0) (earlier := earlier) (sites := sites) (position := atBeta.val)
      (atSite := rfl) (spelling atBeta) found.property⟩
  exact congrArg (Option.map upper) (Option.attach_eq_some _ ⟨chosenUpper atBeta, selected⟩)

private def reifies : SignatureOutputGuardAssembly.Reification earlier
    selectedScope selectedReading selectedRequest selectedCheck :=
  fun _ _ _ _ _ _ field => field = .free

private def plans : SignatureOutputGuardAssembly.Plans earlier
    selectedScope selectedReading selectedRequest selectedCheck reifies :=
  fun _ => .retained ⟨.free, rfl, fun _ exactField => exactField⟩ (.omitted .done)

private abbrev methods := fun atBeta : BetaSites sites => (upperMethod atBeta).symbolic

private abbrev expandedPlans := SignatureOutputGuardAssembly.expandedPlans earlier
  selectedScope selectedReading selectedRequest selectedCheck reifies plans

private def namedPlans : NamedPlans earlier selectedScope selectedReading selectedRequest selectedCheck reifies plans :=
  fun address => by
    rcases address with position | position
    · exact ⟨.extend .empty (fun _ => none), .extend .empty (fun _ => .absent)⟩
    · exact ⟨.extend .empty (fun _ => none), .extend .empty (fun _ => .absent)⟩

theorem domains_are_inferred :
    SignatureOutputGuardAssembly.inferPlans earlier selectedScope selectedReading selectedRequest selectedCheck reifies =
      some plans :=
  SignatureOutputGuardAssembly.inferPlans_replay earlier selectedScope selectedReading selectedRequest selectedCheck reifies plans

theorem named_domains_check :
    SignatureOutputGuardAssembly.checkPlans earlier selectedScope selectedReading selectedRequest selectedCheck reifies plans =
      some namedPlans :=
  SignatureOutputGuardAssembly.checkPlans_replay earlier selectedScope selectedReading selectedRequest selectedCheck reifies plans namedPlans

private abbrev additions :=
  SignatureOutputGuardAssembly.additions earlier selectedScope selectedReading selectedRequest selectedCheck reifies plans methods

private theorem pointwise :
    SignatureOutputGuardAssembly.PointwisePrefix earlier selectedScope selectedReading selectedRequest selectedCheck
      reifies plans methods namedPlans (Allocated.op expanded (.inl PUnit.unit)) := by
  refine ⟨⟨none, .absent⟩, ?_, ?_⟩
  · intro absent
    cases absent
  · rfl

private theorem licenses :
    SignatureOutputGuardAssembly.Licenses earlier selectedScope selectedReading selectedRequest selectedCheck
      reifies plans methods namedPlans where
  prefixes := SignatureOutputGuardAssembly.prefixes_of_original earlier selectedScope selectedReading selectedRequest
    selectedCheck reifies plans methods namedPlans (fun ⟨⟩ => pointwise)
  upper position := (upperMethod position).licensed _ _

private abbrev guarded :=
  SignatureOutputGuardAssembly.admission earlier selectedScope selectedReading selectedRequest selectedCheck reifies plans methods
    namedPlans licenses

private abbrev originalRuntime :=
  SignatureOutputComputationAppend.runtimeOfInferred selectedScope selectedReading selectedRequest selectedCheck
    (fun _ => provides 0)

private abbrev runtime :=
  SignatureOutputComputationAppend.companionRuntime originalRuntime selectedReading

private def companion : CompanionWithOutput beta :=
  Classical.choice (CompanionWithOutput.available beta (fun _ => rfl) (fun _ => rfl))

private def installed :
    SignatureOutputComputationAppend.Installed runtime additions :=
  ⟨guarded, fun address => by
    cases address with
    | inl p => exact reading
    | inr p =>
      exact companion.reading⟩

theorem generated_guards_are_accepted :
    SignatureOutputComputationAppend.compile runtime additions = some installed :=
  SignatureOutputComputationAppend.compile_replay _ _ installed

theorem signed_adaptive_checker_replays :
    AppendConstruction.AdaptiveSequential.check (Allocated.request expanded earlier additions).written chain sortNames sortEq =
      some installed.step.next.compiled :=
  installed.guard_replays

private theorem methods_inferred :
    SignatureOutputGeneratedGuardDriver.inferMethods current state locations actualRequests profiles =
      some upperMethod := by
  let read := SignatureOutputGeneratedGuardDriver.inferMethods current state locations actualRequests profiles
  have available : read.isSome :=
    (SignatureOutputGeneratedGuardDriver.inferMethods_iff current state locations actualRequests profiles).mpr
      fun atBeta => Option.isSome_of_eq_some (upper_is_inferred atBeta)
  let actual := read.get available
  have accepted : read = some actual := (Option.some_get available).symm
  exact accepted.trans (congrArg some (funext fun atBeta =>
    Option.some.inj ((SignatureOutputGeneratedGuardDriver.inferMethods_exact current state locations actualRequests profiles
      accepted atBeta).symm.trans (upper_is_inferred atBeta))))

private def preparedGuards :
    Prepared current state locations actualRequests profiles (reifyFamily profiles) :=
  ⟨plans, domains_are_inferred, upperMethod, methods_inferred⟩

private def accepted : SignatureOutputGeneratedGuardDriver.Accepted current state locations actualRequests
    actualProvides reifyFamily :=
  ⟨_, (Option.some_get written_declaration_checks).symm, profiles, profiles_inferred, preparedGuards, installed⟩

/-- The compiler locates the written beta, infers the retained input, and
    accepts both generated signed guards by checking the actual append. -/
theorem written_program_compiles :
    SignatureOutputGeneratedGuardDriver.compile current state locations actualRequests actualProvides reifyFamily =
      some accepted :=
  SignatureOutputGeneratedGuardDriver.compile_replay current state locations actualRequests actualProvides reifyFamily accepted

private abbrev betaIndex : BetaSites sites := ⟨PUnit.unit, True.intro⟩
private abbrev betaAddress : CompanionAddresses sites := .inl PUnit.unit
private abbrev lowerAddress : CompanionAddresses sites := .inr betaIndex

private abbrev sequel := installed.step.next.compiled
private abbrev freeSeed := installed.seed rows
private abbrev freeRows := installed.freeRows rows
private abbrev freeCarrier := (sequel.Free freeSeed).carrier ()
private abbrev includeSeed := (installed.unit rows).component ()
private abbrev betaRow := installed.generatedRow rows betaAddress PUnit.unit

private theorem lower_meaning :
    runtime.interpretation lowerAddress companion.reading = companion.companionInterpretation (checked 0).interpretation := by
  rfl

private theorem beta_meaning :
    runtime.interpretation betaAddress reading = (checked 0).interpretation := by
  rfl

/-- The lower face is the output of the actual free row produced for
    the automatically generated reflexive companion. -/
theorem free_lower_is_companion :
    freeCarrier.restrict (installed.observedOutput rows betaAddress PUnit.unit) (CubeSub.close false) =
      installed.observedOutput rows lowerAddress PUnit.unit := by
  have faces := installed.observedOutput_beta_faces rows betaAddress PUnit.unit beta rfl companion
  have replay := installed.observedOutput_exact rows lowerAddress PUnit.unit
  change installed.observedOutput rows lowerAddress PUnit.unit =
    includeSeed.apply (companion.reading.evaluate (runtime.interpretation lowerAddress companion.reading) PUnit.unit) at replay
  have fixedReplay := replay.trans (congrArg (fun meaning => includeSeed.apply (companion.reading.evaluate meaning PUnit.unit)) lower_meaning)
  have first := faces.1
  change freeCarrier.restrict (installed.observedOutput rows betaAddress PUnit.unit) (CubeSub.close false) =
    includeSeed.apply (companion.reading.evaluate (companion.companionInterpretation
      (runtime.interpretation betaAddress reading)) PUnit.unit) at first
  exact (first.trans (congrArg (fun meaning => includeSeed.apply
    (companion.reading.evaluate (companion.companionInterpretation meaning) PUnit.unit)) beta_meaning)).trans fixedReplay.symm

private abbrev pairs := generatedPair sites
private abbrev rawDomains := SignatureAppendedDomainAssembly.rawDomains earlier expanded expandedPlans
private abbrev domainsRead := SignatureOutputGuardAssembly.domainsRead earlier selectedScope selectedReading
  selectedRequest selectedCheck reifies plans methods namedPlans
private abbrev freshPath : sequel.scope.direct.Cell :=
  SignatureAppendedComputationGuards.freshName earlier expanded pairs spelling methods rawDomains domainsRead betaIndex

private theorem fresh_subject : sequel.written.cell freshPath = installed.batch.operation betaAddress :=
  SignatureAppendedComputationGuards.fresh_subject earlier expanded pairs spelling methods rawDomains domainsRead betaIndex

private theorem fresh_degree : sequel.written.dimension freshPath = 0 :=
  SignatureAppendedComputationGuards.fresh_dimension earlier expanded pairs spelling methods rawDomains domainsRead betaIndex

private theorem fresh_upper_code : HEq ((sequel.written.identity freshPath).endpoint true) (chosenUpper betaIndex).code := by
  have compare :
      ∀ {first next : (d : Nat) × DeclarativeRaw.Named.Cell Nat header.names d},
        first = next → ∀ (start : first.2.Checked) (finish : next.2.Checked),
          HEq start finish → HEq (start.ends true).code (finish.ends true).code := by
    rintro _ _ rfl first next same
    obtain rfl := eq_of_heq same
    rfl
  exact compare
    (SignatureAppendedComputationGuards.fresh_named_cell earlier expanded pairs spelling methods rawDomains domainsRead betaIndex)
    (sequel.scope.cells freshPath)
    (SignatureAppendedComputationGuards.checkedCell earlier expanded (pairs betaIndex) (spelling betaIndex) (chosenUpper betaIndex))
    (SignatureAppendedComputationGuards.fresh_cell_exact earlier expanded pairs spelling methods rawDomains domainsRead betaIndex)

private theorem free_row_upper {op : header.signature.Operation} {dimension : Nat}
    (path : Signature.IdentityConstructor header.signature op dimension)
    (subject : op = installed.batch.operation betaAddress) (degree : dimension = 0)
    (cap : HEq (path.endpoint true) (chosenUpper betaIndex).code)
    (licensed :
      let actual : freeRows.Row op := subject.symm ▸ betaRow
      DemandTerm.Eval freeRows (fun slot => freeRows.input actual slot) ((path.endpoint true).lower chain)
        (((sequel.Free freeSeed).carrier _).restrict (freeRows.output actual) (path.face true))) :
    freeCarrier.restrict (installed.observedOutput rows betaAddress PUnit.unit) (CubeSub.close true) =
      includeSeed.apply (7 : Nat) := by
  subst op
  subst dimension
  let env := fun slot => freeRows.input betaRow slot
  change DemandTerm.Eval freeRows env ((path.endpoint true).lower chain)
    (freeCarrier.restrict (installed.observedOutput rows betaAddress PUnit.unit) (CubeSub.close true)) at licensed
  have evaluation := upperWithSpelling_evaluates (state := state) (request := request 0) beta (checked 0) fit
    earlier sites betaIndex.val rfl (spelling betaIndex) freeRows env
  have sameCode := eq_of_heq cap
  have aligned : DemandTerm.Eval freeRows env ((chosenUpper betaIndex).code.lower chain)
      (freeCarrier.restrict (installed.observedOutput rows betaAddress PUnit.unit) (CubeSub.close true)) :=
    sameCode ▸ licensed
  have unique := TargetEvaluation.unique freeRows _ (sequel.free_full freeSeed).functional _ aligned evaluation
  have inputRead := (installed.generated_exact rows betaAddress PUnit.unit).1 fit.slot
  have named := congrArg includeSeed.apply retained_operand_is_seven
  exact unique.trans (inputRead.trans named)

/-- The checked upper guard reads the retained input of the actual
    generated beta row, whose source value is seven. -/
theorem free_upper_is_method :
    freeCarrier.restrict (installed.observedOutput rows betaAddress PUnit.unit) (CubeSub.close true) =
      includeSeed.apply (7 : Nat) := by
  apply free_row_upper (sequel.written.identity freshPath) fresh_subject fresh_degree fresh_upper_code
  exact (sequel.original_endpoint freeRows (sequel.free_is_source_model freeSeed) freshPath true
    (fresh_subject.symm ▸ betaRow)).2


private abbrev actualSlot :=
  targetSlot (state := state) (request := request 0) beta (checked 0) fit earlier sites betaIndex.val rfl

/-- The generated upper code uses the spelling of the typed retained slot. -/
theorem upper_guard_reads_retained_slot :
    (preparedGuards.methods betaIndex).symbolic.term =
      .var (SignatureAppendedComputationGuards.variableNamed earlier expanded (pairs betaIndex)
        (spelling betaIndex) actualSlot).val :=
  upper_term (state := state) (request := request 0) beta (checked 0) fit earlier sites betaIndex.val rfl

section GeneratedChildJ

private abbrev checkedChild := companion.checked

private abbrev childSource : Occurrence registry :=
  .j (.localVar 0) (.localVar 2) (.localVar 1) (.localVar 0) (.refl (.localVar 0))

private abbrev childReading :
    ReadingWithOutput environment external full supply adapter output locals childSource :=
  companion.reading

private abbrev childCore := checkedChild.kernel.output

private theorem child_lexical_core :
    childReading.lexicalValue.eraseCore = some childCore :=
  congrArg Value.eraseCore checkedChild.exactOutput.symm

private theorem child_motive_name : childReading.motive.code =
    childReading.binder.forget.thenMap (motiveCode context) := by
  have same (actual : InputsWithOutput registry environment external full supply adapter output context locals
      (.localVar 0) (.localVar 2) (.localVar 1)) (kept : actual = beta.inputs) :
      actual.motiveJudgement.code = actual.binder.forget.thenMap (motiveCode context) := by
    subst actual
    exact (Classical.choose_spec native_prepares).2
  exact same checkedChild.inputs companion.sameInputs

private theorem child_substitution :
    checkedChild.inputs.motiveJudgement.atArguments checkedChild.kernel.arguments.identity =
      binder.refl.thenMap opened.name := by
  let input := checkedChild.inputs
  have arguments := congrArg (fun points => input.motiveJudgement.atArguments points.identity) companion.canonical
  have read := congrArg (fun selected => selected.binder.refl.thenMap selected.motiveJudgement.code)
    companion.sameInputs
  exact arguments.trans (read.trans (congrArg binder.refl.thenMap (Classical.choose_spec native_prepares).2))

private theorem native_parent_prepares :
    ∃ data, Binding.motive identityHost binder opened childCore = some data ∧ data.1.code = opened.name := by
  let original := checkedChild.inputs.motiveJudgement.atArguments checkedChild.kernel.arguments.identity
  let retained : MemberAt original :=
    cast (congrArg SectionAt (Expr.result_type checkedChild.inputs.motiveJudgement checkedChild.kernel.arguments))
      checkedChild.kernel.sectionAt
  let converted : MemberAt (binder.refl.thenMap opened.name) := child_substitution ▸ retained
  have reads : identityHost.member (expected := binder.refl.thenMap opened.name) retained = some converted :=
    (identityHost.member_eq_some retained converted).mpr ⟨child_substitution, rfl⟩
  unfold Binding.motive
  change ∃ data, (identityHost.member (expected := binder.refl.thenMap opened.name) retained).bind _ =
    some data ∧ _
  rw [reads]
  exact ⟨_, rfl, rfl⟩

private def parentMotive := Classical.choose native_parent_prepares

private abbrev parentSource : Occurrence registry :=
  .jBeta (.localVar 0) (.localVar 2) childSource.raw

private def parentBeta : CheckedBetaWithOutput registry environment external full supply adapter output locals
    (.localVar 0) (.localVar 2) childSource.raw
    (.core (Binding.beta parentMotive.1 parentMotive.2.1 parentMotive.2.2)) :=
  ⟨⟨atStart, rfl, binder, rfl, opened, rfl, childCore,
    (congrArg (fun found => found.bind Value.eraseCore) childReading.lexical_exact).trans child_lexical_core,
    parentMotive.1, parentMotive.2.1, parentMotive.2.2, (Classical.choose_spec native_parent_prepares).1⟩, rfl⟩

private abbrev parentReading :
    ReadingWithOutput environment external full supply adapter output locals parentSource :=
  .computation parentBeta

private abbrev childJRoot : SignatureCompleteTerms.Raw registry := .letE parentSource.raw (.localVar 1)

private abbrev childJWritten : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry)) :=
  [.decode childJRoot]

private def childJDeclaration : SignatureGeneratedDeclarationProgram.DeclarationAddress childJWritten childJRoot :=
  .first .decode

private def parentPosition : Position childJRoot parentSource.raw := .descend .here .letValue

private def nestedJPosition : Position childJRoot childSource.raw := .descend parentPosition .betaMethod

private theorem child_j_declaration_checks :
    (SignatureCompleteSignature.elaborate declarationHost context locals childJWritten).isSome := by
  have nativeRoot :
      SignatureCompleteTerms.elaborateWithOutput registry environment external full supply adapter output
        context locals childJRoot = some (.core (.code start)) :=
    congrArg (fun value => value.bind (fun given : Value context => some ((given :: locals)[1])))
      parentReading.lexical_exact
  have codeSeen : declarationHost.code context locals childJRoot = some start := by
    change Option.bind (SignatureCompleteTerms.elaborateWithOutput registry environment external full supply
      adapter output context locals childJRoot) _ = _
    rw [nativeRoot]
    rfl
  apply Option.isSome_of_eq_some
  apply (SignatureCompleteSignature.elaborate_iff declarationHost).mpr
  exact .extend ⟨_, .decode codeSeen, rfl⟩ (.empty _ _)

private theorem child_j_locates {occurrence : Occurrence registry} (place : Position childJRoot occurrence.raw)
    (actual : ReadingWithOutput environment external full supply adapter output locals occurrence)
    (followed : SignatureOutputDeclarationScope.locate registry environment external full supply output
      state childJDeclaration place = some state) :
    SignatureOutputDeclarationScope.locateComputation registry environment external full supply output state childJDeclaration place =
      some ⟨state, actual⟩ := by
  let found (located : State.{0} Value) :=
    (readWithOutput environment external full supply adapter output located.locals occurrence).map
      (fun read : ReadingWithOutput environment external full supply adapter output located.locals occurrence =>
        (⟨located, read⟩ : SignatureOutputInferredSites.ScopedReading (external := external) (full := full)
          (supplier := supply) (output := output) occurrence))
  have scopeRead := congrArg (fun op => op.bind found) followed
  let stamp (read : ReadingWithOutput environment external full supply adapter output locals occurrence) :
      SignatureOutputInferredSites.ScopedReading (external := external) (full := full)
        (supplier := supply) (output := output) occurrence := ⟨state, read⟩
  exact scopeRead.trans (congrArg (Option.map stamp)
    (readWithOutput_replay environment external full supply adapter output locals actual))

theorem written_parent_beta_locates :
    SignatureOutputDeclarationScope.locateComputation registry environment external full supply output state childJDeclaration
      parentPosition = some ⟨state, parentReading⟩ :=
  child_j_locates parentPosition parentReading rfl

theorem written_inner_j_locates :
    SignatureOutputDeclarationScope.locateComputation registry environment external full supply output state childJDeclaration
      nestedJPosition = some ⟨state, childReading⟩ :=
  child_j_locates nestedJPosition childReading rfl

private def childJLocations : Bool → Location current (registry := registry) childJWritten
  | false => ⟨childJRoot, childJDeclaration, parentSource, parentPosition⟩
  | true => ⟨childJRoot, childJDeclaration, childSource, nestedJPosition⟩

private def twoJReadings :
    (index : Bool) →
      ReadingWithOutput environment external full supply adapter output locals (childJLocations index).source
  | false => parentReading
  | true => childReading

private abbrev TwoJLocation (index : Bool) :=
  Located current (environment := environment) (external := external)
    (full := full) (supplier := supply) (output := output) state childJLocations index

private def reachedJ : (index : Bool) → TwoJLocation index
  | false => ⟨⟨state, parentReading⟩, written_parent_beta_locates⟩
  | true => ⟨⟨state, childReading⟩, written_inner_j_locates⟩

private def commonCandidate (index : Bool) :
    SignatureInferredResultSorts.Candidate sortNames diagram (twoJReadings index).binder.scope :=
  ⟨(), (), rfl, motiveCode _, SignatureInferredResultRealization.projection PresheafNat.natKan _⟩

private theorem common_motive (index : Bool) : (twoJReadings index).motive.code = (commonCandidate index).code := by
  cases index
  · exact (Classical.choose_spec native_parent_prepares).2.trans (constant_code _)
  · exact child_motive_name.trans (constant_code _)

private def jRequest (index : Bool) : Request sortNames diagram Nat state (twoJReadings index) :=
  ⟨⟨0, PUnit.unit⟩, Labels.numeric, classify 0, keep, inferInstanceAs (DecidableEq Unit), [commonCandidate index]⟩

private theorem j_result (index : Bool) : ∃ result, (jRequest index).readSort = some result := by
  have accepted := (SignatureInferredResultSorts.resolve_iff identityHost (twoJReadings index).motive.code
    (jRequest index).sortEq (jRequest index).catalog).mpr ?_
  · exact ⟨_, (Option.some_get accepted).symm⟩
  · exact ⟨commonCandidate index, List.mem_singleton_self _, common_motive index, fun other found _ =>
      congrArg SignatureInferredResultSorts.Candidate.sort (List.mem_singleton.mp found)⟩

private def jCheck (index : Bool) : (jRequest index).Checked :=
  ⟨trace 0, infer_replay (jRequest index).labels sortNames state (jRequest index).classes (jRequest index).retain (trace 0),
    Classical.choose (j_result index), Classical.choose_spec (j_result index)⟩

private def childJRequests (index : Bool) (located : TwoJLocation index) :
    Request sortNames diagram Nat located.val.1 located.val.2 := by
  have exactPlace := Located.unique current state childJLocations (reachedJ index) located
  subst located
  cases index
  · exact jRequest false
  · exact jRequest true

private theorem childJProvides (index : Bool) (located : TwoJLocation index) :
    (childJRequests index located).ProvidesInputs := by
  have exactPlace := Located.unique current state childJLocations (reachedJ index) located
  subst located
  cases index
  · change (request 0).ProvidesInputs
    exact provides 0
  · change (request 0).ProvidesInputs
    exact provides 0

private def childJProfiles : Profiles current state childJLocations childJRequests
  | false => ⟨reachedJ false, jCheck false⟩
  | true => ⟨reachedJ true, jCheck true⟩

private theorem child_j_profiles :
    SignatureOutputDeclarationAppend.Exact.inferAll current state childJLocations childJRequests = some childJProfiles :=
  SignatureOutputDeclarationAppend.Exact.inferAll_of_profiles _ _ _ _ childJProfiles

private abbrev jSites := SignatureOutputDeclarationAppend.Exact.sites current state childJLocations childJRequests childJProfiles

private def betaIndexJ : BetaSites jSites := ⟨false, True.intro⟩


private theorem only_parent (position : BetaSites jSites) : position = betaIndexJ := by
  apply Subtype.ext
  rcases position with ⟨index, isBeta⟩
  cases index
  · rfl
  · exact False.elim isBeta

private abbrev jExpanded := withCompanions jSites
private abbrev jHeader := Allocated.appendedHeader (Token := Unit) jExpanded earlier.compiled.headers
private abbrev jPairing := generatedPair jSites

private abbrev parentScopes (index : Bool) := (childJProfiles index).1.val.1
private abbrev parentReadings (index : Bool) := (childJProfiles index).1.val.2
private abbrev parentRequests (index : Bool) := childJRequests index (childJProfiles index).1
private abbrev parentChecks (index : Bool) := (childJProfiles index).2

private abbrev parentSpelling (position : BetaSites jSites) :=
  SignatureOutputGuardAssembly.spellings (Token := Unit) parentScopes parentReadings parentRequests parentChecks position

private def childJReify (profiles : Profiles current state childJLocations childJRequests) :
    SignatureOutputGeneratedGuardDriver.Reification current state childJLocations childJRequests profiles :=
  fun _ _ _ _ _ _ field => field = .free

private abbrev exactReify := childJReify childJProfiles

private def parentPlans : SignatureOutputGuardAssembly.Plans earlier parentScopes parentReadings parentRequests parentChecks exactReify :=
  fun index => by
    cases index <;> exact .retained ⟨.free, rfl, fun _ same => same⟩ (.omitted .done)

private theorem parent_plans_read :
    SignatureOutputGuardAssembly.inferPlans earlier parentScopes parentReadings parentRequests parentChecks exactReify =
      some parentPlans :=
  SignatureOutputGuardAssembly.inferPlans_replay _ _ _ _ _ _ parentPlans

private def parentNamed :
    SignatureOutputGuardAssembly.NamedPlans earlier parentScopes parentReadings parentRequests parentChecks exactReify parentPlans :=
  fun address => by
    cases address with
    | inl index =>
      cases index <;> exact ⟨.extend .empty (fun _ => none), .extend .empty (fun _ => .absent)⟩
    | inr parent =>
      have exactIndex := only_parent parent
      subst parent
      exact ⟨.extend .empty (fun _ => none), .extend .empty (fun _ => .absent)⟩

/-- The parent beta uses exactly the independently selected child value. -/
theorem written_method_is_selected_j :
    childReading.lexicalValue.eraseCore = some parentBeta.inputs.methodValue :=
  child_lexical_core

private theorem parent_input_seven :
    (jCheck false).operandTuple (childJProvides false (reachedJ false)) (Sum.inr PUnit.unit) = (7 : Nat) :=
  retained_operand_is_seven

private theorem inner_input_seven :
    (jCheck true).operandTuple (childJProvides true (reachedJ true)) (Sum.inr PUnit.unit) = (7 : Nat) :=
  retained_operand_is_seven

open SignatureGeneratedBasedMethods (ReadAt)

private def actualChildPacket :
    ReadAt current stagePrinting state childJLocations childJRequests childJProfiles betaIndexJ true where
  routed := rfl
  grade := rfl
  operands slot := by
    rcases slot with absent | marker
    · exact absent.elim
    · cases marker
      exact ⟨Sum.inr PUnit.unit, rfl, rfl⟩

private theorem actual_child_packet_replays :
    SignatureGeneratedBasedMethods.read current stagePrinting state childJLocations childJRequests childJProfiles betaIndexJ =
      some ⟨true, actualChildPacket⟩ := by
  apply SignatureGeneratedBasedMethods.read_replay_unique _ _ _ _ _ _ _ actualChildPacket
  intro index atAddress
  cases index
  · have exact := congrArg Location.source (Option.some.inj (atAddress.symm.trans actualChildPacket.routed))
    cases exact
  · rfl

open SignatureOutputGeneratedGuardDriver (MethodReader PreparedWithMethod readMethods)

private abbrev directReaderFamily (profiles : Profiles current state childJLocations childJRequests) :=
  SignatureOutputGeneratedGuardDriver.basedReaders current state childJLocations childJRequests profiles stagePrinting rfl

private abbrev directReader := directReaderFamily childJProfiles

private abbrev generatedChildReader :=
  SignatureOutputGeneratedGuardDriver.basedMethodReader current state childJLocations childJRequests childJProfiles stagePrinting rfl

private abbrev earlierMethodReaders :=
  SignatureOutputGeneratedGuardDriver.inheritedReaders current state childJLocations childJRequests childJProfiles stagePrinting rfl

private def childJMethods (point : BetaSites jSites) : directReader.Read point :=
  (only_parent point).symm ▸ .inr ⟨true, actualChildPacket⟩

private theorem child_j_method_read (point : BetaSites jSites) :
    directReader.read point = some (childJMethods point) := by
  have exactPoint := only_parent point
  subst point
  exact SignatureOutputGeneratedGuardDriver.MethodReader.orElse_replay_next earlierMethodReaders generatedChildReader
    betaIndexJ ⟨true, actualChildPacket⟩ rfl actual_child_packet_replays

private theorem child_j_methods_read :
    readMethods current state childJLocations childJRequests childJProfiles directReader = some childJMethods := by
  let found := readMethods current state childJLocations childJRequests childJProfiles directReader
  have present : found.isSome := (SignatureOutputGeneratedGuardDriver.readMethods_iff _ _ _ _ _ _).mpr
    fun point => Option.isSome_of_eq_some (child_j_method_read point)
  let chosen := found.get present
  have read : found = some chosen := (Option.some_get present).symm
  exact read.trans (congrArg some (funext fun point =>
    Option.some.inj ((SignatureOutputGeneratedGuardDriver.readMethods_exact _ _ _ _ _ _ read point).symm.trans
      (child_j_method_read point))))

private def childJPrepared :
    PreparedWithMethod current state childJLocations childJRequests childJProfiles directReader exactReify :=
  ⟨parentPlans, parent_plans_read, childJMethods, child_j_methods_read⟩

private abbrev jMethods := fun point : BetaSites jSites => directReader.symbolic point (childJMethods point)
private abbrev jFresh := Allocated.checked (Token := Unit) jExpanded
private abbrev jChildOp := Allocated.appendedOp (Token := Unit) jExpanded earlier.compiled.headers (.inl true)
private abbrev jParentOp := Allocated.appendedOp (Token := Unit) jExpanded earlier.compiled.headers (.inl false)
private abbrev jParentSlot : (jHeader.signature.head jParentOp).inputs.scope.Variable := Sum.inr PUnit.unit

private def childOperands (slot : (jHeader.signature.head jChildOp).inputs.scope.Variable) :
    Signature.Code jHeader.signature (jHeader.signature.head jParentOp).inputs.scope
      ((jHeader.signature.head jChildOp).inputs.scope.sort slot)
      ((jHeader.signature.head jChildOp).inputs.scope.cube slot) := by
  rcases slot with absent | marker
  · exact absent.elim
  · cases marker
    exact .var jParentSlot

/-- The accepted parent upper code invokes the actual generated child J
    head, forwarding the retained parameter. -/
theorem parent_upper_calls_inner_j :
    (jMethods betaIndexJ).code = .apply jChildOp childOperands := by
  change (SignatureGeneratedBasedMethods.ReadAt.symbolic current stagePrinting state childJLocations childJRequests
    childJProfiles betaIndexJ (parentSpelling betaIndexJ) true actualChildPacket).code = _
  change Signature.Code.apply jChildOp
    (fun slot => (SignatureGeneratedBasedMethods.ReadAt.operandsCode current stagePrinting state childJLocations
      childJRequests childJProfiles betaIndexJ (parentSpelling betaIndexJ) true actualChildPacket slot).code) = _
  apply congrArg (Signature.Code.apply jChildOp)
  funext slot
  rcases slot with absent | marker
  · exact absent.elim
  · cases marker
    rfl

private theorem child_j_pointwise :
    childJPrepared.OriginalPrefixes parentNamed := by
  intro index
  cases index <;> exact ⟨⟨none, .absent⟩, (by intro impossible; cases impossible), rfl⟩

private abbrev jPlansExpanded :=
  SignatureOutputGuardAssembly.expandedPlans earlier parentScopes parentReadings parentRequests parentChecks exactReify parentPlans

private abbrev jRawDomains := SignatureAppendedDomainAssembly.rawDomains earlier jExpanded jPlansExpanded

private abbrev jDomainRead := SignatureOutputGuardAssembly.domainsRead earlier parentScopes parentReadings parentRequests
  parentChecks exactReify parentPlans jMethods parentNamed

private abbrev jScope := SignatureOutputGuardAssembly.joinedScope earlier parentScopes parentReadings parentRequests
  parentChecks exactReify parentPlans jMethods parentNamed

private theorem child_has_no_guards : (jScope.domains.context jChildOp).Guard → False := by
  intro guard
  have context := SignatureAppendedComputationGuards.fresh_context earlier jExpanded jPairing parentSpelling jMethods
    jRawDomains jDomainRead (Allocated.op jExpanded (.inl true))
  have old := context ▸ guard
  change (Signature.Context.extend (sig := jHeader.signature) .empty (fun _ : PUnit => none)).Guard at old
  rcases old with absent | absent
  · exact absent.elim
  · cases absent.property

private theorem child_upper_licensed : childJPrepared.UpperLicenses parentNamed := by
  intro point
  have exactIndex := only_parent point
  subst point
  change (jMethods betaIndexJ).code.Licensed jScope.domains chain _
  rw [parent_upper_calls_inner_j]
  refine .apply jChildOp childOperands ?_ ?_
  · intro slot
    rcases slot with absent | marker
    · exact absent.elim
    · cases marker
      exact .var jParentSlot
  · exact fun guard => (child_has_no_guards guard).elim

private theorem childJLicense :
    SignatureOutputGuardAssembly.Licenses earlier parentScopes parentReadings parentRequests parentChecks
      exactReify parentPlans jMethods parentNamed :=
  ⟨SignatureOutputGuardAssembly.prefixes_of_original earlier parentScopes parentReadings parentRequests
    parentChecks exactReify parentPlans jMethods parentNamed child_j_pointwise, child_upper_licensed⟩

private abbrev childJEvidence :=
  SignatureOutputGuardAssembly.admission earlier parentScopes parentReadings parentRequests parentChecks
    exactReify parentPlans jMethods parentNamed childJLicense

private abbrev childJRuntime := SignatureOutputGeneratedGuardDriver.expandedRuntime current state
  childJLocations childJRequests childJProfiles childJProvides

private def parentCompanion : CompanionWithOutput parentBeta :=
  Classical.choice (CompanionWithOutput.available parentBeta (fun _ => rfl) (fun _ => rfl))

private def childJInstalled : SignatureOutputComputationAppend.Installed childJRuntime childJPrepared.additions :=
  ⟨childJEvidence, fun address => by
    cases address with
    | inl index =>
      cases index
      · exact parentReading
      · exact childReading
    | inr index =>
      have exactIndex := only_parent index
      subst index
      exact parentCompanion.reading⟩

private def childJAssembly :
    SignatureOutputGeneratedGuardDriver.AcceptedWithBasedMethods current state childJLocations childJRequests childJProvides
      childJReify stagePrinting rfl :=
  ⟨_, (Option.some_get child_j_declaration_checks).symm, childJProfiles, child_j_profiles, childJPrepared, childJInstalled⟩

/-- Both actual locations are checked and the synthesized outer guard
    calls the generated operation at the independently selected child. -/
theorem written_nested_j_method_compiles :
    SignatureOutputGeneratedGuardDriver.compileWithBasedMethods current state childJLocations childJRequests childJProvides
      childJReify stagePrinting rfl = some childJAssembly :=
  SignatureOutputGeneratedGuardDriver.compileWithBasedMethods_replay _ _ _ _ _ _ _ _ childJAssembly

private abbrev parentAddressJ : CompanionAddresses jSites := .inl false
private abbrev childAddressJ : CompanionAddresses jSites := .inl true
private abbrev parentCompanionJ : CompanionAddresses jSites := .inr betaIndexJ

private abbrev jCompiled := childJInstalled.step.next.compiled
private abbrev jSeed := childJInstalled.seed rows
private abbrev jRows := childJInstalled.freeRows rows
private abbrev jCarrier := (jCompiled.Free jSeed).carrier ()
private abbrev jUnit := (childJInstalled.unit rows).component ()
private abbrev jBetaRow := childJInstalled.generatedRow rows parentAddressJ PUnit.unit
private abbrev jChildRow := childJInstalled.generatedRow rows childAddressJ PUnit.unit

private theorem parent_meaning :
    childJRuntime.interpretation parentAddressJ parentReading = (jCheck false).interpretation := by
  rfl

private theorem companion_meaning :
    childJRuntime.interpretation parentCompanionJ parentCompanion.reading =
      parentCompanion.companionInterpretation (jCheck false).interpretation := by
  rfl

/-- The lower face remains the generated reflexive companion of the
    outer computation, using its actual written J method. -/
theorem parent_lower_is_its_companion :
    jCarrier.restrict (childJInstalled.observedOutput rows parentAddressJ PUnit.unit) (CubeSub.close false) =
      childJInstalled.observedOutput rows parentCompanionJ PUnit.unit := by
  have faces := childJInstalled.observedOutput_beta_faces rows parentAddressJ PUnit.unit parentBeta rfl parentCompanion
  have replay := childJInstalled.observedOutput_exact rows parentCompanionJ PUnit.unit
  change childJInstalled.observedOutput rows parentCompanionJ PUnit.unit =
    jUnit.apply (parentCompanion.reading.evaluate (childJRuntime.interpretation parentCompanionJ parentCompanion.reading)
      PUnit.unit) at replay
  have lower := replay.trans (congrArg (fun meaning => jUnit.apply (parentCompanion.reading.evaluate meaning PUnit.unit))
    companion_meaning)
  have first := faces.1
  change jCarrier.restrict (childJInstalled.observedOutput rows parentAddressJ PUnit.unit) (CubeSub.close false) =
    jUnit.apply (parentCompanion.reading.evaluate (parentCompanion.companionInterpretation
      (childJRuntime.interpretation parentAddressJ parentReading)) PUnit.unit) at first
  exact (first.trans (congrArg (fun meaning => jUnit.apply
    (parentCompanion.reading.evaluate (parentCompanion.companionInterpretation meaning) PUnit.unit))
    parent_meaning)).trans lower.symm

private abbrev jSignedPath : jCompiled.scope.direct.Cell :=
  SignatureAppendedComputationGuards.freshName earlier jExpanded jPairing parentSpelling jMethods
    jRawDomains jDomainRead betaIndexJ

private theorem j_signed_subject : jCompiled.written.cell jSignedPath = jParentOp :=
  SignatureAppendedComputationGuards.fresh_subject earlier jExpanded jPairing parentSpelling jMethods
    jRawDomains jDomainRead betaIndexJ

private theorem j_signed_degree : jCompiled.written.dimension jSignedPath = 0 :=
  SignatureAppendedComputationGuards.fresh_dimension earlier jExpanded jPairing parentSpelling jMethods
    jRawDomains jDomainRead betaIndexJ

private theorem j_signed_upper : HEq ((jCompiled.written.identity jSignedPath).endpoint true) (jMethods betaIndexJ).code := by
  have compare :
      ∀ {first next : (d : Nat) × DeclarativeRaw.Named.Cell Nat jHeader.names d},
        first = next → ∀ (start : first.2.Checked) (finish : next.2.Checked),
          HEq start finish → HEq (start.ends true).code (finish.ends true).code := by
    rintro _ _ rfl start finish same
    obtain rfl := eq_of_heq same
    rfl
  exact compare
    (SignatureAppendedComputationGuards.fresh_named_cell earlier jExpanded jPairing parentSpelling jMethods
      jRawDomains jDomainRead betaIndexJ)
    (jCompiled.scope.cells jSignedPath)
    (SignatureAppendedComputationGuards.checkedCell earlier jExpanded (jPairing betaIndexJ) (parentSpelling betaIndexJ)
      (jMethods betaIndexJ))
    (SignatureAppendedComputationGuards.fresh_cell_exact earlier jExpanded jPairing parentSpelling jMethods
      jRawDomains jDomainRead betaIndexJ)

private abbrev jChildSlot : (jHeader.signature.head jChildOp).inputs.scope.Variable := Sum.inr PUnit.unit

set_option maxHeartbeats 800000 in
private theorem check_parent_upper {op : jHeader.signature.Operation} {dimension : Nat}
    (path : Signature.IdentityConstructor jHeader.signature op dimension)
    (subject : op = jParentOp) (degree : dimension = 0)
    (cap : HEq (path.endpoint true) (jMethods betaIndexJ).code)
    (licensed : let actual : jRows.Row op := subject.symm ▸ jBetaRow
      DemandTerm.Eval jRows (fun slot => jRows.input actual slot) ((path.endpoint true).lower chain)
        (((jCompiled.Free jSeed).carrier _).restrict (jRows.output actual) (path.face true))) :
    jCarrier.restrict (childJInstalled.observedOutput rows parentAddressJ PUnit.unit) (CubeSub.close true) =
      childJInstalled.observedOutput rows childAddressJ PUnit.unit := by
  subst op
  subst dimension
  let valuation := fun slot => jRows.input jBetaRow slot
  change DemandTerm.Eval jRows valuation ((path.endpoint true).lower chain)
    (jCarrier.restrict (childJInstalled.observedOutput rows parentAddressJ PUnit.unit) (CubeSub.close true)) at licensed
  rw (config := { transparency := .default }) [eq_of_heq cap, parent_upper_calls_inner_j] at licensed
  have calledInput : jRows.input jChildRow jChildSlot = jUnit.apply (7 : Nat) :=
    ((childJInstalled.generated_exact rows childAddressJ PUnit.unit).1 jChildSlot).trans
      (congrArg jUnit.apply inner_input_seven)
  have callingInput : valuation jParentSlot = jUnit.apply (7 : Nat) :=
    ((childJInstalled.generated_exact rows parentAddressJ PUnit.unit).1 jParentSlot).trans
      (congrArg jUnit.apply parent_input_seven)
  have agrees := callingInput.trans calledInput.symm
  exact TargetEvaluation.unique jRows valuation (jCompiled.free_full jSeed).functional _ licensed
    (DemandTerm.Eval.call (records := jRows) (op := jChildOp) _ jChildRow (fun slot => by
      rcases slot with absent | marker
      · exact absent.elim
      · cases marker
        exact agrees ▸ DemandTerm.Eval.var (records := jRows) (env := valuation) jParentSlot))

/-- The upper face selects the row installed for the exact source
    position of the written J, with the original retained arguments. -/
theorem parent_upper_is_actual_inner_j :
    jCarrier.restrict (childJInstalled.observedOutput rows parentAddressJ PUnit.unit) (CubeSub.close true) =
      childJInstalled.observedOutput rows childAddressJ PUnit.unit := by
  apply check_parent_upper (jCompiled.written.identity jSignedPath) j_signed_subject j_signed_degree j_signed_upper
  exact (jCompiled.original_endpoint jRows (jCompiled.free_is_source_model jSeed) jSignedPath true
    (j_signed_subject.symm ▸ jBetaRow)).2

end GeneratedChildJ

end
end NatCubical.Glue.Sections.SignatureRetainedLocalGuardExample
