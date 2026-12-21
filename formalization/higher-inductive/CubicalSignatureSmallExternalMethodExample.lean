import CubicalSignatureSmallExternalClosureSemantics
import CubicalSignatureGeneratedBasedMethods
import CubicalSignatureOutputRepresentedMethodDriver
import CubicalSignatureSymbolicProjectionApplications
import CubicalSignatureBasedJExample
import CubicalSignatureOrdinalRawCompiler
import CubicalSignatureConstructorObservation

namespace NatCubical.Glue.Sections.SignatureSmallExternalMethodExample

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

open SignatureExternalProducts (Product Argument)
open SignatureConstructorObservation (memberAt)

private abbrev natCode (Γ : Context.{0}) :=
  SignatureInferredResultRealization.code PresheafNat.natKan Γ

private abbrev natDomain (Γ : Context.{0}) := Russell.decodeFibrant (natCode Γ)

private def literal (Γ : Context.{0}) (value : Nat) : MemberAt (natCode Γ) :=
  SignatureInferredResultRealization.name PresheafNat.natKan ⟨fun _ => value, fun _ _ => rfl⟩


private abbrev smallProduct (Γ : Context.{0}) : Product Γ :=
  SignatureSmallExternalClosureSemantics.constantProduct (natDomain Γ) (Term.named (natCode Γ))

private abbrev smallFunction (Γ : Context.{0}) (value : Nat) : MemberAt (smallProduct Γ).form.name :=
  SignatureSmallExternalClosureSemantics.constantFunction (natDomain Γ) (Term.named (natCode Γ)) (literal Γ value)

private def checkedArgument (Γ : Context.{0}) : Argument (smallProduct Γ).domain :=
  ⟨(literal Γ 23).term, (literal Γ 23).atParameter⟩

private def external : SignatureExternalProducts.Host.{0} where
  core := localCompiler
  domain Γ name := if name = 0 then some (natDomain Γ) else none
  argument Γ domain name := by
    classical
    exact if name = 23 then
      if same : (smallProduct Γ).domain = domain then some (same ▸ checkedArgument Γ) else none
    else none
  product Γ code := by
    classical
    exact if same : (smallProduct Γ).form.name = code then some ⟨smallProduct Γ, same⟩ else none

private theorem small_head_reads (Γ : Context.{0}) :
    external.product Γ (smallProduct Γ).form.name = some ⟨smallProduct Γ, rfl⟩ := by
  classical
  show (if same : (smallProduct Γ).form.name = (smallProduct Γ).form.name then
    some (⟨smallProduct Γ, same⟩ : SignatureExternalProducts.ProductHead (smallProduct Γ).form.name) else none) = _
  rw [dite_eq_left rfl]

private theorem small_argument_reads (Γ : Context.{0}) :
    external.argument Γ (smallProduct Γ).domain 23 = some (checkedArgument Γ) := by
  classical
  show (if 23 = 23 then
    if same : (smallProduct Γ).domain = (smallProduct Γ).domain
    then some (same ▸ checkedArgument Γ) else none else none) = _
  rw [ite_eq_left rfl, dite_eq_left rfl]

private abbrev supply := SignatureCompleteTerms.Supplier.classical (Value := Value) registry environment
private abbrev adapter := SignatureCompleteSignature.termAdapter identityHost external
private abbrev output : SignatureCompleteTerms.OutputReader environment Value :=
  SignatureCompleteTerms.ordinaryOutput environment full adapter

private abbrev nativeRead :=
  SignatureCompleteTerms.elaborateWithOutput registry environment external full supply adapter output

private def captured : Synthesized context := .member (natCode context) (literal context 7)
private def appliedFunction : Synthesized context :=
  .member (smallProduct context).form.name (smallFunction context 7)
private def start : Term context russellUniverse.{0} := Term.named (natCode context)
private abbrev atStart : Synthesized context := .code start
private abbrev locals : List (Value context) := [.core atStart, .core captured, .core appliedFunction]
private abbrev state : State.{0} Value := ⟨context, locals⟩

private abbrev method : SignatureCompleteTerms.Raw registry := .externalApply (.localVar 2) 23

private abbrev argumentCode := (checkedArgument context).term.name.thenMap (smallProduct context).body.name
private abbrev actualMember := (smallProduct context).apply (smallFunction context 7) (checkedArgument context)
private abbrev actualResult : Synthesized context := .member argumentCode actualMember

/-- Execute the original small-product application at the checked
    external token, keeping the exact dependent result member. -/
theorem written_external_method_reads :
    nativeRead context locals method = some (.core actualResult) := by
  change (external.product context (smallProduct context).form.name).bind _ = _
  rw [small_head_reads context, Option.bind_some]
  change (external.argument context (smallProduct context).domain 23).bind _ = _
  rw [small_argument_reads context]
  rfl

private theorem argument_code :
    argumentCode = natCode context :=
  Map.equal_of_apply_eq fun point => congrArg (natCode context).apply ((checkedArgument context).over point)

private abbrev binder := Binder.codes start.name
private abbrev opened := SignatureLargeApplication.weakenTerm binder.forget start

private theorem prepares :
    ∃ data, Binding.motive identityHost binder opened actualResult = some data ∧ data.1.code = opened.name := by
  have reflCode : binder.refl.thenMap opened.name = natCode context :=
    Map.equal_of_apply_eq fun point => congrArg (natCode context).apply (binder.refl_over point)
  have same := argument_code.trans reflCode.symm
  let converted : MemberAt (binder.refl.thenMap opened.name) := same ▸ actualMember
  have reads : identityHost.member (expected := binder.refl.thenMap opened.name) actualMember = some converted :=
    (identityHost.member_eq_some actualMember converted).mpr ⟨same, rfl⟩
  unfold Binding.motive
  change ∃ data, (identityHost.member (expected := binder.refl.thenMap opened.name) actualMember).bind _ = _ ∧ _
  rw [reads]
  exact ⟨_, rfl, rfl⟩

private def prepared := Classical.choose prepares

private def beta : CheckedBetaWithOutput registry environment external full supply adapter output locals
    (.localVar 0) (.localVar 2) method
    (.core (Binding.beta prepared.1 prepared.2.1 prepared.2.2)) :=
  ⟨⟨atStart, rfl, binder, rfl, opened, rfl, actualResult,
    congrArg (fun read => read.bind Value.eraseCore) written_external_method_reads,
    prepared.1, prepared.2.1, prepared.2.2, (Classical.choose_spec prepares).1⟩, rfl⟩

private abbrev source : Occurrence registry := .jBeta (.localVar 0) (.localVar 2) method

private abbrev reading : ReadingWithOutput environment external full supply adapter output locals source :=
  .computation beta

private abbrev root : SignatureCompleteTerms.Raw registry := .letE source.raw (.localVar 1)
private abbrev written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry)) := [.decode root]
private def declaration : SignatureGeneratedDeclarationProgram.DeclarationAddress written root := .first .decode
private def position : Position root source.raw := .descend .here .letValue

private abbrev declarationHost :=
  SignatureOutputAwareDeclarations.fullHostWithOutput registry environment external full supply output

private theorem written_declaration_checks :
    (SignatureCompleteSignature.elaborate declarationHost context locals written).isSome := by
  have rootRead : nativeRead context locals root = some (.core (.code start)) :=
    congrArg (fun outcome => outcome.bind (fun value : Value context => some ((value :: locals)[1]))) reading.lexical_exact
  have typeRead : declarationHost.code context locals root = some start := by
    change (nativeRead context locals root).bind _ = _
    rw [rootRead]
    rfl
  apply Option.isSome_of_eq_some
  apply (SignatureCompleteSignature.elaborate_iff declarationHost).mpr
  exact .extend ⟨_, .decode typeRead, rfl⟩ (.empty _ _)

private abbrev selected : SignatureOutputInferredSites.ScopedReading
    (external := external) (full := full) (supplier := supply) (output := output) source :=
  ⟨state, reading⟩

theorem written_external_beta_locates :
    SignatureOutputDeclarationScope.locateComputation registry environment external full supply output state declaration position =
      some selected := by
  unfold SignatureOutputDeclarationScope.locateComputation
  change (some state).bind _ = _
  let stamp (found : ReadingWithOutput environment external full supply adapter output locals source) :
      SignatureOutputInferredSites.ScopedReading
        (external := external) (full := full) (supplier := supply) (output := output) source := ⟨state, found⟩
  exact congrArg (Option.map stamp)
    (readWithOutput_replay environment external full supply adapter output locals reading)

private def resultCandidate : SignatureInferredResultSorts.Candidate sortNames diagram reading.binder.scope :=
  ⟨(), (), rfl, natCode _, SignatureInferredResultRealization.projection PresheafNat.natKan _⟩

private theorem motive_exact : reading.motive.code = resultCandidate.code :=
  (Classical.choose_spec prepares).2.trans (Map.equal_of_apply_eq fun _ => rfl)

private def classify : Classifies (J := sorts) (SortLabel := Unit) (VarLabel := Nat) context :=
  fun _ _ _ _ core shape profile => core = captured ∧ shape = .literal () 0 ∧ profile = ((), 0)

private def keep (index : Nat) (_ : Synthesized context) : Bool := index == 1

private def request : Request sortNames diagram Nat state reading :=
  ⟨⟨0, PUnit.unit⟩, Labels.numeric, classify, keep, sortEq, [resultCandidate]⟩

private def capturedSlot : Unique sortNames classify (PrefixState.empty (J := sorts) (VarLabel := Nat)) 1 captured :=
  ⟨⟨.literal () 0, ((), 0), .literal rfl, rfl, rfl, rfl⟩, fun ⟨_, _, _, _, rfl, rfl⟩ => rfl⟩

private def trace : request.Trace :=
  .omitted (.core appliedFunction) rfl appliedFunction rfl rfl
    (.retained (.core captured) rfl captured rfl rfl capturedSlot
      (.omitted (.core atStart) rfl atStart rfl rfl .done))

private theorem result_found : ∃ result, request.readSort = some result := by
  have accepted := (SignatureInferredResultSorts.resolve_iff identityHost reading.motive.code
    request.sortEq request.catalog).mpr ?_
  · exact ⟨_, (Option.some_get accepted).symm⟩
  · exact ⟨resultCandidate, List.mem_singleton_self _, motive_exact, fun other found _ =>
      congrArg SignatureInferredResultSorts.Candidate.sort (List.mem_singleton.mp found)⟩

private def checked : request.Checked :=
  ⟨trace, infer_replay request.labels sortNames state request.classes request.retain trace,
    Classical.choose result_found, Classical.choose_spec result_found⟩

private theorem captured_reads :
    (environment.host context).read (i := ()) (d := 0) captured = some (7 : Nat) := by
  let present : Nonempty (context.At 0) := ⟨PUnit.unit⟩
  change readOperand context captured = _
  unfold readOperand
  rw [dite_eq_left present]
  let point := Classical.choice present
  apply (chart.read_exact identityHost point captured 7).mpr
  exact ⟨rfl, congrArg (fun map : Map context PresheafNat.naturals => map.apply point)
    (SignatureInferredResultRealization.forget_name PresheafNat.natKan
      (⟨fun _ => 7, fun _ _ => rfl⟩ : Map context PresheafNat.naturals))⟩

private theorem provides : request.ProvidesInputs := by
  intro _ _ _ _ _ core shape profile classified
  change core = captured ∧ shape = .literal () 0 ∧ profile = ((), 0) at classified
  obtain ⟨rfl, rfl, rfl⟩ := classified
  exact ⟨(7 : Nat), captured_reads⟩

private theorem supplied_capture_seven :
    checked.operandTuple provides (Sum.inr PUnit.unit) = (7 : Nat) := by
  let slot : checked.site.parameters.inputs.scope.Variable := Sum.inr PUnit.unit
  let origin := checked.inputOrigin slot
  have source : locals[1]? = some origin.value := origin.found
  have value : origin.value = .core captured := (Option.some.inj source).symm
  have core : origin.core = captured := by
    have erased := origin.read
    rw [value] at erased
    exact (Option.some.inj erased).symm
  have actual := ((environment.host context).read_exact _ _).mpr (checked.operand_exact provides slot).2.2
  change (environment.host context).read origin.core = _ at actual
  change checked.operandTuple provides slot = _
  exact Option.some.inj (actual.symm.trans ((congrArg (fun entry => (environment.host context).read (i := ()) (d := 0)
    entry) core).trans captured_reads))

open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles)
open SignatureInferredComputationAssembly (BetaSites generatedPair)

private abbrev locations (_ : PUnit) : Location current (registry := registry) written :=
  ⟨root, declaration, source, position⟩

private abbrev Reached (index : PUnit) :=
  Located current (environment := environment) (external := external)
    (full := full) (supplier := supply) (output := output) state locations index

private def chosenLocation (index : PUnit) : Reached index := ⟨selected, written_external_beta_locates⟩

private def requests (index : PUnit) (located : Reached index) :
    Request sortNames diagram Nat located.val.1 located.val.2 :=
  congrArg Subtype.val (Located.unique current state locations (chosenLocation index) located) ▸ request

private theorem tuple (index : PUnit) (located : Reached index) : (requests index located).ProvidesInputs := by
  have same := Located.unique current state locations (chosenLocation index) located
  subst located
  change request.ProvidesInputs
  exact provides

private def profiles : Profiles current state locations requests :=
  fun index => ⟨chosenLocation index, checked⟩

private theorem profiles_read :
    SignatureOutputDeclarationAppend.Exact.inferAll current state locations requests = some profiles :=
  SignatureOutputDeclarationAppend.Exact.inferAll_of_profiles _ _ _ _ profiles

private abbrev sites := SignatureOutputDeclarationAppend.Exact.sites current state locations requests profiles
private abbrev betaIndex : BetaSites sites := ⟨PUnit.unit, True.intro⟩
private abbrev expanded := withCompanions sites
private abbrev header := Allocated.appendedHeader (Token := Unit) expanded earlier.compiled.headers
private abbrev fresh := Allocated.checked (Token := Unit) expanded
private abbrev before := earlier.compiled.headers
private abbrev pairs := generatedPair sites

private abbrev scopes (index : PUnit) := (profiles index).1.val.1
private abbrev readings (index : PUnit) := (profiles index).1.val.2
private abbrev inferredRequests (index : PUnit) := requests index (profiles index).1
private abbrev checks (index : PUnit) := (profiles index).2

private abbrev spellings (point : BetaSites sites) :=
  SignatureOutputGuardAssembly.spellings (Token := Unit) scopes readings inferredRequests checks point

private abbrev namesAt (point : BetaSites sites) := SignatureAppendedComputationGuards.variables earlier expanded
  (pairs point) (spellings point)

open SignatureSmallExternalClosureSemantics
open SignatureSymbolicClosures (SmallExternalSection)

private def smallSection : SmallExternalSection external context where
  code := (smallProduct context).form.name
  function := smallFunction context 7
  native := .core appliedFunction
  erased := rfl
  head := ⟨smallProduct context, rfl⟩
  resolves := small_head_reads context

/-- The actual small cut preserves the Russell coordinate of the
    captured member and the host reads that member as seven. -/
theorem application_reads_captured_seven :
    (environment.host context).read (i := ()) (d := 0) actualResult = some (7 : Nat) := by
  obtain ⟨selected, erase, agrees⟩ := constantApplication_chart (natDomain context)
    (Term.named (natCode context)) (literal context 7) (checkedArgument context)
  have same : actualResult = .member (natCode context) selected := Option.some.inj erase
  let present : Nonempty (context.At 0) := ⟨PUnit.unit⟩
  unfold SignatureUnifiedSurface.InfinitaryEnvironment.host
  change readOperand context (d := 0) actualResult = _
  rw [same]
  unfold readOperand
  rw [dite_eq_left present]
  let point := Classical.choice present
  apply (chart.read_exact identityHost point (.member (natCode context) selected) 7).mpr
  have recorded : chart.Observes identityHost point captured 7 :=
    (chart.read_exact identityHost point captured 7).mp (by
      have reads := captured_reads
      change readOperand context (d := 0) captured = _ at reads
      unfold readOperand at reads
      rw [dite_eq_left present] at reads
      exact reads)
  exact chart_observes_congr chart identityHost (literal context 7) selected agrees.symm point recorded

open SignatureSymbolicClosures (Assignment Closure Template)
open SignatureIntrinsicBoundaries (Symbolic)
open SignatureNestedInheritedOperands (localTable localTable_hole lexicalTuple)
open SignatureOutputClosureMethods (FunctionCaptures)

private abbrev betaOp (point : BetaSites sites) :=
  Allocated.appendedOp (Token := Unit) expanded before (pairs point).beta

private abbrev betaScope (point : BetaSites sites) := (header.signature.head (betaOp point)).inputs.scope

private abbrev oldSlot (point : BetaSites sites) : (betaScope point).Variable := Sum.inr PUnit.unit

private def denoteSlot (point : BetaSites sites) (slot : (betaScope point).Variable) :
    Symbolic before (namesAt point) ((betaScope point).sort slot) ((betaScope point).cube slot) :=
  let named := SignatureAppendedComputationGuards.variableNamed earlier expanded (pairs point) (spellings point) slot
  Symbolic.ofVariable named.val slot named.property

private def assignment (point : BetaSites sites) : Assignment before (namesAt point) (betaScope point) :=
  denoteSlot point

private def closingFunction (point : BetaSites sites) : Closure before (namesAt point) :=
  .capture (.externalSmall (fun token => token = 23) (fun _ _ => .ordinary (denoteSlot point (oldSlot point))))
    (assignment point)

private abbrev valuation (point : BetaSites sites) : (betaScope point).Env diagram :=
  lexicalTuple (state := state) (request := request) stagePrinting checked sites point rfl provides

private theorem capture_valuation (point : BetaSites sites) :
    valuation point (oldSlot point) = (7 : Nat) :=
  supplied_capture_seven

private theorem represented_function (point : BetaSites sites) :
    Closure.Interprets before (namesAt point) environment external context (valuation point)
      (closingFunction point) (.core appliedFunction) := by
  refine ⟨valuation point, (fun slot => .var slot), smallSection, rfl, ?_⟩
  intro token supported argument reached
  subst token
  have same := Option.some.inj (reached.symm.trans (small_argument_reads context))
  subst argument
  refine ⟨valuation point (oldSlot point), .var (oldSlot point), actualResult, rfl, ?_⟩
  change (environment.host context).read (i := ()) (d := 0) actualResult = _
  rw [capture_valuation]
  exact application_reads_captured_seven

private def functions (point : BetaSites sites) (index : Nat) : Option (Closure before (namesAt point)) :=
  if index = 2 then some (closingFunction point) else none

private def fixtureCaptures (point : BetaSites sites) :
    FunctionCaptures (state := state) (request := request)
      stagePrinting beta checked sites point rfl (spellings point) provides where
  functions := functions point
  pending index closure found := by
    by_cases slot : index = 2
    · simp only [functions, ite_eq_left slot] at found
      obtain rfl := Option.some.inj found
      rfl
    · simp only [functions, ite_eq_right slot] at found
      cases found
  represented index closure _ found := by
    by_cases slot : index = 2
    · subst index
      have identifies : closingFunction point = closure := Option.some.inj found
      subst closure
      exact ⟨_, rfl, represented_function point⟩
    · simp only [functions, ite_eq_right slot] at found
      cases found

private abbrev localEntries (point : BetaSites sites) :=
  localTable (state := state) (request := request)
    stagePrinting checked sites point rfl (spellings point)

private theorem function_omitted (point : BetaSites sites) :
    (localEntries point)[2]? = some none :=
  localTable_hole (state := state) (request := request)
    stagePrinting checked sites point rfl (spellings point) 2 (by decide) rfl

private abbrev stack (point : BetaSites sites) :=
  SignatureOutputClosureMethods.capturedEntries (state := state) (request := request)
    stagePrinting beta checked sites point rfl (spellings point) provides (fixtureCaptures point)

private theorem function_found (point : BetaSites sites) :
    (stack point)[2]? = some (some (closingFunction point)) :=
  SignatureSymbolicClosures.captureStack_function (functions point) 2 (function_omitted point)

private abbrev printedLocal (point : BetaSites sites) :=
  SignatureAppendedComputationGuards.variableNamed earlier expanded (pairs point) (spellings point) (oldSlot point)

private def projected (point : BetaSites sites) : Closure before (namesAt point) :=
  .capture (.ordinary (denoteSlot point (oldSlot point))) (assignment point)

private theorem projected_readback (point : BetaSites sites) :
    (projected point).readback = some ⟨(), 0, denoteSlot point (oldSlot point)⟩ :=
  constantProjection_readback before (namesAt point) (namesAt point) (assignment point) (oldSlot point)
    (printedLocal point).val (printedLocal point).property

private theorem selected_token_steps (point : BetaSites sites) :
    Closure.ExternalSmall (closingFunction point) 23 (projected point) :=
  constantProjection_steps before (namesAt point) (namesAt point) (assignment point) (fun token => token = 23)
    (oldSlot point) (printedLocal point).val (printedLocal point).property rfl

private abbrev methodsFound (point : BetaSites sites) :=
  SignatureOutputClosureMethods.readAt (state := state) (inference := request)
    stagePrinting sites point (spellings point) reading checked rfl provides (fixtureCaptures point)

private theorem represented_available (point : BetaSites sites) : (methodsFound point).isSome :=
  (SignatureOutputClosureMethods.read_iff (method := method) stagePrinting sites point (spellings point) (stack point)).mpr
    ⟨⟨projected point, .externalApply (.localVar (function_found point)) (selected_token_steps point),
      denoteSlot point (oldSlot point), projected_readback point⟩⟩

private def methodWitness (point : BetaSites sites) :=
  (methodsFound point).get (represented_available point)

private abbrev lexicalHeads := SignatureLexicalBoundaryLowering.HeadNames.numeric before stagePrinting.oldRoot stagePrinting.token

private theorem settled_result (point : BetaSites sites) {closed : Closure before (namesAt point)}
    (checkedDispatch : SignatureSymbolicClosures.Dispatches before (namesAt point) registry lexicalHeads
      (SignatureNestedInheritedOperands.structural stagePrinting (namesAt point)) (stack point) method closed) :
    closed = projected point := by
  cases checkedDispatch with
  | externalApply source step =>
    cases source with
    | localVar found =>
      have known := Option.some.inj (Option.some.inj (found.symm.trans (function_found point)))
      cases known
      cases step
      rfl
    | ordinary _ => cases step
  | ordinary source =>
    cases source with
    | extension _ contradiction => exact contradiction.elim

private theorem represented_body (point : BetaSites sites) :
    (methodWitness point).body = denoteSlot point (oldSlot point) := by
  let accepted := methodWitness point
  have normalized := settled_result point accepted.dispatch
  have compared := Option.some.inj (accepted.readback.symm.trans
    ((congrArg Closure.readback normalized).trans (projected_readback point)))
  exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj compared).2)).2

open SignatureOutputRepresentedMethodDriver (CapturesFor)
open SignatureOutputGeneratedGuardDriver (PreparedWithMethod MethodReader readMethods)

private def representations (seen : Profiles current state locations requests) (point : BetaSites
    (SignatureOutputDeclarationAppend.Exact.sites current state locations requests seen)) :
    Option (CapturesFor current state locations requests tuple stagePrinting rfl seen point) := by
  have same := Option.some.inj (profiles_read.symm.trans
    (SignatureOutputDeclarationAppend.Exact.inferAll_of_profiles _ _ _ _ seen))
  subst seen
  exact some (fixtureCaptures point)

private abbrev closureReader :=
  SignatureOutputRepresentedMethodDriver.closureMethodReader current state locations requests tuple stagePrinting rfl
    profiles (representations profiles)

private def closureRead (point : BetaSites sites) : closureReader.Read point :=
  ⟨fixtureCaptures point, methodWitness point⟩

private theorem closure_reader_replays (point : BetaSites sites) :
    closureReader.read point = some (closureRead point) := by
  let lift (accepted : SignatureOutputClosureMethods.ReadAt (state := state) (inference := request)
      stagePrinting sites point (spellings point) reading checked rfl provides (fixtureCaptures point)) :
      closureReader.Read point :=
    ⟨fixtureCaptures point, accepted⟩
  exact congrArg (Option.map lift) (Option.some_get (represented_available point)).symm

private abbrev olderReader :=
  SignatureOutputGeneratedGuardDriver.inheritedReaders current state locations requests profiles stagePrinting rfl

private abbrev basedReader :=
  SignatureOutputGeneratedGuardDriver.basedMethodReader current state locations requests profiles stagePrinting rfl

private abbrev preceding :=
  SignatureOutputGeneratedGuardDriver.basedReaders current state locations requests profiles stagePrinting rfl

private theorem previous_readers_decline (point : BetaSites sites) : preceding.read point = none := by
  have unseen : basedReader.read point = none := by
    cases found : basedReader.read point with
    | none => rfl
    | some accepted =>
      have impossible := accepted.2.routed
      change none = some (locations accepted.1) at impossible
      cases impossible
  let lift (found : Option (basedReader.Read point)) : Option (preceding.Read point) :=
    found.map Sum.inr
  exact congrArg lift unseen

private abbrev chosenReader :=
  SignatureOutputRepresentedMethodDriver.methodReader current state locations requests tuple stagePrinting rfl
    profiles (representations profiles)

private def chosenRead (point : BetaSites sites) : chosenReader.Read point :=
  .inr (closureRead point)

private theorem chosen_reader_replays (point : BetaSites sites) :
    chosenReader.read point = some (chosenRead point) :=
  MethodReader.orElse_replay_next preceding closureReader point (closureRead point)
    (previous_readers_decline point) (closure_reader_replays point)

private def reifyFamily (seen : Profiles current state locations requests) :
    SignatureOutputGeneratedGuardDriver.Reification current state locations requests seen :=
  fun _ _ _ _ _ _ field => field = .free

private abbrev reification := reifyFamily profiles

private def plans : SignatureOutputGuardAssembly.Plans earlier scopes readings inferredRequests checks reification :=
  fun _ => .omitted (.retained ⟨.free, rfl, fun _ same => same⟩ (.omitted .done))

private theorem methods_read :
    readMethods current state locations requests profiles chosenReader = some chosenRead := by
  let call := readMethods current state locations requests profiles chosenReader
  have present : call.isSome := (SignatureOutputGeneratedGuardDriver.readMethods_iff _ _ _ _ _ _).mpr
    fun point => Option.isSome_of_eq_some (chosen_reader_replays point)
  let actual := call.get present
  have read : call = some actual := (Option.some_get present).symm
  exact read.trans (congrArg some (funext fun point =>
    Option.some.inj ((SignatureOutputGeneratedGuardDriver.readMethods_exact _ _ _ _ _ _ read point).symm.trans
      (chosen_reader_replays point))))

private def representedPrepared :
    PreparedWithMethod current state locations requests profiles chosenReader reification :=
  ⟨plans, SignatureOutputGuardAssembly.inferPlans_replay _ _ _ _ _ _ plans, chosenRead, methods_read⟩

private abbrev symbolicMethods := fun point : BetaSites sites => chosenReader.symbolic point (chosenRead point)

/-- The symbolic upper guard is the original retained variable
    selected by the real small external cut. -/
theorem captured_application_guard (point : BetaSites sites) :
    (symbolicMethods point).code = .var (oldSlot point) := by
  exact congrArg (fun term => (SignatureNestedInheritedOperands.widen fresh term).code) (represented_body point)

private def namedPlans :
    SignatureOutputGuardAssembly.NamedPlans earlier scopes readings inferredRequests checks reification plans :=
  fun address => by
    cases address <;> exact ⟨.extend .empty (fun _ => none), .extend .empty (fun _ => .absent)⟩

private theorem pointwise : representedPrepared.OriginalPrefixes namedPlans := by
  intro point
  cases point
  refine ⟨⟨none, .absent⟩, ?_, rfl⟩
  intro impossible
  cases impossible

private theorem licensed : representedPrepared.UpperLicenses namedPlans := by
  intro point
  change (symbolicMethods point).code.Licensed _ chain _
  rw [captured_application_guard]
  exact .var (oldSlot point)

private theorem guardProof :
    SignatureOutputGuardAssembly.Licenses earlier scopes readings inferredRequests checks reification plans symbolicMethods namedPlans :=
  ⟨SignatureOutputGuardAssembly.prefixes_of_original earlier scopes readings inferredRequests checks
    reification plans symbolicMethods namedPlans pointwise, licensed⟩

private abbrev runtime :=
  SignatureOutputGeneratedGuardDriver.expandedRuntime current state locations requests profiles tuple

private def companion : CompanionWithOutput beta :=
  Classical.choice (CompanionWithOutput.available beta (fun _ => rfl) (fun _ => rfl))

private def installed :
    SignatureOutputComputationAppend.Installed runtime representedPrepared.additions :=
  ⟨SignatureOutputGuardAssembly.admission earlier scopes readings inferredRequests checks reification plans
    symbolicMethods namedPlans guardProof, fun address => by
      cases address with
      | inl point => exact reading
      | inr point => exact companion.reading⟩

private def accepted :
    SignatureOutputRepresentedMethodDriver.Accepted current state locations requests tuple stagePrinting rfl
      reifyFamily representations :=
  ⟨_, (Option.some_get written_declaration_checks).symm, profiles, profiles_read, representedPrepared, installed⟩

/-- The public driver checks the actual decoded declaration with
    the represented small external method and its generated guard. -/
theorem written_small_external_method_compiles :
    SignatureOutputRepresentedMethodDriver.compileWithRepresentedMethods current state locations requests tuple stagePrinting
      rfl reifyFamily representations = some accepted :=
  SignatureOutputRepresentedMethodDriver.compileWithRepresentedMethods_replay _ _ _ _ _ _ _ _ _ accepted

private theorem native_applies :
    SignatureSymbolicClosures.nativeSmallApply external (.core appliedFunction) 23 = some (.core actualResult) :=
  (smallSection.applies 23 _).mpr ⟨checkedArgument context, small_argument_reads context, rfl⟩

/-- The generated projection realizes the method of the actual native
    application, under the tuple selected by the written occurrence. -/
theorem small_external_projection_realizes (point : BetaSites sites) :
    SignatureIntrinsicBoundaries.Realizes before (namesAt point) environment context (valuation point)
      (denoteSlot point (oldSlot point)) (.core actualResult) :=
  Closure.readback_sound ((selected_token_steps point).interprets (represented_function point) native_applies)
    (projected_readback point)

private abbrev betaAddress : CompanionAddresses sites := .inl PUnit.unit
private abbrev lowerAddress : CompanionAddresses sites := .inr betaIndex
private abbrev sequel := installed.step.next.compiled
private abbrev seed := installed.seed rows
private abbrev freeRows := installed.freeRows rows
private abbrev carrier := (sequel.Free seed).carrier ()
private abbrev includeSeed := (installed.unit rows).component ()
private abbrev betaRow := installed.generatedRow rows betaAddress PUnit.unit

private theorem meaning_beta : runtime.interpretation betaAddress reading = checked.interpretation := by
  rfl

private theorem meaning_companion :
    runtime.interpretation lowerAddress companion.reading = companion.companionInterpretation checked.interpretation := by
  rfl

theorem small_external_lower_is_companion :
    carrier.restrict (installed.observedOutput rows betaAddress PUnit.unit) (CubeSub.close false) =
      installed.observedOutput rows lowerAddress PUnit.unit := by
  have faces := installed.observedOutput_beta_faces rows betaAddress PUnit.unit beta rfl companion
  have observed := installed.observedOutput_exact rows lowerAddress PUnit.unit
  change installed.observedOutput rows lowerAddress PUnit.unit =
    includeSeed.apply (companion.reading.evaluate (runtime.interpretation lowerAddress companion.reading) PUnit.unit) at observed
  have lower := observed.trans (congrArg (fun meaning => includeSeed.apply (companion.reading.evaluate meaning PUnit.unit))
    meaning_companion)
  have reflected := faces.1
  change carrier.restrict (installed.observedOutput rows betaAddress PUnit.unit) (CubeSub.close false) =
    includeSeed.apply (companion.reading.evaluate (companion.companionInterpretation
      (runtime.interpretation betaAddress reading)) PUnit.unit) at reflected
  exact (reflected.trans (congrArg (fun meaning => includeSeed.apply
    (companion.reading.evaluate (companion.companionInterpretation meaning) PUnit.unit)) meaning_beta)).trans lower.symm

private abbrev plansExpanded :=
  SignatureOutputGuardAssembly.expandedPlans earlier scopes readings inferredRequests checks reification plans

private abbrev rawDomains := SignatureAppendedDomainAssembly.rawDomains earlier expanded plansExpanded

private abbrev domainsRead := SignatureOutputGuardAssembly.domainsRead earlier scopes readings inferredRequests checks
  reification plans symbolicMethods namedPlans

private abbrev signedPath : sequel.scope.direct.Cell :=
  SignatureAppendedComputationGuards.freshName earlier expanded pairs spellings symbolicMethods rawDomains domainsRead betaIndex

private theorem signed_subject : sequel.written.cell signedPath = installed.batch.operation betaAddress :=
  SignatureAppendedComputationGuards.fresh_subject earlier expanded pairs spellings symbolicMethods rawDomains domainsRead betaIndex

private theorem signed_degree : sequel.written.dimension signedPath = 0 :=
  SignatureAppendedComputationGuards.fresh_dimension earlier expanded pairs spellings symbolicMethods rawDomains domainsRead betaIndex

private theorem signed_upper : HEq ((sequel.written.identity signedPath).endpoint true) (symbolicMethods betaIndex).code := by
  have compare :
      ∀ {first next : (d : Nat) × DeclarativeRaw.Named.Cell Nat header.names d},
        first = next → ∀ (start : first.2.Checked) (finish : next.2.Checked),
          HEq start finish → HEq (start.ends true).code (finish.ends true).code := by
    rintro _ _ rfl start finish same
    obtain rfl := eq_of_heq same
    rfl
  exact compare
    (SignatureAppendedComputationGuards.fresh_named_cell earlier expanded pairs spellings symbolicMethods rawDomains domainsRead betaIndex)
    (sequel.scope.cells signedPath)
    (SignatureAppendedComputationGuards.checkedCell earlier expanded (pairs betaIndex) (spellings betaIndex)
      (symbolicMethods betaIndex))
    (SignatureAppendedComputationGuards.fresh_cell_exact earlier expanded pairs spellings symbolicMethods rawDomains domainsRead betaIndex)

private theorem check_upper {op : header.signature.Operation} {dimension : Nat}
    (path : Signature.IdentityConstructor header.signature op dimension)
    (subject : op = installed.batch.operation betaAddress) (degree : dimension = 0)
    (cap : HEq (path.endpoint true) (symbolicMethods betaIndex).code)
    (licensed : let actual : freeRows.Row op := subject.symm ▸ betaRow
      DemandTerm.Eval freeRows (fun slot => freeRows.input actual slot) ((path.endpoint true).lower chain)
        (((sequel.Free seed).carrier _).restrict (freeRows.output actual) (path.face true))) :
    carrier.restrict (installed.observedOutput rows betaAddress PUnit.unit) (CubeSub.close true) =
      includeSeed.apply (7 : Nat) := by
  subst op
  subst dimension
  let actual := fun slot => freeRows.input betaRow slot
  change DemandTerm.Eval freeRows actual ((path.endpoint true).lower chain)
    (carrier.restrict (installed.observedOutput rows betaAddress PUnit.unit) (CubeSub.close true)) at licensed
  rw (config := { transparency := .default }) [eq_of_heq cap, captured_application_guard] at licensed
  have follows := TargetEvaluation.unique freeRows actual (sequel.free_full seed).functional _ licensed
    (DemandTerm.Eval.var (records := freeRows) (env := actual) (oldSlot betaIndex))
  have seven := (installed.generated_exact rows betaAddress PUnit.unit).1 (oldSlot betaIndex)
  exact follows.trans (seven.trans (congrArg includeSeed.apply supplied_capture_seven))

theorem small_external_upper_is_capture :
    carrier.restrict (installed.observedOutput rows betaAddress PUnit.unit) (CubeSub.close true) =
      includeSeed.apply (7 : Nat) := by
  apply check_upper (sequel.written.identity signedPath) signed_subject signed_degree signed_upper
  exact (sequel.original_endpoint freeRows (sequel.free_is_source_model seed) signedPath true
    (signed_subject.symm ▸ betaRow)).2

end
end NatCubical.Glue.Sections.SignatureSmallExternalMethodExample
