import CubicalSignatureOutputLocatedMethodDriver
import CubicalSignatureLocatedMethodReader
import CubicalSignatureLocatedBasedMethod
import CubicalSignatureOutputRepresentedMethodDriver
import CubicalSignatureConstructorObservation

namespace NatCubical.Glue.Sections.SignatureRepresentedPositiveMethodExample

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
private abbrev binder := Binder.codes start.name
private abbrev opened := SignatureLargeApplication.weakenTerm binder.forget start

private theorem constant_code {Γ Δ : Context.{0}} (change : Map Δ Γ) :
    change.thenMap (motiveCode Γ) = motiveCode Δ :=
  Map.equal_of_apply_eq fun _ => rfl

private def classify (dimension : Nat) :
    Classifies (J := sorts) (SortLabel := Unit) (VarLabel := Nat) context :=
  fun _ _ _ _ core shape profile => core = retainedMethod ∧ shape = .literal () dimension ∧ profile = ((), dimension)

private def keep (_ : Nat) : Synthesized context → Bool
  | .member _ _ => true
  | _ => false

private def declaredSlot (dimension : Nat) :
    Unique sortNames (classify dimension) (PrefixState.empty (J := sorts) (VarLabel := Nat)) 1 retainedMethod :=
  ⟨⟨.literal () dimension, ((), dimension), .literal rfl, rfl, rfl, rfl⟩,
    fun ⟨_, _, _, _, rfl, rfl⟩ => rfl⟩

private theorem reads_seven (dimension : Nat) :
    readOperand context (d := dimension) retainedMethod = some 7 := by
  let present : Nonempty (context.At dimension) := ⟨PUnit.unit⟩
  unfold readOperand
  rw [dite_eq_left present]
  let point := Classical.choice present
  apply (chart.read_exact identityHost point retainedMethod 7).mpr
  exact ⟨rfl, congrArg (fun map : Map context PresheafNat.naturals => map.apply point)
    (SignatureInferredResultRealization.forget_name PresheafNat.natKan (seven context))⟩

open SignatureSymbolicProjectionApplications (positiveSection positiveSection_chart ErasesAt)
open SignatureConstructorApplications (UnarySection)

private abbrev nativeSection := positiveSection (Map.identityMap context) start
private abbrev positiveLocals : List (Value context) := [.core atStart, .core retainedMethod, nativeSection.value]
private abbrev writtenMethod : SignatureCompleteTerms.Raw registry := .positiveApply (.localVar 2) (.localVar 1)
private abbrev selectedArgument : nativeSection.CheckedArgument := nativeMethod
private abbrev appliedMethod : Value context := nativeSection.instantiate selectedArgument
private abbrev completeRead : SignatureCompleteTerms.Raw registry → Option (Value context) :=
  SignatureCompleteTerms.elaborateWithOutput registry environment external full supply adapter output context positiveLocals

private theorem selectedArgument_reads :
    identityHost.member nativeMethod = some selectedArgument :=
  (identityHost.member_eq_some nativeMethod selectedArgument).mpr ⟨rfl, rfl⟩

theorem positive_reads : completeRead writtenMethod = some appliedMethod := by
  change Value.positiveApply identityHost nativeSection.value (.core retainedMethod) = some appliedMethod
  exact (nativeSection.applies _ _ _).mpr
    ⟨motiveCode context, nativeMethod, selectedArgument, rfl, selectedArgument_reads, rfl⟩

private theorem native_chart :
    ErasesAt appliedMethod (motiveCode context)
      (nativeMethod.term.name.thenMap (Russell.decoded.reindexFamilyMap (motiveCode context)).value) :=
  positiveSection_chart (Map.identityMap context) start selectedArgument

private theorem positive_beta_kernel :
    ∃ (methodValue : Synthesized context), ∃ data,
      appliedMethod.eraseCore = some methodValue ∧
      Binding.motive identityHost binder opened methodValue = some data ∧
      data.1.code = opened.name := by
  obtain ⟨method, erased, _⟩ := native_chart
  have same : binder.refl.thenMap opened.name = motiveCode context :=
    Map.equal_of_apply_eq fun point => congrArg (motiveCode context).apply (binder.refl_over point)
  let moved : MemberAt (binder.refl.thenMap opened.name) := same.symm ▸ method
  have reads : identityHost.member (expected := binder.refl.thenMap opened.name) method = some moved :=
    (identityHost.member_eq_some method moved).mpr ⟨same.symm, rfl⟩
  refine ⟨.member (motiveCode context) method, ?_⟩
  unfold Binding.motive
  change ∃ data, _ ∧ (identityHost.member (expected := binder.refl.thenMap opened.name) method).bind _ = _ ∧ _
  rw [reads]
  exact ⟨_, erased, rfl, rfl⟩

private def checkedKernel := Classical.choose (Classical.choose_spec positive_beta_kernel)
private abbrev checkedMethod := Classical.choose positive_beta_kernel
private abbrev positiveSource : Occurrence registry := .jBeta (.localVar 0) (.localVar 2) writtenMethod

private def positiveBeta : CheckedBetaWithOutput registry environment external full supply adapter output positiveLocals
    (.localVar 0) (.localVar 2) writtenMethod
    (.core (Binding.beta checkedKernel.1 checkedKernel.2.1 checkedKernel.2.2)) :=
  ⟨⟨atStart, rfl, binder, rfl, opened, rfl, checkedMethod, by
      change (completeRead writtenMethod).bind Value.eraseCore = some checkedMethod
      rw [positive_reads, Option.bind_some]
      exact (Classical.choose_spec (Classical.choose_spec positive_beta_kernel)).1,
      checkedKernel.1, checkedKernel.2.1, checkedKernel.2.2,
      (Classical.choose_spec (Classical.choose_spec positive_beta_kernel)).2.1⟩, rfl⟩

private abbrev positiveReading :
    ReadingWithOutput environment external full supply adapter output positiveLocals positiveSource :=
  .computation positiveBeta

theorem native_positive_beta_reads :
    completeRead positiveSource.raw = some positiveReading.lexicalValue := positiveReading.lexical_exact

private abbrev positiveState : State.{0} Value := ⟨context, positiveLocals⟩

private def positiveCandidate : SignatureInferredResultSorts.Candidate sortNames diagram positiveReading.binder.scope where
  token := ()
  sort := ()
  declared := rfl
  code := motiveCode _
  project := SignatureInferredResultRealization.projection PresheafNat.natKan _

private def positiveRequest : Request sortNames diagram Nat positiveState positiveReading :=
  ⟨⟨0, PUnit.unit⟩, Labels.numeric, classify 0, keep, inferInstanceAs (DecidableEq Unit), [positiveCandidate]⟩

private def positiveTrace : positiveRequest.Trace :=
  .erased nativeSection.value rfl rfl
    (.retained (.core retainedMethod) rfl retainedMethod rfl rfl (declaredSlot 0)
      (.omitted (.core atStart) rfl atStart rfl rfl .done))

private theorem positive_result_infers : ∃ result, positiveRequest.readSort = some result := by
  have accepted := (SignatureInferredResultSorts.resolve_iff identityHost positiveReading.motive.code
    positiveRequest.sortEq positiveRequest.catalog).mpr ?_
  · exact ⟨_, (Option.some_get accepted).symm⟩
  · have matchCode : positiveReading.motive.code = positiveCandidate.code :=
      (Classical.choose_spec (Classical.choose_spec positive_beta_kernel)).2.2.trans (constant_code _)
    exact ⟨positiveCandidate, List.mem_singleton_self _, matchCode, fun other found _ =>
      congrArg SignatureInferredResultSorts.Candidate.sort (List.mem_singleton.mp found)⟩

private def positiveChecked : positiveRequest.Checked :=
  ⟨positiveTrace, infer_replay positiveRequest.labels sortNames positiveState positiveRequest.classes
    positiveRequest.retain positiveTrace, Classical.choose positive_result_infers,
    Classical.choose_spec positive_result_infers⟩

theorem positive_request_replays : positiveRequest.infer = some positiveChecked :=
  positiveRequest.infer_replay positiveChecked

private theorem positiveProvides : positiveRequest.ProvidesInputs := by
  intro _ _ _ _ _ core shape profile classified
  change core = retainedMethod ∧ shape = .literal () 0 ∧ profile = ((), 0) at classified
  obtain ⟨rfl, rfl, rfl⟩ := classified
  exact ⟨(7 : Nat), reads_seven 0⟩

open SignatureInferredComputationAssembly (BetaSites generatedPair)
open SignatureSymbolicClosures (Assignment Closure Captures)
open SignatureSymbolicProjectionApplications
open SignatureNestedInheritedOperands (localTable localTable_hole localTable_lookup lexicalTuple)
open SignatureOutputClosureMethods (FunctionCaptures capturedEntries)

private abbrev sites (_ : PUnit) := positiveChecked.site
private abbrev position : BetaSites sites := ⟨PUnit.unit, trivial⟩
private abbrev positiveSpelling :=
  SignatureOutputGuardAssembly.spellings (Token := Unit) (fun _ : PUnit => positiveState)
    (fun _ => positiveReading) (fun _ => positiveRequest) (fun _ => positiveChecked) position
private abbrev names :=
  SignatureAppendedComputationGuards.variables earlier (withCompanions sites) (generatedPair sites position) positiveSpelling
private abbrev old := earlier.compiled.headers
private abbrev capturedScope : DemandScope sorts := ⟨PEmpty, PEmpty.elim, PEmpty.elim⟩
private abbrev capturedNames : Names Nat capturedScope.Variable where
  lookup _ := none
  denotes _ _ := False
  exact _ _ := by simp
private abbrev capturedValues : capturedScope.Env diagram := PEmpty.elim
private abbrev assignment : Assignment old names capturedScope := fun slot => slot.elim

private abbrev openedNames : Names Nat (capturedScope.bindValue () 0).Variable where
  lookup index := if index = 0 then some (.inl PUnit.unit) else none
  denotes index _ := index = 0
  exact index slot := by
    cases slot with
    | inl value => cases value; simp
    | inr impossible => exact impossible.elim

private abbrev represented : Closure old names :=
  positiveProjection old capturedNames names assignment openedNames 0 rfl

private theorem native_chart_coherent : MemberChartCoherence old environment (Γ := context) := by
  intro code first next i d cube same observed
  change readOperand context (.member code first) = some cube at observed
  change readOperand context (.member code next) = some cube
  let present : Nonempty (context.At d) := ⟨PUnit.unit⟩
  unfold readOperand at observed ⊢
  rw [dite_eq_left present] at observed ⊢
  let atPoint := Classical.choice present
  have firstAt := (chart.read_exact identityHost atPoint (.member code first) cube).mp observed
  obtain ⟨compatible, firstAt⟩ := firstAt
  have codeEq : code = motiveCode context := compatible
  subst code
  apply (chart.read_exact identityHost atPoint (.member _ next) cube).mpr
  refine ⟨rfl, ?_⟩
  change (SignatureInferredResultRealization.projection PresheafNat.natKan context).apply
      (next.term.name.apply atPoint) = cube
  have firstValue := congrArg (fun map : Map context Russell.decoded.total => map.apply atPoint) same
  have pairValue : first.term.name.apply atPoint = next.term.name.apply atPoint :=
    Sigma.ext ((first.atParameter atPoint).trans (next.atParameter atPoint).symm) (Sigma.ext_iff.mp firstValue).2
  rw [← pairValue]
  exact firstAt

/-- The original operand model observes seven at the actual checked
positive application, using the same chart as for the retained argument. -/
theorem checked_positive_method_is_seven :
    (environment.host context).read (i := ()) (d := 0) positiveBeta.inputs.methodValue = some (7 : Nat) := by
  obtain ⟨member, erased, named⟩ := native_chart
  have original := (Classical.choose_spec (Classical.choose_spec positive_beta_kernel)).1
  have exactMethod := Option.some.inj (original.symm.trans erased)
  change readOperand context (d := 0) (Classical.choose positive_beta_kernel) = some 7
  rw [exactMethod]
  exact native_chart_coherent nativeMethod member (i := ()) named.symm (reads_seven 0)

private def localFunctions : FunctionCaptures stagePrinting (state := positiveState) positiveBeta (request := positiveRequest) positiveChecked sites position rfl
    positiveSpelling positiveProvides where
  functions index := if index = 2 then some represented else none
  pending := by
    intro index closure found
    split at found
    · cases Option.some.inj found
      rfl
    · cases found
  represented := by
    intro index closure _ found
    split at found
    · rename_i atIndex
      subst index
      cases Option.some.inj found
      exact ⟨nativeSection.value, rfl, positiveProjection_interprets old capturedNames names assignment openedNames
        0 rfl environment external (Map.identityMap context) start capturedValues native_chart_coherent (fun slot => slot.elim)⟩
    · cases found

open SignatureIntrinsicBoundaries (Symbolic Local)
open SignatureNestedInheritedOperands (localEntry)
open SignatureSymbolicClosures (Dispatches)
open SignatureOutputClosureMethods (Supported)

private abbrev entries :=
  capturedEntries stagePrinting (state := positiveState) positiveBeta (request := positiveRequest) positiveChecked
    sites position rfl positiveSpelling positiveProvides localFunctions

private theorem real_function :
    entries[2]? = some (some represented) := by
  apply SignatureSymbolicClosures.captureStack_function
  exact localTable_hole stagePrinting (state := positiveState) positiveChecked sites position rfl positiveSpelling 2
    (by decide) rfl

private abbrev rawSlot : positiveChecked.trace.final.Scope := .inr PUnit.unit
private abbrev operandEntry : Local old names :=
  localEntry stagePrinting (state := positiveState) positiveChecked sites position rfl positiveSpelling rawSlot
private abbrev operandStored : entries[1]? = some (some (.direct operandEntry.2.2)) :=
  SignatureSymbolicClosures.captureStack_retained _ 1
    (localTable_lookup stagePrinting (state := positiveState) positiveChecked sites position rfl positiveSpelling
      1 rawSlot rfl)

private abbrev PosMethod := Supported stagePrinting sites position positiveSpelling entries writtenMethod

private theorem positive_degree : (generatedPair sites position).degree = 0 := rfl

private theorem sort_unit (given : sorts.Obj) : given = () := by
  cases given
  rfl

private def regrade {first next : sorts.Obj} {d e : Nat}
    (sortEq : first = next) (degreeEq : d = e)
    (body : Symbolic old names first d) : Symbolic old names next e := by
  cases sortEq
  cases degreeEq
  exact body

private theorem regrade_read {first next : sorts.Obj} {d e : Nat}
    (sortEq : first = next) (degreeEq : d = e) (body : Symbolic old names first d) :
    (⟨first, d, body⟩ : Local old names) = ⟨next, e, regrade sortEq degreeEq body⟩ := by
  cases sortEq
  cases degreeEq
  rfl

private def accepted : PosMethod := by
  have grade : operandEntry.2.1 = 0 := rfl
  have sourceSort : operandEntry.1 = () := sort_unit _
  have resultSort : (generatedPair sites position).sort = () := sort_unit _
  let argument := regrade sourceSort grade operandEntry.2.2
  have asLocal : operandEntry = ⟨(), 0, argument⟩ := regrade_read sourceSort grade operandEntry.2.2
  let out := positiveOutput old names assignment openedNames 0 rfl argument
  have output : out.readback = some ⟨(), 0, argument⟩ :=
    positiveProjection_reads old names assignment openedNames 0 rfl argument
  let exactBody := regrade resultSort.symm positive_degree.symm argument
  have exactReadback : out.readback = some ⟨_, _, exactBody⟩ :=
    output.trans (congrArg some (regrade_read resultSort.symm positive_degree.symm argument))
  exact ⟨out, .positiveApply (.localVar real_function) (.localVar operandStored)
    (show (Closure.direct operandEntry.2.2).readback = some ⟨(), 0, argument⟩ from congrArg some asLocal)
    (positiveProjection_steps _ _ _ _ _ _ _ argument), exactBody, exactReadback⟩

theorem automatic_positive_method_reads :
    (SignatureOutputClosureMethods.readAt stagePrinting (state := positiveState) sites position positiveSpelling
       positiveReading (inference := positiveRequest) positiveChecked rfl positiveProvides localFunctions).isSome :=
  (SignatureOutputClosureMethods.read_iff stagePrinting sites position positiveSpelling entries).mpr ⟨accepted⟩

open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles)
open SignatureOutputRepresentedMethodDriver
open SignatureOutputGeneratedGuardDriver (MethodReader PreparedWithMethod)

private abbrev rawRoot : SignatureCompleteTerms.Raw registry :=
  .letE positiveSource.raw (.localVar 1)
private abbrev written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry)) :=
  [.decode rawRoot]
private def declaration : SignatureGeneratedDeclarationProgram.DeclarationAddress written rawRoot :=
  .first .decode
private def occurrence : Position rawRoot positiveSource.raw := .descend .here .letValue
private abbrev declarationHost :=
  SignatureOutputAwareDeclarations.fullHostWithOutput registry environment external full supply output

private theorem native_root : completeRead rawRoot = some (.core (.code start)) := by
  change (completeRead positiveSource.raw).bind (fun result => some ((result :: positiveLocals)[1])) = _
  rw [native_positive_beta_reads]
  rfl

private theorem native_declaration :
    (SignatureCompleteSignature.elaborate declarationHost context positiveLocals written).isSome := by
  have decoded : declarationHost.code context positiveLocals rawRoot = some start := by
    change (completeRead rawRoot).bind _ = _
    rw [native_root]
    rfl
  apply Option.isSome_of_eq_some
  exact (SignatureCompleteSignature.elaborate_iff declarationHost).mpr
    (.extend ⟨_, .decode decoded, rfl⟩ (.empty _ _))

private abbrev locations (_ : PUnit) : Location current (registry := registry) written :=
  ⟨rawRoot, declaration, positiveSource, occurrence⟩
private abbrev actualLocation (index : PUnit) :=
  Located current (environment := environment) (external := external)
    (full := full) (supplier := supply) (output := output) positiveState locations index
private abbrev located :
    SignatureOutputInferredSites.ScopedReading
      (external := external) (full := full) (supplier := supply) (output := output) positiveSource :=
  ⟨positiveState, positiveReading⟩

private theorem found_scoped :
    SignatureOutputDeclarationScope.locateComputation registry environment external full supply output
      positiveState declaration occurrence = some located := by
  unfold SignatureOutputDeclarationScope.locateComputation
  change (some positiveState).bind _ = _
  let stamp (found : ReadingWithOutput environment external full supply adapter output positiveLocals positiveSource) :
      SignatureOutputInferredSites.ScopedReading
        (external := external) (full := full) (supplier := supply) (output := output) positiveSource :=
    ⟨positiveState, found⟩
  exact congrArg (Option.map stamp)
    (readWithOutput_replay environment external full supply adapter output positiveLocals positiveReading)

private def selectedLocation (index : PUnit) : actualLocation index := ⟨located, found_scoped⟩

private def requests (index : PUnit) (found : actualLocation index) :
    Request sortNames diagram Nat found.val.1 found.val.2 :=
  congrArg Subtype.val (Located.unique current positiveState locations (selectedLocation index) found) ▸ positiveRequest

private theorem provided (index : PUnit) (found : actualLocation index) : (requests index found).ProvidesInputs := by
  have same := Located.unique current positiveState locations (selectedLocation index) found
  subst found
  change positiveRequest.ProvidesInputs
  exact positiveProvides

private def profiles : Profiles current positiveState locations requests :=
  fun index => ⟨selectedLocation index, positiveChecked⟩

private theorem profiles_infer :
    SignatureOutputDeclarationAppend.Exact.inferAll current positiveState locations requests = some profiles :=
  SignatureOutputDeclarationAppend.Exact.inferAll_of_profiles current positiveState locations requests profiles

private def reifyFamily (found : Profiles current positiveState locations requests) :
    SignatureOutputGeneratedGuardDriver.Reification current positiveState locations requests found :=
  fun _ _ _ _ _ _ field => field = .free

private def representations (found : Profiles current positiveState locations requests)
    (atBeta : BetaSites (SignatureOutputDeclarationAppend.Exact.sites current positiveState locations requests found)) :
    Option (CapturesFor current positiveState locations requests provided stagePrinting rfl found atBeta) := by
  classical
  exact if equal : found = profiles then
    by
      subst found
      have same : atBeta = position := Subtype.ext (Subsingleton.elim _ _)
      subst atBeta
      exact some localFunctions
  else none

private abbrev selectedReader :=
  methodReader current positiveState locations requests provided stagePrinting rfl profiles (representations profiles)
private abbrev closureReader :=
  closureMethodReader current positiveState locations requests provided stagePrinting rfl profiles (representations profiles)
private abbrev basedReader :=
  SignatureOutputGeneratedGuardDriver.basedReaders current positiveState locations requests profiles stagePrinting rfl

private theorem representations_at : representations profiles position = some localFunctions := by
  unfold representations
  rw [dite_eq_left rfl]
  rfl

private theorem closure_reads : (closureReader.read position).isSome := by
  simp only [closureReader, closureMethodReader, representations_at, Option.isSome_map]
  exact automatic_positive_method_reads

private theorem old_readers_decline : basedReader.read position = none := by
  have localNone : (SignatureOutputGeneratedGuardDriver.localMethodReader current positiveState locations
      requests profiles).read position = none := rfl
  have inheritedNone : (SignatureOutputGeneratedGuardDriver.inheritedMethodReader current positiveState locations
      requests profiles stagePrinting rfl).read position = none := rfl
  have nestedNone : (SignatureOutputGeneratedGuardDriver.nestedMethodReader current positiveState locations
      requests profiles stagePrinting rfl).read position = none := rfl
  have basedNone : (SignatureOutputGeneratedGuardDriver.basedMethodReader current positiveState locations
      requests profiles stagePrinting rfl).read position = none := by
    classical
    change SignatureGeneratedBasedMethods.read current stagePrinting positiveState locations requests profiles position = none
    unfold SignatureGeneratedBasedMethods.read
    have missing : ¬∃ child, (SignatureGeneratedBasedMethods.readAt current stagePrinting positiveState locations
        requests profiles position child).isSome := by
      rintro ⟨child, accepted⟩
      have route := ((SignatureGeneratedBasedMethods.readAt current stagePrinting positiveState locations requests
        profiles position child).get accepted).routed
      change none = some (locations child) at route
      cases route
    rw [dite_eq_right missing]
  simp [basedReader, SignatureOutputGeneratedGuardDriver.basedReaders,
    SignatureOutputGeneratedGuardDriver.inheritedReaders, SignatureOutputGeneratedGuardDriver.localOrInheritedReader,
    MethodReader.orElse, localNone, inheritedNone, nestedNone, basedNone]

theorem represented_driver_reads_method : (selectedReader.read position).isSome :=
  (MethodReader.orElse_iff basedReader closureReader position).mpr (.inr closure_reads)

open SignatureOutputGeneratedGuardDriver (prepareWithMethod prepareWithMethod_iff)

private abbrev scopes (_ : PUnit) := positiveState
private abbrev readings (_ : PUnit) := positiveReading
private abbrev requestsAt (_ : PUnit) := positiveRequest
private abbrev checks (_ : PUnit) := positiveChecked

private def plans : SignatureOutputGuardAssembly.Plans earlier scopes readings requestsAt checks (reifyFamily profiles) :=
  fun _ => .erased (.retained ⟨.free, rfl, fun _ exactField => exactField⟩ (.omitted .done))

private theorem methods_exist : ∀ pos, (selectedReader.read pos).isSome := by
  intro pos
  have same : pos = position := Subtype.ext (Subsingleton.elim _ _)
  subst pos
  exact represented_driver_reads_method

private theorem method_prepares :
    (prepareWithMethod current positiveState locations requests profiles selectedReader (reifyFamily profiles)).isSome := by
  apply (prepareWithMethod_iff current positiveState locations requests profiles selectedReader (reifyFamily profiles)).mpr
  exact ⟨Option.isSome_of_eq_some
    (SignatureOutputGuardAssembly.inferPlans_replay earlier scopes readings requestsAt checks (reifyFamily profiles) plans),
    methods_exist⟩

private def ready : PreparedWithMethod current positiveState locations requests profiles selectedReader (reifyFamily profiles) :=
  (prepareWithMethod current positiveState locations requests profiles selectedReader (reifyFamily profiles)).get method_prepares

private theorem plans_exact : ready.plans = plans :=
  Option.some.inj (ready.domainsRead.symm.trans
    (SignatureOutputGuardAssembly.inferPlans_replay earlier scopes readings requestsAt checks (reifyFamily profiles) plans))

private def named : ready.NamedPlans := by
  change SignatureOutputGuardAssembly.NamedPlans earlier scopes readings requestsAt checks (reifyFamily profiles) ready.plans
  rw [plans_exact]
  intro address
  rcases address with left | right
  · exact ⟨.extend .empty (fun _ => none), .extend .empty (fun _ => .absent)⟩
  · exact ⟨.extend .empty (fun _ => none), .extend .empty (fun _ => .absent)⟩

private abbrev retainedClosure := (closureReader.read position).get closure_reads

private theorem chosen_branch : ready.methods position = Sum.inr retainedClosure :=
  Option.some.inj ((ready.method_exact position).symm.trans
    (MethodReader.orElse_replay_next basedReader closureReader position retainedClosure old_readers_decline
      (Option.some_get closure_reads).symm))

private abbrev fresh := Allocated.checked (Token := Unit) (withCompanions sites)
private abbrev joined := Allocated.appendedHeader (Token := Unit) (withCompanions sites) old

private theorem widened_licensed {scope : DemandScope sorts} {i d}
    (domains : Signature.Domains joined.signature)
    (writer : DemandTest (joined.signature.profile chain) scope → Prop)
    (term : Signature.Code old.signature scope i d) :
    (OperationReindex.code joined.signature (Sum.inl : earlier.Root → _) term).Licensed domains chain writer := by
  induction term with
  | var slot => exact .var slot
  | restrict sub child ih => exact .restrict sub ih
  | project arrow child ih => exact .project arrow ih
  | apply op => exact op.1.elim

private theorem upper_licensed : ready.UpperLicenses named := by
  intro pos
  have same : pos = position := Subtype.ext (Subsingleton.elim _ _)
  subst pos
  rw [chosen_branch]
  exact widened_licensed _ _ retainedClosure.2.body.code

private theorem prefixes : ready.OriginalPrefixes named := by
  apply ready.originalPrefixes_of_freeOrEarlier named
  intro position prior index value core profile field reified
  change field = .free at reified
  subst field
  exact .free

private abbrev runtime :=
  SignatureOutputGeneratedGuardDriver.expandedRuntime current positiveState locations requests profiles provided

private theorem installed_exists : (SignatureOutputComputationAppend.compile runtime ready.additions).isSome := by
  apply (SignatureOutputComputationAppend.compile_iff _ _).mpr
  refine ⟨ready.admits_of_original named prefixes upper_licensed, ?_⟩
  exact Option.isSome_of_eq_some (SignatureOutputComputationAppend.companionRuntime_replay
    (SignatureOutputDeclarationAppend.Exact.runtime current positiveState locations requests provided profiles)
    readings (fun _ _ => rfl) (fun _ _ => rfl))

private def installed : SignatureOutputComputationAppend.Installed runtime ready.additions :=
  (SignatureOutputComputationAppend.compile runtime ready.additions).get installed_exists

private def compiled : Accepted current positiveState locations requests provided stagePrinting rfl
    reifyFamily representations :=
  ⟨_, (Option.some_get native_declaration).symm, profiles, profiles_infer, ready, installed⟩

/-- The written declaration, its real represented positive method and
    both signed guards pass the public native compiler together. -/
theorem written_represented_positive_beta_compiles :
    compileWithRepresentedMethods current positiveState locations requests provided stagePrinting rfl reifyFamily representations =
      some compiled :=
  compileWithRepresentedMethods_replay _ _ _ _ _ _ _ _ _ compiled

private abbrev betaAddress : CompanionAddresses sites := .inl PUnit.unit
private abbrev lowerAddress : CompanionAddresses sites := .inr position
private abbrev sequel := installed.step.next.compiled
private abbrev freeSeed := installed.seed rows
private abbrev carrier := (sequel.Free freeSeed).carrier positiveChecked.site.resultSort
private abbrev intoFree := (installed.unit rows).component positiveChecked.site.resultSort

private def companion : CompanionWithOutput positiveBeta :=
  Classical.choice (CompanionWithOutput.available positiveBeta (fun _ => rfl) (fun _ => rfl))

private theorem beta_meaning :
    runtime.interpretation betaAddress positiveReading = positiveChecked.interpretation := rfl

private theorem lower_meaning :
    runtime.interpretation lowerAddress companion.reading =
      companion.companionInterpretation positiveChecked.interpretation := rfl

/-- The two faces are the actual companion free row and the computed
    method section, both viewed through the native free-model unit. -/
theorem free_positive_beta_faces :
    carrier.restrict (installed.observedOutput rows betaAddress PUnit.unit) (CubeSub.close false) =
      installed.observedOutput rows lowerAddress PUnit.unit ∧
    carrier.restrict (installed.observedOutput rows betaAddress PUnit.unit) (CubeSub.close true) =
      intoFree.apply (positiveChecked.interpretation.apply (positiveBeta.inputs.motiveJudgement.method.apply PUnit.unit)) := by
  have selectedBeta : installed.selected betaAddress = positiveReading := compiled.original_reading PUnit.unit
  have selectedLower : installed.selected lowerAddress = companion.reading :=
    (installed.selected lowerAddress).unique companion.reading
  have top := installed.observedOutput_exact rows betaAddress PUnit.unit
  have lower := installed.observedOutput_exact rows lowerAddress PUnit.unit
  rw [selectedBeta] at top
  rw [selectedLower] at lower
  change _ = intoFree.apply (positiveReading.evaluate
    (runtime.interpretation betaAddress positiveReading) PUnit.unit) at top
  change _ = intoFree.apply (companion.reading.evaluate
    (runtime.interpretation lowerAddress companion.reading) PUnit.unit) at lower
  rw [beta_meaning] at top
  rw [lower_meaning] at lower
  have faces := companion.evaluated_faces (d := 0) positiveChecked.interpretation PUnit.unit
  rw [top, lower]
  exact ⟨(intoFree.natural _ _).trans (congrArg intoFree.apply faces.1),
    (intoFree.natural _ _).trans (congrArg intoFree.apply faces.2)⟩

section GeneratedPositiveArgument

private theorem at_refl_code : binder.refl.thenMap opened.name = motiveCode context :=
  Map.equal_of_apply_eq fun point => congrArg (motiveCode context).apply (binder.refl_over point)

private theorem prepare_member {result : Value context}
    {coordinate : Map context Russell.decoded.{0}.total}
    (read : ErasesAt result (motiveCode context) coordinate) :
    ∃ (methodValue : Synthesized context), ∃ data,
      result.eraseCore = some methodValue ∧
      Binding.motive identityHost binder opened methodValue = some data ∧
      data.1.code = opened.name := by
  obtain ⟨method, erased, _⟩ := read
  let moved : MemberAt (binder.refl.thenMap opened.name) := at_refl_code.symm ▸ method
  have accepted : identityHost.member (expected := binder.refl.thenMap opened.name) method = some moved :=
    (identityHost.member_eq_some method moved).mpr ⟨at_refl_code.symm, rfl⟩
  refine ⟨.member (motiveCode context) method, ?_⟩
  unfold Binding.motive
  change ∃ data, _ ∧ (identityHost.member (expected := binder.refl.thenMap opened.name) method).bind _ = _ ∧ _
  rw [accepted]
  exact ⟨_, erased, rfl, rfl⟩

private theorem prepared_local :
    ∃ data, Binding.motive identityHost binder opened retainedMethod = some data ∧ data.1.code = opened.name := by
  obtain ⟨core, data, same, found, code⟩ :=
    prepare_member (result := .core retainedMethod)
      (coordinate := nativeMethod.term.name.thenMap (Russell.decoded.reindexFamilyMap (motiveCode context)).value)
      ⟨nativeMethod, rfl, rfl⟩
  have exact := Option.some.inj same
  cases exact
  exact ⟨data, found, code⟩

private def childMotive := Classical.choose prepared_local

private def retainedBeta : CheckedBetaWithOutput registry environment external full supply adapter output positiveLocals
    (.localVar 0) (.localVar 2) (.localVar 1)
    (.core (Binding.beta childMotive.1 childMotive.2.1 childMotive.2.2)) :=
  ⟨⟨atStart, rfl, binder, rfl, opened, rfl, retainedMethod, rfl, childMotive.1, childMotive.2.1,
    childMotive.2.2, (Classical.choose_spec prepared_local).1⟩, rfl⟩

private def childCompanion : CompanionWithOutput retainedBeta :=
  Classical.choice (CompanionWithOutput.available retainedBeta (fun _ => rfl) (fun _ => rfl))

private abbrev childSource : Occurrence registry :=
  .j (.localVar 0) (.localVar 2) (.localVar 1) (.localVar 0) (.refl (.localVar 0))

private abbrev childReading : ReadingWithOutput environment external full supply adapter output positiveLocals childSource :=
  childCompanion.reading

private abbrev childKernel := childCompanion.checked.kernel
private abbrev childInput := childCompanion.checked.inputs
private abbrev childCode := childInput.motiveJudgement.atArguments childKernel.arguments.identity

private abbrev childMember : MemberAt childCode :=
  cast (congrArg SectionAt (Expr.result_type childInput.motiveJudgement childKernel.arguments)) childKernel.sectionAt

private theorem child_code :
    childCode = motiveCode context := by
  have arguments := congrArg (fun points => childInput.motiveJudgement.atArguments points.identity) childCompanion.canonical
  have read := congrArg (fun selected => selected.binder.refl.thenMap selected.motiveJudgement.code)
    childCompanion.sameInputs
  exact arguments.trans (read.trans ((congrArg binder.refl.thenMap (Classical.choose_spec prepared_local).2).trans at_refl_code))

private theorem child_erases :
    childReading.lexicalValue.eraseCore = some (.member childCode childMember) :=
  congrArg Value.eraseCore childCompanion.checked.exactOutput.symm

private def innerArgument : nativeSection.CheckedArgument :=
  show MemberAt (motiveCode context) from child_code ▸ childMember

private theorem selected_inner :
    identityHost.member childMember = some innerArgument :=
  (identityHost.member_eq_some childMember innerArgument).mpr ⟨child_code, rfl⟩

private abbrev appliedJMethod : SignatureCompleteTerms.Raw registry := .positiveApply (.localVar 2) childSource.raw
private abbrev application := nativeSection.instantiate innerArgument

/-- The actual positive application checks the J-produced argument and
    reduces the original positive identity section at that value. -/
theorem positive_applied_j_reads : completeRead appliedJMethod = some application := by
  exact (SignatureCompleteTerms.positive_apply_iff registry environment external full supply _ _ _ _).mpr
    ⟨nativeSection.value, childReading.lexicalValue, rfl, childReading.lexical_exact,
      (nativeSection.applies _ _ _).mpr
        ⟨childCode, childMember, innerArgument, child_erases, selected_inner, rfl⟩⟩

private theorem actual_application_chart :
    ErasesAt application (motiveCode context)
      (innerArgument.term.name.thenMap (Russell.decoded.reindexFamilyMap (motiveCode context)).value) :=
  positiveSection_chart (Map.identityMap context) start innerArgument

private theorem parent_data :
    ∃ (methodValue : Synthesized context), ∃ data,
      application.eraseCore = some methodValue ∧
      Binding.motive identityHost binder opened methodValue = some data ∧
      data.1.code = opened.name :=
  prepare_member actual_application_chart

private def parentMotive := Classical.choose (Classical.choose_spec parent_data)
private abbrev parentMethod := Classical.choose parent_data

private def parentBeta : CheckedBetaWithOutput registry environment external full supply adapter output positiveLocals
    (.localVar 0) (.localVar 2) appliedJMethod
    (.core (Binding.beta parentMotive.1 parentMotive.2.1 parentMotive.2.2)) :=
  ⟨⟨atStart, rfl, binder, rfl, opened, rfl, parentMethod,
    (congrArg (fun seen => seen.bind Value.eraseCore) positive_applied_j_reads).trans
      (Classical.choose_spec (Classical.choose_spec parent_data)).1,
    parentMotive.1, parentMotive.2.1, parentMotive.2.2,
    (Classical.choose_spec (Classical.choose_spec parent_data)).2.1⟩, rfl⟩

private abbrev parentSource : Occurrence registry := .jBeta (.localVar 0) (.localVar 2) appliedJMethod
private abbrev parentReading : ReadingWithOutput environment external full supply adapter output positiveLocals parentSource :=
  .computation parentBeta

private abbrev nestedRoot : SignatureCompleteTerms.Raw registry := .letE parentSource.raw (.localVar 1)
private abbrev nestedWritten : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry)) := [.decode nestedRoot]

private def nestedDeclaration : SignatureGeneratedDeclarationProgram.DeclarationAddress nestedWritten nestedRoot :=
  .first .decode

private def parentPosition : Position nestedRoot parentSource.raw := .descend .here .letValue
private def methodPosition : Position nestedRoot appliedJMethod := .descend parentPosition .betaMethod
private def nestedChildPosition : Position nestedRoot childSource.raw := .descend methodPosition .positiveArgument

private theorem nested_declaration_checks :
    (SignatureCompleteSignature.elaborate declarationHost context positiveLocals nestedWritten).isSome := by
  have rootRead : completeRead nestedRoot = some (.core (.code start)) :=
    congrArg (fun value => value.bind (fun given : Value context => some ((given :: positiveLocals)[1])))
      parentReading.lexical_exact
  have codeRead : declarationHost.code context positiveLocals nestedRoot = some start := by
    change (completeRead nestedRoot).bind _ = _
    rw [rootRead]
    rfl
  apply Option.isSome_of_eq_some
  apply (SignatureCompleteSignature.elaborate_iff declarationHost).mpr
  exact .extend ⟨_, .decode codeRead, rfl⟩ (.empty _ _)

private theorem located_nested {occurrence : Occurrence registry} (place : Position nestedRoot occurrence.raw)
    (actual : ReadingWithOutput environment external full supply adapter output positiveLocals occurrence)
    (followed : SignatureOutputDeclarationScope.locate registry environment external full supply output
      positiveState nestedDeclaration place = some positiveState) :
    SignatureOutputDeclarationScope.locateComputation registry environment external full supply output
      positiveState nestedDeclaration place = some ⟨positiveState, actual⟩ := by
  let found (state : State.{0} Value) :=
    (readWithOutput environment external full supply adapter output state.locals occurrence).map
      (fun reading : ReadingWithOutput environment external full supply adapter output state.locals occurrence =>
        (⟨state, reading⟩ : SignatureOutputInferredSites.ScopedReading (external := external) (full := full)
          (supplier := supply) (output := output) occurrence))
  let stamp (reading : ReadingWithOutput environment external full supply adapter output positiveLocals occurrence) :
      SignatureOutputInferredSites.ScopedReading (external := external) (full := full)
        (supplier := supply) (output := output) occurrence := ⟨positiveState, reading⟩
  exact (congrArg (fun scope => scope.bind found) followed).trans
    (congrArg (Option.map stamp) (readWithOutput_replay environment external full supply adapter output positiveLocals actual))

theorem positive_method_parent_locates :
    SignatureOutputDeclarationScope.locateComputation registry environment external full supply output
      positiveState nestedDeclaration parentPosition = some ⟨positiveState, parentReading⟩ :=
  located_nested parentPosition parentReading rfl

/-- The selected J is the positive-argument child inside the actual
    written method, using the unchanged native lexical scope. -/
theorem positive_method_argument_locates :
    SignatureOutputDeclarationScope.locateComputation registry environment external full supply output
      positiveState nestedDeclaration nestedChildPosition = some ⟨positiveState, childReading⟩ :=
  located_nested nestedChildPosition childReading rfl

private def nestedLocations : Bool → Location current (registry := registry) nestedWritten
  | false => ⟨nestedRoot, nestedDeclaration, parentSource, parentPosition⟩
  | true => ⟨nestedRoot, nestedDeclaration, childSource, nestedChildPosition⟩

private def bothReadings : (index : Bool) →
    ReadingWithOutput environment external full supply adapter output positiveLocals (nestedLocations index).source
  | false => parentReading
  | true => childReading

private abbrev NestedLocation (index : Bool) :=
  Located current (environment := environment) (external := external)
    (full := full) (supplier := supply) (output := output) positiveState nestedLocations index

private def reachedNested : (index : Bool) → NestedLocation index
  | false => ⟨⟨positiveState, parentReading⟩, positive_method_parent_locates⟩
  | true => ⟨⟨positiveState, childReading⟩, positive_method_argument_locates⟩

private def nestedCandidate (index : Bool) :
    SignatureInferredResultSorts.Candidate sortNames diagram (bothReadings index).binder.scope :=
  ⟨(), (), rfl, motiveCode _, SignatureInferredResultRealization.projection PresheafNat.natKan _⟩

private theorem nested_motive_agrees (index : Bool) : (bothReadings index).motive.code = (nestedCandidate index).code := by
  cases index
  · exact (Classical.choose_spec (Classical.choose_spec parent_data)).2.2.trans (constant_code _)
  · have same (actual : InputsWithOutput registry environment external full supply adapter output context positiveLocals
          (.localVar 0) (.localVar 2) (.localVar 1)) (kept : actual = retainedBeta.inputs) :
          actual.motiveJudgement.code = motiveCode actual.binder.scope := by
      subst actual
      exact (Classical.choose_spec prepared_local).2.trans (constant_code _)
    exact same childInput childCompanion.sameInputs

private def nestedRequest (index : Bool) : Request sortNames diagram Nat positiveState (bothReadings index) :=
  ⟨⟨0, PUnit.unit⟩, Labels.numeric, classify 0, keep, sortEq, [nestedCandidate index]⟩

private theorem nested_result_exists (index : Bool) : ∃ result, (nestedRequest index).readSort = some result := by
  have present := (SignatureInferredResultSorts.resolve_iff identityHost (bothReadings index).motive.code
    (nestedRequest index).sortEq (nestedRequest index).catalog).mpr ?_
  · exact ⟨_, (Option.some_get present).symm⟩
  · exact ⟨nestedCandidate index, List.mem_singleton_self _, nested_motive_agrees index, fun other found _ =>
      congrArg SignatureInferredResultSorts.Candidate.sort (List.mem_singleton.mp found)⟩

private def nestedChecked (index : Bool) : (nestedRequest index).Checked :=
  ⟨positiveTrace, infer_replay (nestedRequest index).labels sortNames positiveState
      (nestedRequest index).classes (nestedRequest index).retain positiveTrace,
    Classical.choose (nested_result_exists index), Classical.choose_spec (nested_result_exists index)⟩

private def nestedRequests (index : Bool) (located : NestedLocation index) :
    Request sortNames diagram Nat located.val.1 located.val.2 := by
  have same := Located.unique current positiveState nestedLocations (reachedNested index) located
  subst located
  cases index
  · exact nestedRequest false
  · exact nestedRequest true

private theorem nestedProvided (index : Bool) (located : NestedLocation index) :
    (nestedRequests index located).ProvidesInputs := by
  have same := Located.unique current positiveState nestedLocations (reachedNested index) located
  subst located
  cases index
  · change positiveRequest.ProvidesInputs
    exact positiveProvides
  · change positiveRequest.ProvidesInputs
    exact positiveProvides

private def nestedProfiles : Profiles current positiveState nestedLocations nestedRequests
  | false => ⟨reachedNested false, nestedChecked false⟩
  | true => ⟨reachedNested true, nestedChecked true⟩

private theorem nested_profile_recovers :
    SignatureOutputDeclarationAppend.Exact.inferAll current positiveState nestedLocations nestedRequests = some nestedProfiles :=
  SignatureOutputDeclarationAppend.Exact.inferAll_of_profiles _ _ _ _ nestedProfiles

private abbrev nestedSites :=
  SignatureOutputDeclarationAppend.Exact.sites current positiveState nestedLocations nestedRequests nestedProfiles

private abbrev parentIndex : BetaSites nestedSites := ⟨false, True.intro⟩

private theorem only_nested_parent (point : BetaSites nestedSites) : point = parentIndex := by
  apply Subtype.ext
  rcases point with ⟨index, meaningful⟩
  cases index
  · rfl
  · exact False.elim meaningful

private abbrev nestedExpanded := withCompanions nestedSites
private abbrev nestedHeader := Allocated.appendedHeader (Token := Unit) nestedExpanded old
private abbrev nestedFresh := Allocated.checked (Token := Unit) nestedExpanded
private abbrev nestedPairs := generatedPair nestedSites

private abbrev nestedScopes (index : Bool) := (nestedProfiles index).1.val.1
private abbrev nestedReadings (index : Bool) := (nestedProfiles index).1.val.2
private abbrev nestedRequestsAt (index : Bool) := nestedRequests index (nestedProfiles index).1
private abbrev nestedChecks (index : Bool) := (nestedProfiles index).2

private abbrev nestedSpelling (point : BetaSites nestedSites) :=
  SignatureOutputGuardAssembly.spellings (Token := Unit) nestedScopes nestedReadings nestedRequestsAt nestedChecks point

private abbrev nestedNames (point : BetaSites nestedSites) :=
  SignatureAppendedComputationGuards.variables earlier nestedExpanded (nestedPairs point) (nestedSpelling point)

private abbrev relativeArgument : Position appliedJMethod childSource.raw := .descend .here .positiveArgument

theorem positive_argument_is_descendant :
    nestedLocations true =
      SignatureLocatedBasedMethod.descendantLocation current (nestedLocations false) childSource rfl relativeArgument :=
  rfl

private abbrev nestedAssignment : Assignment old (nestedNames parentIndex) capturedScope := fun slot => slot.elim

private abbrev nestedFunction : Closure old (nestedNames parentIndex) :=
  positiveProjection old capturedNames (nestedNames parentIndex) nestedAssignment openedNames 0 rfl

private def nestedFunctions :
    FunctionCaptures stagePrinting (state := positiveState) parentBeta (request := nestedRequest false)
      (nestedChecked false) nestedSites parentIndex rfl (nestedSpelling parentIndex)
      (nestedProvided false (reachedNested false)) where
  functions index := if index = 2 then some nestedFunction else none
  pending := by
    intro index closure found
    split at found
    · cases Option.some.inj found
      rfl
    · cases found
  represented := by
    intro index closure _ found
    split at found
    · rename_i actual
      subst index
      cases Option.some.inj found
      exact ⟨nativeSection.value, rfl, positiveProjection_interprets old capturedNames (nestedNames parentIndex)
        nestedAssignment openedNames 0 rfl environment external (Map.identityMap context) start capturedValues
        native_chart_coherent (fun slot => slot.elim)⟩
    · cases found

private abbrev nestedOldStack :=
  capturedEntries stagePrinting (state := positiveState) parentBeta (request := nestedRequest false)
    (nestedChecked false) nestedSites parentIndex rfl (nestedSpelling parentIndex)
    (nestedProvided false (reachedNested false)) nestedFunctions

private theorem nested_function_stored :
    nestedOldStack[2]? = some (some nestedFunction) :=
  SignatureSymbolicClosures.captureStack_function nestedFunctions.functions 2
    (localTable_hole stagePrinting (state := positiveState) (nestedChecked false)
      nestedSites parentIndex rfl (nestedSpelling parentIndex) 2 (by decide) rfl)

private theorem nestedProvidedAt (index : Bool) : (nestedRequest index).ProvidesInputs := by
  cases index <;> exact positiveProvides

private theorem nested_inputs_seven (index : Bool) :
    (nestedChecked index).operandTuple (nestedProvidedAt index) (Sum.inr PUnit.unit) = (7 : Nat) := by
  cases index with
  | false =>
    let localSlot : PEmpty ⊕ PUnit := Sum.inr PUnit.unit
    let origin := (nestedChecked false).inputOrigin localSlot
    have source : positiveLocals[1]? = some origin.value := origin.found
    have value : origin.value = .core retainedMethod := (Option.some.inj source).symm
    have core : origin.core = retainedMethod := by
      have erased := origin.read
      rw [value] at erased
      exact (Option.some.inj erased).symm
    have actual := ((environment.host context).read_exact _ _).mpr ((nestedChecked false).operand_exact
      (nestedProvidedAt false) localSlot).2.2
    change readOperand context (d := 0) origin.core = _ at actual
    exact Option.some.inj (actual.symm.trans
      ((congrArg (readOperand context (d := 0)) core).trans (reads_seven 0)))
  | true =>
    let localSlot : PEmpty ⊕ PUnit := Sum.inr PUnit.unit
    let origin := (nestedChecked true).inputOrigin localSlot
    have source : positiveLocals[1]? = some origin.value := origin.found
    have value : origin.value = .core retainedMethod := (Option.some.inj source).symm
    have core : origin.core = retainedMethod := by
      have erased := origin.read
      rw [value] at erased
      exact (Option.some.inj erased).symm
    have actual := ((environment.host context).read_exact _ _).mpr ((nestedChecked true).operand_exact
      (nestedProvidedAt true) localSlot).2.2
    change readOperand context (d := 0) origin.core = _ at actual
    exact Option.some.inj (actual.symm.trans
      ((congrArg (readOperand context (d := 0)) core).trans (reads_seven 0)))

private def nestedReifyFamily (known : Profiles current positiveState nestedLocations nestedRequests) :
    SignatureOutputGeneratedGuardDriver.Reification current positiveState nestedLocations nestedRequests known :=
  fun _ _ _ _ _ _ field => field = .free

private abbrev nestedReify := nestedReifyFamily nestedProfiles

private def nestedPlans :
    SignatureOutputGuardAssembly.Plans earlier nestedScopes nestedReadings nestedRequestsAt nestedChecks nestedReify :=
  fun index => by
    cases index <;> exact .erased (.retained ⟨.free, rfl, fun _ same => same⟩ (.omitted .done))

private theorem nested_plan_reads :
    SignatureOutputGuardAssembly.inferPlans earlier nestedScopes nestedReadings nestedRequestsAt nestedChecks nestedReify =
      some nestedPlans :=
  SignatureOutputGuardAssembly.inferPlans_replay _ _ _ _ _ _ nestedPlans

private def nestedNamed :
    SignatureOutputGuardAssembly.NamedPlans earlier nestedScopes nestedReadings nestedRequestsAt nestedChecks nestedReify nestedPlans :=
  fun address => by
    cases address with
    | inl index =>
      cases index <;> exact ⟨.extend .empty (fun _ => none), .extend .empty (fun _ => .absent)⟩
    | inr parent =>
      have same := only_nested_parent parent
      subst parent
      exact ⟨.extend .empty (fun _ => none), .extend .empty (fun _ => .absent)⟩

private abbrev middleOp := Allocated.appendedOp (Token := Unit) nestedExpanded old (.inl true)
private abbrev parentOp := Allocated.appendedOp (Token := Unit) nestedExpanded old (.inl false)
private abbrev parentSlot : (nestedHeader.signature.head parentOp).inputs.scope.Variable := Sum.inr PUnit.unit

private def middleOperands (slot : (nestedHeader.signature.head middleOp).inputs.scope.Variable) :
    Signature.Code nestedHeader.signature (nestedHeader.signature.head parentOp).inputs.scope
      ((nestedHeader.signature.head middleOp).inputs.scope.sort slot)
      ((nestedHeader.signature.head middleOp).inputs.scope.cube slot) := by
  rcases slot with absent | once
  · exact absent.elim
  · cases once
    exact .var parentSlot

private abbrev nestedNewStack := SignatureClosureWidening.stack nestedFresh nestedOldStack

private abbrev nestedOperandEntry : Local old (nestedNames parentIndex) :=
  localEntry (state := positiveState) (request := nestedRequest false) stagePrinting (nestedChecked false)
    nestedSites parentIndex rfl (nestedSpelling parentIndex) (Sum.inr PUnit.unit)

private theorem nested_operand_stored :
    nestedOldStack[1]? = some (some (.direct nestedOperandEntry.2.2)) :=
  SignatureSymbolicClosures.captureStack_retained nestedFunctions.functions 1
    (localTable_lookup (state := positiveState) (request := nestedRequest false) stagePrinting (nestedChecked false)
      nestedSites parentIndex rfl (nestedSpelling parentIndex) 1 (Sum.inr PUnit.unit) rfl)

private theorem widened_function_stored :
    nestedNewStack[2]? = some (some (SignatureClosureWidening.closure nestedFresh nestedFunction)) :=
  SignatureClosureWidening.stack_contains nestedFresh nestedOldStack nested_function_stored

private theorem widened_operand_stored :
    nestedNewStack[1]? = some (some (.direct (SignatureNestedInheritedOperands.widen nestedFresh nestedOperandEntry.2.2))) :=
  SignatureClosureWidening.stack_contains nestedFresh nestedOldStack nested_operand_stored

open SignatureLocatedMethodReader (CallAt)

private def childCall :
    CallAt current stagePrinting positiveState nestedLocations nestedRequests nestedProfiles parentIndex
      (nestedSpelling parentIndex) nestedNewStack true childSource relativeArgument where
  routed := rfl
  arguments slot := by
    rcases slot with absent | marker
    · exact absent.elim
    · cases marker
      refine ⟨SignatureNestedInheritedOperands.widen nestedFresh nestedOperandEntry.2.2, ?_⟩
      change (List.map (fun stored => stored.bind Closure.readback) nestedNewStack)[1]? = _
      exact List.getElem?_map.trans
        (congrArg (Option.map fun stored => stored.bind Closure.readback) widened_operand_stored)

private theorem actual_child_call_reads :
    SignatureLocatedMethodReader.readCall current stagePrinting positiveState nestedLocations nestedRequests
      nestedProfiles parentIndex (nestedSpelling parentIndex) childSource relativeArgument nestedNewStack =
      some ⟨true, childCall⟩ := by
  apply SignatureLocatedMethodReader.readCall_replay_unique _ _ _ _ _ _ _ _ childCall
  intro index found
  cases index
  · have source := congrArg Location.source (found.symm.trans childCall.routed)
    cases source
  · rfl

private abbrev childSymbol :=
  childCall.symbolic current stagePrinting positiveState nestedLocations nestedRequests nestedProfiles parentIndex
    (nestedSpelling parentIndex) nestedNewStack true childSource relativeArgument

private abbrev childLocal : Local nestedHeader (nestedNames parentIndex) := ⟨(), 0, childSymbol⟩

private abbrev resolve :=
  SignatureLocatedMethodReader.resolve current stagePrinting positiveState nestedLocations nestedRequests
    nestedProfiles parentIndex (nestedSpelling parentIndex)

private theorem actual_child_resolves : resolve childSource relativeArgument nestedNewStack = some childLocal := by
  let openChild (child : SignatureLocatedMethodReader.LocatedCall current stagePrinting positiveState nestedLocations nestedRequests
      nestedProfiles parentIndex (nestedSpelling parentIndex) childSource relativeArgument nestedNewStack) :
      Local nestedHeader (nestedNames parentIndex) :=
    ⟨_, _, child.2.symbolic current stagePrinting positiveState nestedLocations nestedRequests nestedProfiles parentIndex
      (nestedSpelling parentIndex) nestedNewStack child.1 childSource relativeArgument⟩
  exact congrArg (Option.map openChild) actual_child_call_reads

private abbrev unchanged :
    SignatureLocatedClosureDispatch.BaseReader nestedHeader (nestedNames parentIndex) registry appliedJMethod :=
  SignatureLocatedMethodReader.unchanged current stagePrinting positiveState nestedLocations nestedRequests
    nestedProfiles parentIndex (nestedSpelling parentIndex)

private abbrev joinedAssignment : Assignment nestedHeader (nestedNames parentIndex) capturedScope :=
  SignatureClosureWidening.assignment nestedFresh nestedAssignment

private abbrev methodResult :=
  positiveOutput nestedHeader (nestedNames parentIndex) joinedAssignment openedNames 0 rfl childSymbol

private theorem positive_local_step :
    Closure.Positive (SignatureClosureWidening.closure nestedFresh nestedFunction) childLocal methodResult := by
  change Closure.Positive (positiveProjection nestedHeader capturedNames (nestedNames parentIndex)
    joinedAssignment openedNames 0 rfl) childLocal methodResult
  exact positiveProjection_steps nestedHeader capturedNames (nestedNames parentIndex) joinedAssignment openedNames 0 rfl childSymbol

private theorem method_result_read :
    methodResult.readback = some childLocal :=
  positiveProjection_reads nestedHeader (nestedNames parentIndex) joinedAssignment openedNames 0 rfl childSymbol

private def nestedWitness :
    SignatureLocatedMethodReader.Supported current stagePrinting positiveState nestedLocations nestedRequests
      nestedProfiles parentIndex (nestedSpelling parentIndex) nestedOldStack :=
  ⟨methodResult, .positiveApply (.localVar widened_function_stored) (.based actual_child_resolves) rfl positive_local_step,
    childSymbol, method_result_read⟩

private abbrev oldHeads := SignatureLexicalBoundaryLowering.HeadNames.numeric old stagePrinting.oldRoot stagePrinting.token
private abbrev oldRules := SignatureNestedInheritedOperands.structural stagePrinting (nestedNames parentIndex)

private theorem cannot_compile_old_j {localsBefore : List (Option (Closure old (nestedNames parentIndex)))}
    {output : Closure old (nestedNames parentIndex)}
    (proof : SignatureSymbolicClosures.Dispatches old (nestedNames parentIndex) registry oldHeads oldRules localsBefore
      childSource.raw output) : False := by
  cases proof with
  | ordinary parsed =>
    cases parsed with
    | extension _ impossible => exact impossible

private theorem cannot_compile_old_method {localsBefore : List (Option (Closure old (nestedNames parentIndex)))}
    {output : Closure old (nestedNames parentIndex)}
    (proof : SignatureSymbolicClosures.Dispatches old (nestedNames parentIndex) registry oldHeads oldRules localsBefore
      appliedJMethod output) : False := by
  cases proof with
  | positiveApply _ argument _ _ => exact cannot_compile_old_j argument
  | ordinary parsed =>
    cases parsed with
    | extension _ impossible => exact impossible

private theorem no_unchanged_j : unchanged relativeArgument nestedNewStack = none := by
  classical
  unfold unchanged SignatureLocatedMethodReader.unchanged
  apply dite_eq_right
  rintro ⟨stack, _, has⟩
  exact cannot_compile_old_j ((SignatureSymbolicClosures.normalize old (nestedNames parentIndex) registry
    oldHeads oldRules stack childSource.raw).get has).derives

private theorem no_unchanged_application :
    unchanged (Position.here : Position appliedJMethod appliedJMethod) nestedNewStack = none := by
  classical
  unfold unchanged SignatureLocatedMethodReader.unchanged
  apply dite_eq_right
  rintro ⟨stack, _, has⟩
  exact cannot_compile_old_method ((SignatureSymbolicClosures.normalize old (nestedNames parentIndex) registry
    oldHeads oldRules stack appliedJMethod).get has).derives

private abbrev functionPath : Position appliedJMethod (.localVar 2) := .descend .here .positiveFunction

private theorem legacy_function_unique (prior : List (Option (Closure old (nestedNames parentIndex))))
    (same : SignatureClosureWidening.stack nestedFresh prior = nestedNewStack)
    {picked : Closure old (nestedNames parentIndex)}
    (proof : SignatureSymbolicClosures.Dispatches old (nestedNames parentIndex) registry oldHeads oldRules prior
      (.localVar 2) picked) :
    SignatureClosureWidening.closure nestedFresh picked = SignatureClosureWidening.closure nestedFresh nestedFunction := by
  have stored {actual : Closure old (nestedNames parentIndex)} (lookup : prior[2]? = some (some actual)) :
      SignatureClosureWidening.closure nestedFresh actual = SignatureClosureWidening.closure nestedFresh nestedFunction := by
    have widened := SignatureClosureWidening.stack_contains nestedFresh prior lookup
    rw [same] at widened
    exact Option.some.inj (Option.some.inj (widened.symm.trans widened_function_stored))
  cases proof with
  | localVar seen => exact stored seen
  | ordinary parsed =>
    cases parsed with
    | localVar found =>
      unfold SignatureSymbolicClosures.visible at found
      rw [List.getElem?_map] at found
      cases exactSlot : prior[2]? with
      | none => rw [exactSlot] at found; cases found
      | some lexical =>
        cases lexical with
        | none => rw [exactSlot] at found; cases found
        | some actual =>
          have exactFun := stored exactSlot
          rw [exactSlot] at found
          have ordinary := Option.some.inj found
          obtain ⟨body, reads, _⟩ := SignatureClosureWidening.readback_code nestedFresh ordinary
          rw [exactFun] at reads
          cases reads
    | extension _ impossible => exact impossible.elim

private theorem unchanged_function_exact {found : Closure nestedHeader (nestedNames parentIndex)}
    (accepted : unchanged functionPath nestedNewStack = some found) :
    found = SignatureClosureWidening.closure nestedFresh nestedFunction := by
  classical
  unfold unchanged SignatureLocatedMethodReader.unchanged SignatureLocatedMethodReader.unchangedNode at accepted
  split at accepted
  · rename_i available
    have actual := Option.some.inj accepted
    subst found
    exact legacy_function_unique (Classical.choose available) (Classical.choose_spec available).1
      ((SignatureSymbolicClosures.normalize old (nestedNames parentIndex) registry oldHeads oldRules
        (Classical.choose available) (.localVar 2)).get (Classical.choose_spec available).2).derives
  · cases accepted

private abbrev nestedCallReader :=
  SignatureLocatedMethodReader.calls current stagePrinting positiveState nestedLocations nestedRequests nestedProfiles

private abbrev DispatchAt {node : SignatureCompleteTerms.Raw registry} (place : Position appliedJMethod node)
    (stack : List (Option (Closure nestedHeader (nestedNames parentIndex))))
    (chosen : Closure nestedHeader (nestedNames parentIndex)) :=
  SignatureLocatedClosureDispatch.Dispatches nestedHeader (nestedNames parentIndex)
    registry appliedJMethod unchanged resolve place stack chosen (calls := nestedCallReader)

private theorem selected_function_exact {node : SignatureCompleteTerms.Raw registry} {place : Position appliedJMethod node}
    {found : Closure nestedHeader (nestedNames parentIndex)}
    (evaluates : DispatchAt place nestedNewStack found)
    (shape : node = .localVar 2) (atPath : HEq place functionPath) :
    found = SignatureClosureWidening.closure nestedFresh nestedFunction := by
  cases evaluates with
  | localVar stored =>
    injection shape with same
    subst same
    exact Option.some.inj (Option.some.inj (stored.symm.trans widened_function_stored))
  | unchanged _ accepted =>
    cases shape
    obtain rfl := eq_of_heq atPath
    exact unchanged_function_exact accepted
  | @based _ _ occurrence _ _ _ =>
    cases occurrence <;> cases shape
  | letE => cases shape
  | letUnrepresented => cases shape
  | positiveApply => cases shape
  | externalApply => cases shape
  | externalLargeApply => cases shape
  | call => cases shape
  | finiteCall => cases shape
  | refl => cases shape

private theorem selected_j_exact {node : SignatureCompleteTerms.Raw registry} {place : Position appliedJMethod node}
    {found : Closure nestedHeader (nestedNames parentIndex)}
    (evaluates : DispatchAt place nestedNewStack found)
    (shape : node = childSource.raw) (atPath : HEq place relativeArgument) :
    found = .direct childSymbol := by
  cases evaluates with
  | unchanged _ accepted =>
    cases shape
    obtain rfl := eq_of_heq atPath
    have impossible := no_unchanged_j.symm.trans accepted
    cases impossible
  | @based _ _ occurrence _ _ accepted =>
    cases occurrence with
    | j point motive method endpoint proof =>
      change SignatureCompleteTerms.Raw.j point motive method endpoint proof = _ at shape
      injection shape with samePoint sameMotive sameMethod sameEndpoint sameProof
      subst point
      subst motive
      subst method
      subst endpoint
      subst proof
      obtain rfl := eq_of_heq atPath
      have resolved := Option.some.inj (accepted.symm.trans actual_child_resolves)
      cases resolved
      rfl
    | jBeta => cases shape
  | localVar => cases shape
  | letE => cases shape
  | letUnrepresented => cases shape
  | positiveApply => cases shape
  | externalApply => cases shape
  | externalLargeApply => cases shape
  | call => cases shape
  | finiteCall => cases shape
  | refl => cases shape

private theorem selected_method_exact {node : SignatureCompleteTerms.Raw registry} {place : Position appliedJMethod node}
    {found : Closure nestedHeader (nestedNames parentIndex)}
    (evaluates : DispatchAt place nestedNewStack found)
    (shape : node = appliedJMethod) (atPath : HEq place (Position.here : Position appliedJMethod appliedJMethod)) :
    found = methodResult := by
  cases evaluates with
  | unchanged _ accepted =>
    cases shape
    obtain rfl := eq_of_heq atPath
    have impossible := no_unchanged_application.symm.trans accepted
    cases impossible
  | @based _ _ occurrence _ _ _ =>
    cases occurrence <;> cases shape
  | positiveApply fn child read step =>
    injection shape with sameFn sameArg
    subst sameFn
    subst sameArg
    obtain rfl := eq_of_heq atPath
    have chosenFn := selected_function_exact fn rfl HEq.rfl
    have chosenChild := selected_j_exact child rfl HEq.rfl
    cases chosenFn
    cases chosenChild
    have argument : childLocal = _ := Option.some.inj read
    cases argument
    cases step
    rfl
  | localVar => cases shape
  | letE => cases shape
  | letUnrepresented => cases shape
  | externalApply => cases shape
  | externalLargeApply => cases shape
  | call => cases shape
  | finiteCall => cases shape
  | refl => cases shape

private abbrev locatedRead :=
  SignatureLocatedMethodReader.read current stagePrinting positiveState nestedLocations nestedRequests
    nestedProfiles parentIndex (nestedSpelling parentIndex) nestedOldStack

private theorem located_read_is_found : locatedRead.isSome :=
  (SignatureLocatedClosureDispatch.compile_iff _ _ _ _ _ _ _ _ _ _ (calls := nestedCallReader)).mpr ⟨nestedWitness⟩

private def locatedMethod := locatedRead.get located_read_is_found

theorem located_method_emits_child : locatedMethod.body = childSymbol := by
  have normal := selected_method_exact locatedMethod.derives rfl HEq.rfl
  have selected := Option.some.inj (locatedMethod.readback.symm.trans
    ((congrArg Closure.readback normal).trans method_result_read))
  exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj selected).2)).2

open SignatureOutputGeneratedGuardDriver (MethodReader PreparedWithMethod readMethods)

private def nestedRepresentations (known : Profiles current positiveState nestedLocations nestedRequests)
    (point : BetaSites (SignatureOutputDeclarationAppend.Exact.sites current positiveState nestedLocations nestedRequests known)) :
    Option (CapturesFor current positiveState nestedLocations nestedRequests nestedProvided stagePrinting rfl known point) := by
  have same := Option.some.inj (nested_profile_recovers.symm.trans
    (SignatureOutputDeclarationAppend.Exact.inferAll_of_profiles _ _ _ _ known))
  subst known
  have atParent := only_nested_parent point
  subst point
  exact some nestedFunctions

private abbrev previousMethods :=
  SignatureOutputRepresentedMethodDriver.methodReader current positiveState nestedLocations nestedRequests nestedProvided
    stagePrinting rfl nestedProfiles (nestedRepresentations nestedProfiles)

private abbrev locatedReader :=
  SignatureOutputLocatedMethodDriver.locatedReader current positiveState nestedLocations nestedRequests nestedProvided
    stagePrinting rfl nestedProfiles (nestedRepresentations nestedProfiles)

private abbrev actualReader :=
  SignatureOutputLocatedMethodDriver.methodReader current positiveState nestedLocations nestedRequests nestedProvided
    stagePrinting rfl nestedProfiles (nestedRepresentations nestedProfiles)

private abbrev oldBased :=
  SignatureOutputGeneratedGuardDriver.basedReaders current positiveState nestedLocations nestedRequests nestedProfiles stagePrinting rfl

private abbrev directBased :=
  SignatureOutputGeneratedGuardDriver.basedMethodReader current positiveState nestedLocations nestedRequests nestedProfiles stagePrinting rfl

private abbrev unlocatedClosure :=
  SignatureOutputRepresentedMethodDriver.closureMethodReader current positiveState nestedLocations nestedRequests nestedProvided
    stagePrinting rfl nestedProfiles (nestedRepresentations nestedProfiles)

private theorem previous_method_declines : previousMethods.read parentIndex = none := by
  have noDirect : directBased.read parentIndex = none := by
    cases found : directBased.read parentIndex with
    | none => rfl
    | some chosen =>
      have impossible := chosen.2.routed
      change none = some (nestedLocations chosen.1) at impossible
      cases impossible
  have noBased : oldBased.read parentIndex = none :=
    congrArg (Option.map (Sum.inr : directBased.Read parentIndex → oldBased.Read parentIndex)) noDirect
  have noClosure : unlocatedClosure.read parentIndex = none := by
    cases found : unlocatedClosure.read parentIndex with
    | none => rfl
    | some chosen => exact (cannot_compile_old_method chosen.2.dispatch).elim
  unfold previousMethods SignatureOutputRepresentedMethodDriver.methodReader MethodReader.orElse
  dsimp only
  rw (config := { transparency := .default }) [noBased, noClosure]
  rfl

private def chosenNested (point : BetaSites nestedSites) : actualReader.Read point :=
  (only_nested_parent point).symm ▸ .inr locatedMethod

private theorem positive_nested_method_read (point : BetaSites nestedSites) :
    actualReader.read point = some (chosenNested point) := by
  have same := only_nested_parent point
  subst point
  let permitted (point : BetaSites nestedSites) := NoFiniteCall (nestedPairs point).method
  exact MethodReader.orElse_replay_next (previousMethods.onlyWhen permitted) locatedReader parentIndex locatedMethod
    (previousMethods.onlyWhen_none_of_none permitted parentIndex previous_method_declines)
    (Option.some_get located_read_is_found).symm

private theorem nested_methods_read :
    readMethods current positiveState nestedLocations nestedRequests nestedProfiles actualReader = some chosenNested := by
  let read := readMethods current positiveState nestedLocations nestedRequests nestedProfiles actualReader
  have present : read.isSome := (SignatureOutputGeneratedGuardDriver.readMethods_iff _ _ _ _ _ _).mpr
    fun point => Option.isSome_of_eq_some (positive_nested_method_read point)
  let exact := read.get present
  have found : read = some exact := (Option.some_get present).symm
  exact found.trans (congrArg some (funext fun point =>
    Option.some.inj ((SignatureOutputGeneratedGuardDriver.readMethods_exact _ _ _ _ _ _ found point).symm.trans
      (positive_nested_method_read point))))

private def nestedPrepared :
    PreparedWithMethod current positiveState nestedLocations nestedRequests nestedProfiles actualReader nestedReify :=
  ⟨nestedPlans, nested_plan_reads, chosenNested, nested_methods_read⟩

private abbrev symbolicMethods := fun point : BetaSites nestedSites => actualReader.symbolic point (chosenNested point)

/-- The selected method is a call to the actual generated J head,
    with the retained argument substituted through the positive cut. -/
theorem positive_nested_guard_calls_j :
    (symbolicMethods parentIndex).code = .apply middleOp middleOperands := by
  change locatedMethod.body.code = _
  rw [located_method_emits_child]
  change Signature.Code.apply middleOp (fun slot => (childCall.arguments slot).body.code) = _
  apply congrArg (Signature.Code.apply middleOp)
  funext slot
  rcases slot with absent | marker
  · exact absent.elim
  · cases marker
    rfl

private abbrev widenedPlans :=
  SignatureOutputGuardAssembly.expandedPlans earlier nestedScopes nestedReadings nestedRequestsAt nestedChecks nestedReify nestedPlans

private abbrev rawDomainsNested :=
  SignatureAppendedDomainAssembly.rawDomains earlier nestedExpanded widenedPlans

private abbrev domainsNested :=
  SignatureOutputGuardAssembly.domainsRead earlier nestedScopes nestedReadings nestedRequestsAt nestedChecks nestedReify
    nestedPlans symbolicMethods nestedNamed

private abbrev joinedScopeNested :=
  SignatureOutputGuardAssembly.joinedScope earlier nestedScopes nestedReadings nestedRequestsAt nestedChecks
    nestedReify nestedPlans symbolicMethods nestedNamed

private theorem middle_no_tests : (joinedScopeNested.domains.context middleOp).Guard → False := by
  intro guard
  have exactDomain := SignatureAppendedComputationGuards.fresh_context earlier nestedExpanded nestedPairs nestedSpelling
    symbolicMethods rawDomainsNested domainsNested (Allocated.op nestedExpanded (.inl true))
  have typed := exactDomain ▸ guard
  change (Signature.Context.extend (sig := nestedHeader.signature) .empty (fun _ : PUnit => none)).Guard at typed
  rcases typed with absurd | absurd
  · exact absurd.elim
  · cases absurd.property

private theorem nested_prefixes : nestedPrepared.OriginalPrefixes nestedNamed := by
  intro index
  cases index <;> exact ⟨⟨none, .absent⟩, (by intro impossible; cases impossible), rfl⟩

private theorem nested_upper_licensed : nestedPrepared.UpperLicenses nestedNamed := by
  intro point
  have exactPoint := only_nested_parent point
  subst point
  change (symbolicMethods parentIndex).code.Licensed joinedScopeNested.domains chain _
  rw [positive_nested_guard_calls_j]
  refine .apply middleOp middleOperands ?_ ?_
  · intro slot
    rcases slot with absent | marker
    · exact absent.elim
    · cases marker
      exact .var parentSlot
  · exact fun guard => (middle_no_tests guard).elim

private theorem nativeNestedLicenses :
    SignatureOutputGuardAssembly.Licenses earlier nestedScopes nestedReadings nestedRequestsAt nestedChecks nestedReify
      nestedPlans symbolicMethods nestedNamed :=
  ⟨SignatureOutputGuardAssembly.prefixes_of_original earlier nestedScopes nestedReadings nestedRequestsAt nestedChecks
    nestedReify nestedPlans symbolicMethods nestedNamed nested_prefixes, nested_upper_licensed⟩

private abbrev nestedEvidence := SignatureOutputGuardAssembly.admission earlier nestedScopes nestedReadings
  nestedRequestsAt nestedChecks nestedReify nestedPlans symbolicMethods nestedNamed nativeNestedLicenses

private abbrev nestedRuntime := SignatureOutputGeneratedGuardDriver.expandedRuntime current positiveState
  nestedLocations nestedRequests nestedProfiles nestedProvided

private def parentCompanion : CompanionWithOutput parentBeta :=
  Classical.choice (CompanionWithOutput.available parentBeta (fun _ => rfl) (fun _ => rfl))

private def nestedInstallation : SignatureOutputComputationAppend.Installed nestedRuntime nestedPrepared.additions :=
  ⟨nestedEvidence, fun address => by
    cases address with
    | inl index =>
      cases index
      · exact parentReading
      · exact childReading
    | inr parent =>
      have exactPoint := only_nested_parent parent
      subst parent
      exact parentCompanion.reading⟩

private def nestedAssembly :
    SignatureOutputLocatedMethodDriver.Accepted current positiveState nestedLocations nestedRequests nestedProvided stagePrinting rfl
      nestedReifyFamily nestedRepresentations :=
  ⟨_, (Option.some_get nested_declaration_checks).symm, nestedProfiles, nested_profile_recovers, nestedPrepared, nestedInstallation⟩

/-- Compile the written beta and its non-root J argument together.
    The actual located driver emits and checks the induced signed guard. -/
theorem written_positive_j_argument_compiles :
    SignatureOutputLocatedMethodDriver.compileWithLocatedMethods current positiveState nestedLocations nestedRequests nestedProvided
      stagePrinting rfl nestedReifyFamily nestedRepresentations = some nestedAssembly :=
  SignatureOutputLocatedMethodDriver.compileWithLocatedMethods_replay _ _ _ _ _ _ _ _ _ nestedAssembly

private abbrev nestedParentAddress : CompanionAddresses nestedSites := .inl false
private abbrev nestedChildAddress : CompanionAddresses nestedSites := .inl true
private abbrev nestedCompanionAddress : CompanionAddresses nestedSites := .inr parentIndex

private abbrev nestedCompiled := nestedInstallation.step.next.compiled
private abbrev nestedSeed := nestedInstallation.seed rows
private abbrev nestedRows := nestedInstallation.freeRows rows
private abbrev nestedCarrier := (nestedCompiled.Free nestedSeed).carrier ()
private abbrev nestedUnit := (nestedInstallation.unit rows).component ()
private abbrev nestedBetaRow := nestedInstallation.generatedRow rows nestedParentAddress PUnit.unit
private abbrev nestedChildRow := nestedInstallation.generatedRow rows nestedChildAddress PUnit.unit

private theorem nested_parent_meaning :
    nestedRuntime.interpretation nestedParentAddress parentReading = (nestedChecked false).interpretation := by
  rfl

private theorem nested_companion_meaning :
    nestedRuntime.interpretation nestedCompanionAddress parentCompanion.reading =
      parentCompanion.companionInterpretation (nestedChecked false).interpretation := by
  rfl

/-- The lower face remains the generated reflexive companion of the
    outer computation, using its actual written J method. -/
theorem positive_parent_lower_is_companion :
    nestedCarrier.restrict (nestedInstallation.observedOutput rows nestedParentAddress PUnit.unit) (CubeSub.close false) =
      nestedInstallation.observedOutput rows nestedCompanionAddress PUnit.unit := by
  have faces := nestedInstallation.observedOutput_beta_faces rows nestedParentAddress PUnit.unit parentBeta rfl parentCompanion
  have replay := nestedInstallation.observedOutput_exact rows nestedCompanionAddress PUnit.unit
  change nestedInstallation.observedOutput rows nestedCompanionAddress PUnit.unit =
    nestedUnit.apply (parentCompanion.reading.evaluate (nestedRuntime.interpretation nestedCompanionAddress parentCompanion.reading)
      PUnit.unit) at replay
  have lower := replay.trans (congrArg (fun meaning => nestedUnit.apply (parentCompanion.reading.evaluate meaning PUnit.unit))
    nested_companion_meaning)
  have first := faces.1
  change nestedCarrier.restrict (nestedInstallation.observedOutput rows nestedParentAddress PUnit.unit) (CubeSub.close false) =
    nestedUnit.apply (parentCompanion.reading.evaluate (parentCompanion.companionInterpretation
      (nestedRuntime.interpretation nestedParentAddress parentReading)) PUnit.unit) at first
  exact (first.trans (congrArg (fun meaning => nestedUnit.apply
    (parentCompanion.reading.evaluate (parentCompanion.companionInterpretation meaning) PUnit.unit))
    nested_parent_meaning)).trans lower.symm

private abbrev nestedSignedPath : nestedCompiled.scope.direct.Cell :=
  SignatureAppendedComputationGuards.freshName earlier nestedExpanded nestedPairs nestedSpelling symbolicMethods
    rawDomainsNested domainsNested parentIndex

private theorem nested_signed_subject : nestedCompiled.written.cell nestedSignedPath = parentOp :=
  SignatureAppendedComputationGuards.fresh_subject earlier nestedExpanded nestedPairs nestedSpelling symbolicMethods
    rawDomainsNested domainsNested parentIndex

private theorem nested_signed_degree : nestedCompiled.written.dimension nestedSignedPath = 0 :=
  SignatureAppendedComputationGuards.fresh_dimension earlier nestedExpanded nestedPairs nestedSpelling symbolicMethods
    rawDomainsNested domainsNested parentIndex

private theorem nested_signed_upper : HEq ((nestedCompiled.written.identity nestedSignedPath).endpoint true) (symbolicMethods parentIndex).code := by
  have compare :
      ∀ {first next : (d : Nat) × DeclarativeRaw.Named.Cell Nat nestedHeader.names d},
        first = next → ∀ (start : first.2.Checked) (finish : next.2.Checked),
          HEq start finish → HEq (start.ends true).code (finish.ends true).code := by
    rintro _ _ rfl start finish same
    obtain rfl := eq_of_heq same
    rfl
  exact compare
    (SignatureAppendedComputationGuards.fresh_named_cell earlier nestedExpanded nestedPairs nestedSpelling symbolicMethods
      rawDomainsNested domainsNested parentIndex)
    (nestedCompiled.scope.cells nestedSignedPath)
    (SignatureAppendedComputationGuards.checkedCell earlier nestedExpanded (nestedPairs parentIndex) (nestedSpelling parentIndex)
      (symbolicMethods parentIndex))
    (SignatureAppendedComputationGuards.fresh_cell_exact earlier nestedExpanded nestedPairs nestedSpelling symbolicMethods
      rawDomainsNested domainsNested parentIndex)

private abbrev childSlot : (nestedHeader.signature.head middleOp).inputs.scope.Variable := Sum.inr PUnit.unit

set_option maxHeartbeats 800000 in
private theorem check_positive_nested_upper {op : nestedHeader.signature.Operation} {dimension : Nat}
    (path : Signature.IdentityConstructor nestedHeader.signature op dimension)
    (subject : op = parentOp) (degree : dimension = 0)
    (cap : HEq (path.endpoint true) (symbolicMethods parentIndex).code)
    (licensed : let actual : nestedRows.Row op := subject.symm ▸ nestedBetaRow
      DemandTerm.Eval nestedRows (fun slot => nestedRows.input actual slot) ((path.endpoint true).lower chain)
        (((nestedCompiled.Free nestedSeed).carrier _).restrict (nestedRows.output actual) (path.face true))) :
    nestedCarrier.restrict (nestedInstallation.observedOutput rows nestedParentAddress PUnit.unit) (CubeSub.close true) =
      nestedInstallation.observedOutput rows nestedChildAddress PUnit.unit := by
  subst op
  subst dimension
  let valuation := fun slot => nestedRows.input nestedBetaRow slot
  change DemandTerm.Eval nestedRows valuation ((path.endpoint true).lower chain)
    (nestedCarrier.restrict (nestedInstallation.observedOutput rows nestedParentAddress PUnit.unit) (CubeSub.close true)) at licensed
  rw (config := { transparency := .default }) [eq_of_heq cap, positive_nested_guard_calls_j] at licensed
  have calledInput : nestedRows.input nestedChildRow childSlot = nestedUnit.apply (7 : Nat) :=
    ((nestedInstallation.generated_exact rows nestedChildAddress PUnit.unit).1 childSlot).trans
      (congrArg nestedUnit.apply (nested_inputs_seven true))
  have callingInput : valuation parentSlot = nestedUnit.apply (7 : Nat) :=
    ((nestedInstallation.generated_exact rows nestedParentAddress PUnit.unit).1 parentSlot).trans
      (congrArg nestedUnit.apply (nested_inputs_seven false))
  have agrees := callingInput.trans calledInput.symm
  exact TargetEvaluation.unique nestedRows valuation (nestedCompiled.free_full nestedSeed).functional _ licensed
    (DemandTerm.Eval.call (records := nestedRows) (op := middleOp) _ nestedChildRow (fun slot => by
      rcases slot with absent | marker
      · exact absent.elim
      · cases marker
        exact agrees ▸ DemandTerm.Eval.var (records := nestedRows) (env := valuation) parentSlot))

/-- The upper face selects the row installed for the exact source
    position of the written J, with the original retained arguments. -/
theorem positive_parent_upper_is_selected_j :
    nestedCarrier.restrict (nestedInstallation.observedOutput rows nestedParentAddress PUnit.unit) (CubeSub.close true) =
      nestedInstallation.observedOutput rows nestedChildAddress PUnit.unit := by
  apply check_positive_nested_upper (nestedCompiled.written.identity nestedSignedPath) nested_signed_subject nested_signed_degree nested_signed_upper
  exact (nestedCompiled.original_endpoint nestedRows (nestedCompiled.free_is_source_model nestedSeed) nestedSignedPath true
    (nested_signed_subject.symm ▸ nestedBetaRow)).2

end GeneratedPositiveArgument

end
end NatCubical.Glue.Sections.SignatureRepresentedPositiveMethodExample
