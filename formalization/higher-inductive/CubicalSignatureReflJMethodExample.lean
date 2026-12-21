import CubicalSignatureOutputLocatedMethodDriver
import CubicalSignatureGeneratedBasedMethods
import CubicalSignatureOutputGeneratedGuardDriver
import CubicalSignatureOrdinalRawCompiler
import CubicalSignatureConstructorObservation

namespace NatCubical.Glue.Sections.SignatureReflJMethodExample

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


private abbrev codeReflexivity : Synthesized context :=
  .codePath (CodeIdentity.reflexive start.name) ⟨Term.named (CodeIdentity.refl start.name), fun _ => rfl⟩

private abbrev evaluateKernel :=
  kernelCheck identityHost atStart (binder := binder) rfl prepared.1 prepared.2.1 prepared.2.2 atStart codeReflexivity

private theorem kernel_checks : evaluateKernel.isSome := by
  obtain ⟨agreement, found⟩ := (identityHost.conversion_exists start.name start.name).mpr rfl
  change ((identityHost.conversion start.name start.name).bind (fun _ =>
    (identityHost.conversion start.name start.name).bind (fun _ => some (_ : KernelResult prepared.1)))).isSome
  rw [found, Option.bind_some, Option.bind_some]
  rfl

private def childKernel := evaluateKernel.get kernel_checks

private abbrev childCode := prepared.1.atArguments childKernel.arguments.identity

private abbrev actualChildMember : MemberAt childCode :=
  cast (congrArg SectionAt (Expr.result_type prepared.1 childKernel.arguments)) childKernel.sectionAt

private abbrev identity := MemberIdentity.reflexive childCode actualChildMember.term.name actualChildMember.atParameter

private def identityMember : MemberAt identity.code :=
  cast (congrArg SectionAt identity.code_decodes.symm)
    ⟨Term.named (MemberIdentity.refl childCode actualChildMember.term.name actualChildMember.atParameter), fun _ => rfl⟩

private abbrev identityName : Term context russellUniverse.{0} := Term.named identity.code

private abbrev locals : List (Value context) :=
  [.core atStart, .core retainedMethod, .core (.code identityName)]

private abbrev state : State.{0} Value := ⟨context, locals⟩

private def childChecked :
    CheckedJWithOutput registry environment external full supply adapter output locals (.localVar 0) (.localVar 2)
      (.localVar 1) (.localVar 0) (.refl (.localVar 0)) (.core childKernel.output) :=
  ⟨⟨atStart, rfl, binder, rfl, opened, rfl, retainedMethod, rfl,
    prepared.1, prepared.2.1, prepared.2.2, (Classical.choose_spec native_prepares).1⟩,
    atStart, rfl, codeReflexivity, rfl, childKernel, (Option.some_get kernel_checks).symm, rfl⟩

private abbrev child : Occurrence registry := .j (.localVar 0) (.localVar 2) (.localVar 1) (.localVar 0) (.refl (.localVar 0))

private abbrev childReading : ReadingWithOutput environment external full supply adapter output locals child :=
  .elimination childChecked

private abbrev checkNative :=
  SignatureCompleteTerms.elaborateWithOutput registry environment external full supply adapter output context locals

private abbrev method : SignatureCompleteTerms.Raw registry := .refl child.raw

private abbrev methodCore : Synthesized context := .member identity.code identityMember

/-- This checked reflexivity refers to the actual J-produced member.
    Its native type is the reflexive member-identity code of that value. -/
theorem written_refl_method_reads : checkNative method = some (.core methodCore) := by
  change ((checkNative child.raw).bind Value.eraseCore).bind
    (fun core => (Binding.reflectReflexivity core).map Value.core) = _
  exact congrArg (fun read => (read.bind Value.eraseCore).bind
    (fun core => (Binding.reflectReflexivity core).map Value.core)) childReading.lexical_exact

private abbrev parentOpened := SignatureLargeApplication.weakenTerm binder.forget identityName

private theorem parent_open_at_refl : binder.refl.thenMap parentOpened.name = identity.code :=
  Map.equal_of_apply_eq fun point => congrArg identity.code.apply (binder.refl_over point)

private theorem parent_motive_exists :
    ∃ data, Binding.motive identityHost binder parentOpened methodCore = some data ∧
      data.1.code = parentOpened.name := by
  let method : MemberAt (binder.refl.thenMap parentOpened.name) := parent_open_at_refl.symm ▸ identityMember
  have authorized :
      identityHost.member (expected := binder.refl.thenMap parentOpened.name) identityMember = some method :=
    (identityHost.member_eq_some identityMember method).mpr ⟨parent_open_at_refl.symm, rfl⟩
  unfold Binding.motive
  change ∃ data, (identityHost.member (expected := binder.refl.thenMap parentOpened.name) identityMember).bind _ = _ ∧ _
  rw [authorized]
  exact ⟨_, rfl, rfl⟩

private def parentMotive := Classical.choose parent_motive_exists

private def parentBeta :
    CheckedBetaWithOutput registry environment external full supply adapter output locals (.localVar 0) (.localVar 4) method
      (.core (Binding.beta parentMotive.1 parentMotive.2.1 parentMotive.2.2)) :=
  ⟨⟨atStart, rfl, binder, rfl, parentOpened, rfl, methodCore,
      congrArg (fun computed => computed.bind Value.eraseCore) written_refl_method_reads,
      parentMotive.1, parentMotive.2.1, parentMotive.2.2, (Classical.choose_spec parent_motive_exists).1⟩, rfl⟩

private abbrev parent : Occurrence registry := .jBeta (.localVar 0) (.localVar 4) method

private abbrev parentReading : ReadingWithOutput environment external full supply adapter output locals parent :=
  .computation parentBeta

private abbrev rawRoot : SignatureCompleteTerms.Raw registry := .letE parent.raw (.localVar 1)
private abbrev written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry)) := [.decode rawRoot]
private def declaration : SignatureGeneratedDeclarationProgram.DeclarationAddress written rawRoot := .first .decode
private abbrev parentPosition : Position rawRoot parent.raw := .descend .here .letValue
private abbrev methodPosition : Position rawRoot method := .descend parentPosition .betaMethod
private abbrev childPosition : Position rawRoot child.raw := .descend methodPosition .reflPoint
private abbrev relative : Position method child.raw := .descend .here .reflPoint

private abbrev declarationHost :=
  SignatureOutputAwareDeclarations.fullHostWithOutput registry environment external full supply output

private theorem declaration_accepted :
    (SignatureCompleteSignature.elaborate declarationHost context locals written).isSome := by
  have native : checkNative rawRoot = some (.core (.code start)) :=
    congrArg (fun read => read.bind (fun value : Value context => some ((value :: locals)[1]))) parentReading.lexical_exact
  have code : declarationHost.code context locals rawRoot = some start := by
    change (checkNative rawRoot).bind _ = _
    rw [native]
    rfl
  apply Option.isSome_of_eq_some
  apply (SignatureCompleteSignature.elaborate_iff declarationHost).mpr
  exact .extend ⟨_, .decode code, rfl⟩ (.empty _ _)

private theorem choose_location {occurrence : Occurrence registry} (place : Position rawRoot occurrence.raw)
    (actual : ReadingWithOutput environment external full supply adapter output locals occurrence)
    (scope : SignatureOutputDeclarationScope.locate registry environment external full supply output state declaration place = some state) :
    SignatureOutputDeclarationScope.locateComputation registry environment external full supply output state declaration place =
      some ⟨state, actual⟩ := by
  let check (active : State.{0} Value) :=
    (readWithOutput environment external full supply adapter output active.locals occurrence).map
      (fun selected : ReadingWithOutput environment external full supply adapter output active.locals occurrence =>
        (⟨active, selected⟩ : SignatureOutputInferredSites.ScopedReading (external := external) (full := full)
          (supplier := supply) (output := output) occurrence))
  let stamp (selected : ReadingWithOutput environment external full supply adapter output locals occurrence) :
      SignatureOutputInferredSites.ScopedReading (external := external) (full := full) (supplier := supply)
        (output := output) occurrence := ⟨state, selected⟩
  exact (congrArg (fun selected => selected.bind check) scope).trans
    (congrArg (Option.map stamp) (readWithOutput_replay environment external full supply adapter output locals actual))

private theorem parent_locates :
    SignatureOutputDeclarationScope.locateComputation registry environment external full supply output state declaration parentPosition =
      some ⟨state, parentReading⟩ :=
  choose_location parentPosition parentReading rfl

theorem written_refl_locates_j :
    SignatureOutputDeclarationScope.locateComputation registry environment external full supply output state declaration childPosition =
      some ⟨state, childReading⟩ :=
  choose_location childPosition childReading rfl

open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles)
open SignatureInferredComputationAssembly (BetaSites generatedPair)

private def locations : Bool → Location current (registry := registry) written
  | false => ⟨rawRoot, declaration, parent, parentPosition⟩
  | true => ⟨rawRoot, declaration, child, childPosition⟩

theorem original_j_is_refl_operand :
    locations true = SignatureLocatedBasedMethod.descendantLocation current (locations false) child rfl relative :=
  rfl

private abbrev originalLocation (index : Bool) :=
  Located current (environment := environment) (external := external)
    (full := full) (supplier := supply) (output := output) state locations index

private def placed : (index : Bool) → originalLocation index
  | false => ⟨⟨state, parentReading⟩, parent_locates⟩
  | true => ⟨⟨state, childReading⟩, written_refl_locates_j⟩

private def nativeReading : (index : Bool) →
    ReadingWithOutput environment external full supply adapter output locals (locations index).source
  | false => parentReading
  | true => childReading

private theorem child_at_nat_code : childReading.motive.code = motiveCode childReading.binder.scope :=
  (Classical.choose_spec native_prepares).2.trans (constant_code _)

private def childProjection : Map childReading.target PresheafNat.naturals :=
  cast (congrArg (fun code => Map (Russell.decodeFibrant code).family.total PresheafNat.naturals) child_at_nat_code.symm)
    (SignatureInferredResultRealization.projection PresheafNat.natKan childReading.binder.scope)

private def childEndpoint : Map context PresheafNat.naturals :=
  childKernel.expression.compile.code.execute.thenMap childProjection

/-- Read the decoded identity fibre over the actual selected endpoint.
    The base of its parent motive is the original J environment. -/
private def parentProjection : Map parentReading.target PresheafNat.naturals :=
  parentReading.motive.family.family.projection.thenMap (binder.forget.thenMap childEndpoint)

private def observations : ∀ index : Bool, Map (nativeReading index).target PresheafNat.naturals
  | false => parentProjection
  | true => childProjection

private def candidates (index : Bool) :
    SignatureInferredResultSorts.Candidate sortNames diagram (nativeReading index).binder.scope :=
  ⟨(), (), rfl, (nativeReading index).motive.code, observations index⟩

private def classifier : Classifies (J := sorts) (SortLabel := Unit) (VarLabel := Nat) context :=
  fun _ _ _ _ core shape profile => core = retainedMethod ∧ shape = .literal () 0 ∧ profile = ((), 0)

private def retained (index : Nat) (_ : Synthesized context) : Bool := index == 1

private def profile (index : Bool) : Request sortNames diagram Nat state (nativeReading index) :=
  ⟨⟨if index then 0 else 1, PUnit.unit⟩, Labels.numeric, classifier, retained, sortEq, [candidates index]⟩

private def chosenSlot :
    Unique sortNames classifier (PrefixState.empty (J := sorts) (VarLabel := Nat)) 1 retainedMethod :=
  ⟨⟨.literal () 0, ((), 0), .literal rfl, rfl, rfl, rfl⟩, fun ⟨_, _, _, _, rfl, rfl⟩ => rfl⟩

private def trace (index : Bool) : (profile index).Trace :=
  .omitted (.core (.code identityName)) rfl (.code identityName) rfl rfl
    (.retained (.core retainedMethod) rfl retainedMethod rfl rfl chosenSlot
      (.omitted (.core atStart) rfl atStart rfl rfl .done))

private theorem catalog_selects (index : Bool) : (profile index).readSort.isSome :=
  (SignatureInferredResultSorts.resolve_iff identityHost (nativeReading index).motive.code
    (profile index).sortEq (profile index).catalog).mpr
    ⟨candidates index, List.mem_singleton_self _, rfl, fun _other found _ =>
      congrArg SignatureInferredResultSorts.Candidate.sort (List.mem_singleton.mp found)⟩

private def inferred (index : Bool) : (profile index).Checked :=
  ⟨trace index, infer_replay (profile index).labels sortNames state (profile index).classes
      (profile index).retain (trace index),
    (profile index).readSort.get (catalog_selects index), (Option.some_get (catalog_selects index)).symm⟩

private theorem reads_seven :
    (environment.host context).read (i := ()) (d := 0) retainedMethod = some (7 : Nat) := by
  let present : Nonempty (context.At 0) := ⟨PUnit.unit⟩
  change readOperand context retainedMethod = _
  unfold readOperand
  rw [dite_eq_left present]
  let point := Classical.choice present
  apply (chart.read_exact identityHost point retainedMethod 7).mpr
  exact ⟨rfl, congrArg (fun map : Map context PresheafNat.naturals => map.apply point)
    (SignatureInferredResultRealization.forget_name PresheafNat.natKan (seven context))⟩

private theorem observed_inputs (index : Bool) : (profile index).ProvidesInputs := by
  intro _ _ _ _ _ core shape profile chosen
  change core = retainedMethod ∧ shape = .literal () 0 ∧ profile = ((), 0) at chosen
  obtain ⟨rfl, rfl, rfl⟩ := chosen
  exact ⟨(7 : Nat), reads_seven⟩

private def requests (index : Bool) (located : originalLocation index) :
    Request sortNames diagram Nat located.val.1 located.val.2 := by
  have same := Located.unique current state locations (placed index) located
  subst located
  cases index
  · exact profile false
  · exact profile true

private theorem provided (index : Bool) (located : originalLocation index) :
    (requests index located).ProvidesInputs := by
  have same := Located.unique current state locations (placed index) located
  subst located
  cases index
  · change (profile false).ProvidesInputs
    exact observed_inputs false
  · change (profile true).ProvidesInputs
    exact observed_inputs true

private def profiles : Profiles current state locations requests
  | false => ⟨placed false, inferred false⟩
  | true => ⟨placed true, inferred true⟩

private theorem recovered_profiles :
    SignatureOutputDeclarationAppend.Exact.inferAll current state locations requests = some profiles :=
  SignatureOutputDeclarationAppend.Exact.inferAll_of_profiles _ _ _ _ profiles

open SignatureIntrinsicBoundaries (Symbolic Local)
open SignatureSymbolicClosures (Closure)
open SignatureNestedInheritedOperands (localEntry localTable_lookup)
open SignatureLocatedMethodReader (CallAt)

private abbrev sites := SignatureOutputDeclarationAppend.Exact.sites current state locations requests profiles
private abbrev betaIndex : BetaSites sites := ⟨false, True.intro⟩

private theorem only_refl_parent (point : BetaSites sites) : point = betaIndex := by
  apply Subtype.ext
  rcases point with ⟨index, meaningful⟩
  cases index
  · rfl
  · exact False.elim meaningful

private abbrev expanded := withCompanions sites
private abbrev fresh := Allocated.checked (Token := Unit) expanded
private abbrev header := Allocated.appendedHeader (Token := Unit) expanded earlier.compiled.headers
private abbrev pairs := generatedPair sites

private abbrev scopes (index : Bool) := (profiles index).1.val.1
private abbrev readings (index : Bool) := (profiles index).1.val.2
private abbrev requestsAt (index : Bool) := requests index (profiles index).1
private abbrev checkedAt (index : Bool) := (profiles index).2

private abbrev spelling (point : BetaSites sites) :=
  SignatureOutputGuardAssembly.spellings (Token := Unit) scopes readings requestsAt checkedAt point

private abbrev names :=
  SignatureAppendedComputationGuards.variables earlier expanded (pairs betaIndex) (spelling betaIndex)

private abbrev oldStack :=
  SignatureOutputClosureMethods.entriesAt (state := state) (inference := profile false) stagePrinting sites betaIndex
    (spelling betaIndex) parentReading (inferred false) rfl (provided false (placed false)) none

private abbrev stack := SignatureClosureWidening.stack fresh oldStack

private abbrev parentLocal : Local earlier.compiled.headers names :=
  localEntry (state := state) (request := profile false) stagePrinting (inferred false)
    sites betaIndex rfl (spelling betaIndex) (Sum.inr PUnit.unit)

private theorem old_parent_local :
    oldStack[1]? = some (some (.direct parentLocal.2.2)) :=
  SignatureSymbolicClosures.captureStack_retained (fun _ => none) 1
    (localTable_lookup (state := state) (request := profile false) stagePrinting (inferred false)
      sites betaIndex rfl (spelling betaIndex) 1 (Sum.inr PUnit.unit) rfl)

private theorem widened_parent_local :
    stack[1]? = some (some (.direct (SignatureNestedInheritedOperands.widen fresh parentLocal.2.2))) :=
  SignatureClosureWidening.stack_contains fresh oldStack old_parent_local

private def childPacket :
    CallAt current stagePrinting state locations requests profiles betaIndex
      (spelling betaIndex) stack true child relative where
  routed := rfl
  arguments slot := by
    rcases slot with absent | marker
    · exact absent.elim
    · cases marker
      refine ⟨SignatureNestedInheritedOperands.widen fresh parentLocal.2.2, ?_⟩
      change (List.map (fun stored => stored.bind Closure.readback) stack)[1]? = _
      exact List.getElem?_map.trans
        (congrArg (Option.map fun stored => stored.bind Closure.readback) widened_parent_local)

private theorem selected_child_packet :
    SignatureLocatedMethodReader.readCall current stagePrinting state locations requests profiles betaIndex (spelling betaIndex)
      child relative stack = some ⟨true, childPacket⟩ := by
  apply SignatureLocatedMethodReader.readCall_replay_unique _ _ _ _ _ _ _ _ childPacket
  intro index route
  cases index
  · have mismatch := congrArg Location.source (route.symm.trans childPacket.routed)
    cases mismatch
  · rfl

private abbrev childSymbol :=
  childPacket.symbolic current stagePrinting state locations requests profiles betaIndex (spelling betaIndex)
    stack true child relative

private abbrev childLocal : Local header names := ⟨(), 0, childSymbol⟩

private abbrev resolve :=
  SignatureLocatedMethodReader.resolve current stagePrinting state locations requests profiles betaIndex (spelling betaIndex)

private theorem child_exactly_resolves : resolve child relative stack = some childLocal := by
  let pack (found : SignatureLocatedMethodReader.LocatedCall current stagePrinting state locations requests profiles
      betaIndex (spelling betaIndex) child relative stack) : Local header names :=
    ⟨_, _, found.2.symbolic current stagePrinting state locations requests profiles betaIndex (spelling betaIndex)
      stack found.1 child relative⟩
  exact congrArg (Option.map pack) selected_child_packet

private abbrev activeCalls :=
  SignatureLocatedMethodReader.calls current stagePrinting state locations requests profiles

private def locatedReflWitness :
    SignatureLocatedMethodReader.Supported current stagePrinting state locations requests profiles betaIndex (spelling betaIndex)
      oldStack :=
  ⟨.direct childSymbol.refl, .refl (.based child_exactly_resolves) rfl, childSymbol.refl, rfl⟩

private abbrev locatedRead :=
  SignatureLocatedMethodReader.read current stagePrinting state locations requests profiles betaIndex (spelling betaIndex) oldStack

private theorem located_found : locatedRead.isSome :=
  (SignatureLocatedClosureDispatch.compile_iff _ _ _ _ _ _ _ _ _ _ (calls := activeCalls)).mpr ⟨locatedReflWitness⟩

private def locatedMethod := locatedRead.get located_found

private abbrev oldHeads :=
  SignatureLexicalBoundaryLowering.HeadNames.numeric earlier.compiled.headers stagePrinting.oldRoot stagePrinting.token

private abbrev oldRules := SignatureNestedInheritedOperands.structural stagePrinting names

private theorem old_j_not_compiled {entries : List (Option (Local earlier.compiled.headers names))} {i d}
    {body : Symbolic earlier.compiled.headers names i d}
    (derived : SignatureIntrinsicBoundaries.Compiles earlier.compiled.headers names registry oldHeads oldRules entries child.raw body) :
    False := by
  cases derived with
  | extension _ impossible => exact impossible

private theorem old_refl_not_compiled {entries : List (Option (Local earlier.compiled.headers names))} {i d}
    {body : Symbolic earlier.compiled.headers names i d}
    (derived : SignatureIntrinsicBoundaries.Compiles earlier.compiled.headers names registry oldHeads oldRules entries method body) :
    False := by
  cases derived with
  | refl parsed => exact old_j_not_compiled parsed
  | extension _ impossible => exact impossible

private theorem old_j_not_normalized {entries : List (Option (Closure earlier.compiled.headers names))}
    {closed : Closure earlier.compiled.headers names}
    (derived : SignatureSymbolicClosures.Dispatches earlier.compiled.headers names registry oldHeads oldRules entries child.raw closed) :
    False := by
  cases derived with
  | ordinary parsed => exact old_j_not_compiled parsed

private theorem old_refl_not_normalized {entries : List (Option (Closure earlier.compiled.headers names))}
    {closed : Closure earlier.compiled.headers names}
    (derived : SignatureSymbolicClosures.Dispatches earlier.compiled.headers names registry oldHeads oldRules entries method closed) :
    False := by
  cases derived with
  | refl parsed _ => exact old_j_not_normalized parsed
  | ordinary parsed => exact old_refl_not_compiled parsed

private abbrev baseReader :
    SignatureLocatedClosureDispatch.BaseReader header names registry method :=
  SignatureLocatedMethodReader.unchanged current stagePrinting state locations requests profiles betaIndex (spelling betaIndex)

private theorem base_misses_j : baseReader relative stack = none := by
  classical
  unfold baseReader SignatureLocatedMethodReader.unchanged
  apply dite_eq_right
  rintro ⟨prior, _, found⟩
  exact old_j_not_normalized ((SignatureSymbolicClosures.normalize earlier.compiled.headers
    names registry oldHeads oldRules prior child.raw).get found).derives

private theorem base_misses_refl : baseReader (Position.here : Position method method) stack = none := by
  classical
  unfold baseReader SignatureLocatedMethodReader.unchanged
  apply dite_eq_right
  rintro ⟨prior, _, found⟩
  exact old_refl_not_normalized ((SignatureSymbolicClosures.normalize earlier.compiled.headers
    names registry oldHeads oldRules prior method).get found).derives

private abbrev LocatedDispatch {node : SignatureCompleteTerms.Raw registry} (place : Position method node)
    (value : Closure header names) :=
  SignatureLocatedClosureDispatch.Dispatches header names registry method baseReader resolve place stack value (calls := activeCalls)

private theorem located_j_exact {node : SignatureCompleteTerms.Raw registry} {place : Position method node}
    {value : Closure header names}
    (found : LocatedDispatch place value) (shape : node = child.raw) (atPath : HEq place relative) :
    value = .direct childSymbol := by
  cases found with
  | unchanged _ read =>
    cases shape
    obtain rfl := eq_of_heq atPath
    cases base_misses_j.symm.trans read
  | @based _ _ occurrence _ _ read =>
    cases occurrence with
    | j center motive method endpoint proof =>
      change SignatureCompleteTerms.Raw.j center motive method endpoint proof = _ at shape
      injection shape with sameCenter sameMotive sameMethod sameEndpoint sameProof
      subst center
      subst motive
      subst method
      subst endpoint
      subst proof
      obtain rfl := eq_of_heq atPath
      cases Option.some.inj (read.symm.trans child_exactly_resolves)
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

private theorem located_refl_exact {node : SignatureCompleteTerms.Raw registry} {place : Position method node}
    {value : Closure header names}
    (found : LocatedDispatch place value) (shape : node = method) (atPath : HEq place (Position.here : Position method method)) :
    value = .direct childSymbol.refl := by
  cases found with
  | unchanged _ read =>
    cases shape
    obtain rfl := eq_of_heq atPath
    cases base_misses_refl.symm.trans read
  | @based _ _ occurrence _ _ _ =>
    cases occurrence <;> cases shape
  | refl inner read =>
    obtain rfl := SignatureCompleteTerms.Raw.refl.inj shape
    obtain rfl := eq_of_heq atPath
    have exactChild := located_j_exact inner rfl HEq.rfl
    cases exactChild
    cases Option.some.inj read
    rfl
  | localVar => cases shape
  | letE => cases shape
  | letUnrepresented => cases shape
  | positiveApply => cases shape
  | externalApply => cases shape
  | externalLargeApply => cases shape
  | call => cases shape
  | finiteCall => cases shape

theorem located_refl_emits_actual_j : locatedMethod.body = childSymbol.refl := by
  have computed := located_refl_exact locatedMethod.derives rfl HEq.rfl
  have settled := Option.some.inj (locatedMethod.readback.symm.trans (congrArg Closure.readback computed))
  exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj settled).2)).2

open SignatureOutputGeneratedGuardDriver (MethodReader PreparedWithMethod readMethods)

private def representations (profiles : Profiles current state locations requests)
    (point : BetaSites (SignatureOutputDeclarationAppend.Exact.sites current state locations requests profiles)) :
    Option (SignatureOutputRepresentedMethodDriver.CapturesFor current state locations requests
      provided stagePrinting rfl profiles point) :=
  none

private abbrev legacyReader :=
  SignatureOutputGeneratedGuardDriver.inheritedMethodReader current state locations requests profiles stagePrinting rfl

private abbrev nestedReader :=
  SignatureOutputGeneratedGuardDriver.nestedMethodReader current state locations requests profiles stagePrinting rfl

private abbrev directBased :=
  SignatureOutputGeneratedGuardDriver.basedMethodReader current state locations requests profiles stagePrinting rfl

private abbrev previousReader :=
  SignatureOutputRepresentedMethodDriver.methodReader current state locations requests provided stagePrinting rfl
    profiles (representations profiles)

private abbrev locatedReader :=
  SignatureOutputLocatedMethodDriver.locatedReader current state locations requests provided stagePrinting rfl
    profiles (representations profiles)

private abbrev fullReader :=
  SignatureOutputLocatedMethodDriver.methodReader current state locations requests provided stagePrinting rfl
    profiles (representations profiles)

private theorem legacy_declines : legacyReader.read betaIndex = none := rfl

private theorem nested_declines : nestedReader.read betaIndex = none := by
  cases found : nestedReader.read betaIndex with
  | none => rfl
  | some retained =>
    cases retained with
    | structural checked => exact (old_refl_not_compiled checked.certificate.derives).elim

private theorem direct_declines : directBased.read betaIndex = none := by
  cases found : directBased.read betaIndex with
  | none => rfl
  | some selected =>
    have impossible := selected.2.routed
    change none = some (locations selected.1) at impossible
    cases impossible

private theorem preceding_declines : previousReader.read betaIndex = none := by
  have noLocal : (SignatureOutputGeneratedGuardDriver.localMethodReader current state locations
      requests profiles).read betaIndex = none := rfl
  have noFunctional :
      (SignatureOutputRepresentedMethodDriver.closureMethodReader current state locations requests
        provided stagePrinting rfl profiles (representations profiles)).read betaIndex = none := rfl
  simp [previousReader, SignatureOutputRepresentedMethodDriver.methodReader, SignatureOutputGeneratedGuardDriver.basedReaders,
    SignatureOutputGeneratedGuardDriver.inheritedReaders, SignatureOutputGeneratedGuardDriver.localOrInheritedReader,
    MethodReader.orElse, noLocal, legacy_declines, nested_declines, direct_declines, noFunctional]

private def chosenMethod (point : BetaSites sites) : fullReader.Read point :=
  (only_refl_parent point).symm ▸ .inr locatedMethod

private theorem chosen_method_replays (point : BetaSites sites) :
    fullReader.read point = some (chosenMethod point) := by
  have realParent := only_refl_parent point
  subst point
  let permitted (point : BetaSites sites) := NoFiniteCall (pairs point).method
  exact MethodReader.orElse_replay_next (previousReader.onlyWhen permitted) locatedReader betaIndex locatedMethod
    (previousReader.onlyWhen_none_of_none permitted betaIndex preceding_declines)
    (Option.some_get located_found).symm

private def reifyFamily (known : Profiles current state locations requests) :
    SignatureOutputGeneratedGuardDriver.Reification current state locations requests known :=
  fun _ _ _ _ _ _ field => field = .free

private abbrev reifies := reifyFamily profiles

private def plans : SignatureOutputGuardAssembly.Plans earlier scopes readings requestsAt checkedAt reifies :=
  fun index => by
    cases index <;> exact .omitted (.retained ⟨.free, rfl, fun _ same => same⟩ (.omitted .done))

private theorem actual_methods_read :
    readMethods current state locations requests profiles fullReader = some chosenMethod := by
  let read := readMethods current state locations requests profiles fullReader
  have present : read.isSome := (SignatureOutputGeneratedGuardDriver.readMethods_iff _ _ _ _ _ _).mpr
    fun point => Option.isSome_of_eq_some (chosen_method_replays point)
  let chosen := read.get present
  have found : read = some chosen := (Option.some_get present).symm
  exact found.trans (congrArg some (funext fun point =>
    Option.some.inj ((SignatureOutputGeneratedGuardDriver.readMethods_exact _ _ _ _ _ _ found point).symm.trans
      (chosen_method_replays point))))

private def preparedGuards : PreparedWithMethod current state locations requests profiles fullReader reifies :=
  ⟨plans, SignatureOutputGuardAssembly.inferPlans_replay _ _ _ _ _ _ plans, chosenMethod, actual_methods_read⟩

private def namedPlans : SignatureOutputGuardAssembly.NamedPlans earlier scopes readings requestsAt checkedAt reifies plans :=
  fun address => by
    cases address with
    | inl index =>
      cases index <;> exact ⟨.extend .empty (fun _ => none), .extend .empty (fun _ => .absent)⟩
    | inr parent =>
      have actual := only_refl_parent parent
      subst parent
      exact ⟨.extend .empty (fun _ => none), .extend .empty (fun _ => .absent)⟩

private abbrev symbolicMethods := fun point : BetaSites sites => fullReader.symbolic point (chosenMethod point)
private abbrev childOp := Allocated.appendedOp (Token := Unit) expanded earlier.compiled.headers (.inl true)
private abbrev parentOp := Allocated.appendedOp (Token := Unit) expanded earlier.compiled.headers (.inl false)
private abbrev parentSlot : (header.signature.head parentOp).inputs.scope.Variable := Sum.inr PUnit.unit

private def childArguments (slot : (header.signature.head childOp).inputs.scope.Variable) :
    Signature.Code header.signature (header.signature.head parentOp).inputs.scope
      ((header.signature.head childOp).inputs.scope.sort slot)
      ((header.signature.head childOp).inputs.scope.cube slot) := by
  rcases slot with absent | marker
  · exact absent.elim
  · cases marker
    exact .var parentSlot

theorem refl_parent_has_higher_degree :
    (sites true).degree = 0 ∧ (pairs betaIndex).degree = 1 ∧ (sites false).degree = 2 :=
  ⟨rfl, rfl, rfl⟩

/-- The checked upper guard is the cubical weakening of the call
    at the selected argument position. -/
theorem compiled_refl_guard_uses_j :
    (symbolicMethods betaIndex).code = .restrict CubeSub.weaken (.apply childOp childArguments) := by
  change locatedMethod.body.code = _
  rw [located_refl_emits_actual_j]
  change Signature.Code.restrict CubeSub.weaken (Signature.Code.apply childOp
    (fun slot => (childPacket.arguments slot).body.code)) = _
  apply congrArg (Signature.Code.restrict CubeSub.weaken)
  apply congrArg (Signature.Code.apply childOp)
  funext slot
  rcases slot with absent | marker
  · exact absent.elim
  · cases marker
    rfl

private abbrev expandedPlans :=
  SignatureOutputGuardAssembly.expandedPlans earlier scopes readings requestsAt checkedAt reifies plans

private abbrev rawDomains := SignatureAppendedDomainAssembly.rawDomains earlier expanded expandedPlans

private abbrev domainsRead :=
  SignatureOutputGuardAssembly.domainsRead earlier scopes readings requestsAt checkedAt reifies plans symbolicMethods namedPlans

private abbrev joinedScope :=
  SignatureOutputGuardAssembly.joinedScope earlier scopes readings requestsAt checkedAt reifies plans symbolicMethods namedPlans

private theorem child_no_guards : (joinedScope.domains.context childOp).Guard → False := by
  intro guard
  have actual := SignatureAppendedComputationGuards.fresh_context earlier expanded pairs spelling symbolicMethods rawDomains domainsRead
    (Allocated.op expanded (.inl true))
  have transported := actual ▸ guard
  change (Signature.Context.extend (sig := header.signature) .empty (fun _ : PUnit => none)).Guard at transported
  rcases transported with missing | missing
  · exact missing.elim
  · cases missing.property

private theorem pointwise : preparedGuards.OriginalPrefixes namedPlans := by
  intro index
  cases index <;> exact ⟨⟨none, .absent⟩, (by intro impossible; cases impossible), rfl⟩

private theorem upper_licensed : preparedGuards.UpperLicenses namedPlans := by
  intro point
  have actual := only_refl_parent point
  subst point
  change (symbolicMethods betaIndex).code.Licensed joinedScope.domains chain _
  rw [compiled_refl_guard_uses_j]
  refine .restrict CubeSub.weaken (.apply childOp childArguments ?_ (fun guard => (child_no_guards guard).elim))
  intro slot
  rcases slot with absent | marker
  · exact absent.elim
  · cases marker
    exact .var parentSlot

private theorem licenses :
    SignatureOutputGuardAssembly.Licenses earlier scopes readings requestsAt checkedAt reifies plans symbolicMethods namedPlans :=
  ⟨SignatureOutputGuardAssembly.prefixes_of_original earlier scopes readings requestsAt checkedAt
     reifies plans symbolicMethods namedPlans pointwise, upper_licensed⟩

private abbrev evidence :=
  SignatureOutputGuardAssembly.admission earlier scopes readings requestsAt checkedAt reifies plans symbolicMethods namedPlans licenses

private abbrev runtime :=
  SignatureOutputGeneratedGuardDriver.expandedRuntime current state locations requests profiles provided

private def companion : CompanionWithOutput parentBeta :=
  Classical.choice (CompanionWithOutput.available parentBeta (fun _ => rfl) (fun _ => rfl))

private def installed : SignatureOutputComputationAppend.Installed runtime preparedGuards.additions :=
  ⟨evidence, fun address => by
    cases address with
    | inl index =>
      cases index
      · exact parentReading
      · exact childReading
    | inr index =>
      have exactIndex := only_refl_parent index
      subst index
      exact companion.reading⟩

private def accepted :
    SignatureOutputLocatedMethodDriver.Accepted current state locations requests provided stagePrinting rfl
      reifyFamily representations :=
  ⟨_, (Option.some_get declaration_accepted).symm, profiles, recovered_profiles, preparedGuards, installed⟩

theorem written_refl_j_compiles :
    SignatureOutputLocatedMethodDriver.compileWithLocatedMethods current state locations requests provided stagePrinting
      rfl reifyFamily representations = some accepted :=
  SignatureOutputLocatedMethodDriver.compileWithLocatedMethods_replay _ _ _ _ _ _ _ _ _ accepted

private abbrev parentAddress : CompanionAddresses sites := .inl false
private abbrev childAddress : CompanionAddresses sites := .inl true
private abbrev companionAddress : CompanionAddresses sites := .inr betaIndex

private abbrev compiled := installed.step.next.compiled
private abbrev modelSeed := installed.seed rows
private abbrev modelRows := installed.freeRows rows
private abbrev modelCarrier := (compiled.Free modelSeed).carrier ()
private abbrev modelUnit := (installed.unit rows).component ()
private abbrev betaRow := installed.generatedRow rows parentAddress PUnit.unit
private abbrev childRow := installed.generatedRow rows childAddress PUnit.unit

private theorem parent_meaning :
    runtime.interpretation parentAddress parentReading = (inferred false).interpretation := by
  rfl

private theorem companion_meaning :
    runtime.interpretation companionAddress companion.reading =
      companion.companionInterpretation (inferred false).interpretation := by
  rfl

/-- The lower face remains the generated reflexive companion of the
    outer computation, using its actual written J method. -/
theorem refl_lower_is_companion :
    modelCarrier.restrict (installed.observedOutput rows parentAddress PUnit.unit) (CubeSub.close false) =
      installed.observedOutput rows companionAddress PUnit.unit := by
  have faces := installed.observedOutput_beta_faces rows parentAddress PUnit.unit parentBeta rfl companion
  have replay := installed.observedOutput_exact rows companionAddress PUnit.unit
  change installed.observedOutput rows companionAddress PUnit.unit =
    modelUnit.apply (companion.reading.evaluate (runtime.interpretation companionAddress companion.reading)
      PUnit.unit) at replay
  have lower := replay.trans (congrArg (fun meaning => modelUnit.apply (companion.reading.evaluate meaning PUnit.unit))
    companion_meaning)
  have first := faces.1
  change modelCarrier.restrict (installed.observedOutput rows parentAddress PUnit.unit) (CubeSub.close false) =
    modelUnit.apply (companion.reading.evaluate (companion.companionInterpretation
      (runtime.interpretation parentAddress parentReading)) PUnit.unit) at first
  exact (first.trans (congrArg (fun meaning => modelUnit.apply
    (companion.reading.evaluate (companion.companionInterpretation meaning) PUnit.unit))
    parent_meaning)).trans lower.symm

private abbrev signedPath : compiled.scope.direct.Cell :=
  SignatureAppendedComputationGuards.freshName earlier expanded pairs spelling symbolicMethods
    rawDomains domainsRead betaIndex

private theorem signed_subject : compiled.written.cell signedPath = parentOp :=
  SignatureAppendedComputationGuards.fresh_subject earlier expanded pairs spelling symbolicMethods
    rawDomains domainsRead betaIndex

private theorem signed_degree : compiled.written.dimension signedPath = 1 :=
  SignatureAppendedComputationGuards.fresh_dimension earlier expanded pairs spelling symbolicMethods
    rawDomains domainsRead betaIndex

private theorem signed_upper : HEq ((compiled.written.identity signedPath).endpoint true) (symbolicMethods betaIndex).code := by
  have compare :
      ∀ {first next : (d : Nat) × DeclarativeRaw.Named.Cell Nat header.names d},
        first = next → ∀ (start : first.2.Checked) (finish : next.2.Checked),
          HEq start finish → HEq (start.ends true).code (finish.ends true).code := by
    rintro _ _ rfl start finish same
    obtain rfl := eq_of_heq same
    rfl
  exact compare
    (SignatureAppendedComputationGuards.fresh_named_cell earlier expanded pairs spelling symbolicMethods
      rawDomains domainsRead betaIndex)
    (compiled.scope.cells signedPath)
    (SignatureAppendedComputationGuards.checkedCell earlier expanded (pairs betaIndex) (spelling betaIndex)
      (symbolicMethods betaIndex))
    (SignatureAppendedComputationGuards.fresh_cell_exact earlier expanded pairs spelling symbolicMethods
      rawDomains domainsRead betaIndex)

private theorem observed_tuple (index : Bool) :
    (inferred index).operandTuple (observed_inputs index) (Sum.inr PUnit.unit) = (7 : Nat) := by
  let slot : (inferred index).site.parameters.inputs.scope.Variable := Sum.inr PUnit.unit
  let selected := (inferred index).inputOrigin slot
  have reading : locals[1]? = some selected.value := selected.found
  have readValue : selected.value = .core retainedMethod := (Option.some.inj reading).symm
  have erased := selected.read
  rw [readValue] at erased
  have same : selected.core = retainedMethod := (Option.some.inj erased).symm
  have host := ((inferred index).operand_exact (observed_inputs index) slot).2.2
  change readOperand context (d := 0) selected.core = _ at host
  rw [same] at host
  exact Option.some.inj (host.symm.trans reads_seven)

private abbrev childSlot : (header.signature.head childOp).inputs.scope.Variable := Sum.inr PUnit.unit

private theorem checked_reflexive_upper {op : header.signature.Operation} {dimension : Nat}
    (path : Signature.IdentityConstructor header.signature op dimension)
    (subject : op = parentOp) (degree : dimension = 1)
    (upper : HEq (path.endpoint true) (symbolicMethods betaIndex).code)
    (licensed : let actual : modelRows.Row op := subject.symm ▸ betaRow
      DemandTerm.Eval modelRows (fun slot => modelRows.input actual slot) ((path.endpoint true).lower chain)
        (((compiled.Free modelSeed).carrier _).restrict (modelRows.output actual) (path.face true))) :
    modelCarrier.restrict (installed.observedOutput rows parentAddress PUnit.unit) (CubeSub.close true) =
      modelCarrier.restrict (installed.observedOutput rows childAddress PUnit.unit) CubeSub.weaken := by
  subst op
  subst dimension
  let valuation := fun slot => modelRows.input betaRow slot
  change DemandTerm.Eval modelRows valuation ((path.endpoint true).lower chain)
    (modelCarrier.restrict (installed.observedOutput rows parentAddress PUnit.unit) (CubeSub.close true)) at licensed
  rw (config := { transparency := .default }) [eq_of_heq upper, compiled_refl_guard_uses_j] at licensed
  have childInput : modelRows.input childRow childSlot = modelUnit.apply (7 : Nat) :=
    ((installed.generated_exact rows childAddress PUnit.unit).1 childSlot).trans
      (congrArg modelUnit.apply (observed_tuple true))
  have parentInput : valuation parentSlot = modelUnit.apply (7 : Nat) :=
    ((installed.generated_exact rows parentAddress PUnit.unit).1 parentSlot).trans
      (congrArg modelUnit.apply (observed_tuple false))
  have evaluatesChild :
      DemandTerm.Eval modelRows valuation ((Signature.Code.apply childOp childArguments).lower chain)
        (modelRows.output childRow) :=
    DemandTerm.Eval.call (records := modelRows) (op := childOp) _ childRow (fun slot => by
      rcases slot with absent | marker
      · exact absent.elim
      · cases marker
        exact (parentInput.trans childInput.symm) ▸ DemandTerm.Eval.var (records := modelRows) (env := valuation) parentSlot)
  exact TargetEvaluation.unique modelRows valuation (compiled.free_full modelSeed).functional _ licensed
    (.restrict CubeSub.weaken evaluatesChild)

/-- The signed upper end is the degeneracy of the selected inner J row. -/
theorem refl_upper_is_child_weakening :
    modelCarrier.restrict (installed.observedOutput rows parentAddress PUnit.unit) (CubeSub.close true) =
      modelCarrier.restrict (installed.observedOutput rows childAddress PUnit.unit) CubeSub.weaken := by
  apply checked_reflexive_upper (compiled.written.identity signedPath) signed_subject signed_degree signed_upper
  exact (compiled.original_endpoint modelRows (compiled.free_is_source_model modelSeed) signedPath true
    (signed_subject.symm ▸ betaRow)).2

theorem both_reflexive_faces_are_child (side : Bool) :
    modelCarrier.restrict
      (modelCarrier.restrict (installed.observedOutput rows parentAddress PUnit.unit) (CubeSub.close true))
      (CubeSub.close side) = installed.observedOutput rows childAddress PUnit.unit := by
  exact (congrArg (fun line => modelCarrier.restrict line (CubeSub.close side)) refl_upper_is_child_weakening).trans
    (restrict_weaken_close modelCarrier (installed.observedOutput rows childAddress PUnit.unit) side)

end
end NatCubical.Glue.Sections.SignatureReflJMethodExample
