import CubicalSignatureComputationScopes
import CubicalSignatureRecursiveIndexedResults
import CubicalPresheafNatElimination
import CubicalSignatureRepresentableSeedCubes

namespace NatCubical.Glue.Sections.SignatureNestedIndexedResultsExample

open PrincipalMatching PrincipalMatching.DecodedConstructors
open SignatureIdentityCompiler (Context)
open SignatureSurface (Synthesized Term)
open SignatureUnifiedSurface (InfinitaryEnvironment ResultName)
open SignatureLexicalTypeClosure (Value)
open SignatureCompleteTerms (Raw Supplier)
open SignatureNestedInfinitary (Resolved NodeCertificate certificate_iff checkedInput)
open SignatureCompleteSignature (termAdapter)
open InfinitaryOperands (Inputs Slot SlotValue)
open LedgerIteration
open BoundSides (CubeSub)
open SignatureConstructorObservation (Chart IndexedChart indexedOutput withIndexedOperands read_indexed_result)
open SignatureInfinitaryIndexedResults
  (selectedChart indexedName OutputReader children callWithOutput call_eq_bind)
open SignatureFiniteIndexedResults (ResultArrow)

noncomputable section

private inductive NodeSort where
  | fibre
  | base

private inductive Arrow : NodeSort → NodeSort → Type where
  | id (sort : NodeSort) : Arrow sort sort
  | index : Arrow .fibre .base

private def thenArrow : {i j k : NodeSort} → Arrow i j → Arrow j k → Arrow i k
  | _, _, _, .id _, next => next
  | _, _, _, .index, .id _ => .index

private def sorts : SortCategory where
  Obj := NodeSort
  Hom := Arrow
  id := Arrow.id
  thenDo := thenArrow
  id_then _ := rfl
  then_id first := by cases first <;> rfl
  assoc first next last := by cases first <;> cases next <;> cases last <;> rfl

/-- The result's fibre varies with its index, with n+2 possible values. -/
private def indexedFamily := PresheafNat.discreteMotive (fun n => Fin (n+2))

private def carrier : NodeSort → Presheaf
  | .fibre => indexedFamily.family.total
  | .base => PresheafNat.naturals

private def diagram : Diagram sorts where
  carrier := carrier
  arrow
    | .id _ => Map.identityMap _
    | .index => indexedFamily.family.projection
  identity _ := rfl
  compose first next _ := by cases first <;> cases next <;> rfl

private def chain : DiagramChain DirectedStages.natural sorts where
  stage _ := diagram
  advance _ := ⟨fun _ => Map.identityMap _, fun _ _ => rfl⟩
  identity _ := rfl
  compose _ _ _ := rfl

private def inputSort (slot : Nat) : NodeSort := if slot = 0 then .fibre else .base

private def signature : InterleavedSignature sorts where
  Constructor := Bool
  declare
    | false => .smallProduct Nat (fun _ => NodeSort.base) (fun _ => 1) (.result NodeSort.fibre 1)
    | true => .smallProduct Nat inputSort (fun _ => 1) (.result NodeSort.base 1)

private abbrev makeOp : signature.lower.Operation := ⟨false, PUnit.unit⟩
private abbrev consumeOp : signature.lower.Operation := ⟨true, PUnit.unit⟩

private def headNumber : Bool → Nat
  | false => 0
  | true => 1

private def registry : HeadResolution.Registry signature where
  constructors :=
    { read := fun head => if head = 0 then some false else if head = 1 then some true else none
      denotes := fun head name => head = headNumber name
      exact_read := by
        intro head name
        change ((if head = 0 then some false else if head = 1 then some true else none) : Option Bool) =
          some name ↔ head = headNumber name
        cases name <;> by_cases zero : head = 0 <;> by_cases one : head = 1 <;> simp_all [headNumber] <;>
          (first | rfl | intro impossible; cases impossible) }
  binders
    | false => .smallProduct .result
    | true => .smallProduct .result

private def domains : Signature.Domains signature.lower where
  context
    | ⟨false, _⟩ => .extend .empty (fun _ => none)
    | ⟨true, _⟩ => .extend .empty (fun _ => none)

private def makeOutput (atSlot : Nat → Nat) : indexedFamily.family.total.At 1 :=
  let n := atSlot 0 + atSlot 1
  ⟨n, ⟨atSlot 2 % (n+2), Nat.mod_lt _ (by omega)⟩⟩

private def rows : DemandInterpretation (signature.lower.profile chain) diagram where
  Row := Inputs diagram
  input row slot := row slot
  output {op} :=
    match op with
    | ⟨false,_⟩ => fun row => makeOutput (fun n => row (.inr n))
    | ⟨true,_⟩ => fun row =>
      let indexed : indexedFamily.family.total.At 1 := row (.inr 0)
      let extra : Nat := row (.inr 1)
      (indexed.1 : Nat) + indexed.2.val + extra

private theorem full : FullTarget rows (domains.templates chain) where
  functional := by
    intro op first next each
    have tuple : first = next := funext each
    subst next
    rfl
  eligible input _ := ⟨input, fun _ => rfl⟩
  reverse := by
    intro op row guard
    rcases op with ⟨branch, _⟩
    cases branch <;> rcases guard with (impossible | retained)
    · exact impossible.elim
    · cases retained.property
    · exact impossible.elim
    · cases retained.property

private abbrev lexicalContext : Context.{0} := RepresentableSeedCubes.cubeParameters.{1} 1

private def readCube : Map lexicalContext (representable 1) := ⟨ULift.down, fun _ _ => rfl⟩

private def parameter (Γ : Context.{0}) : Map Γ (representable 1) := by
  classical
  exact if same : Γ = lexicalContext then same.symm ▸ readCube
    else ⟨fun _ => Quot.mk _ (fun _ => .bottom), fun _ _ => rfl⟩

private def basePoint (d : Nat) : lexicalContext.At d := by
  classical
  exact if same : d = 1 then same.symm ▸ (⟨genericCube 1⟩ : lexicalContext.At 1) else ⟨Quot.mk _ (fun _ => .bottom)⟩

private def point (Γ : Context.{0}) (_ : sorts.Obj) (d : Nat) : Option (Γ.At d) := by
  classical
  exact if same : Γ = lexicalContext then some (same.symm ▸ basePoint d) else none

private theorem parameter_current : parameter lexicalContext = readCube := by
  unfold parameter
  rw [dite_eq_left (Eq.refl lexicalContext)]

private theorem point_current (sort : sorts.Obj) : point lexicalContext sort 1 = some ⟨genericCube 1⟩ := by
  unfold point basePoint
  rw (config := { transparency := .default }) [dite_eq_left (Eq.refl lexicalContext), dite_eq_left (Eq.refl 1)]

private def natChart : Chart PresheafNat.naturals := .member PresheafNat.natKan

private def fibreKan : Kan Cofibrations.original (SignatureInferredResultRealization.terminal indexedFamily.family.total) where
  compose box _ := box.cap
  atUpper _ _ := Unit.ext _ _
  natural _ _ _ := rfl
  full box _ active := (box.lower CubeSub.identity active).symm

private def fibreChart : Chart indexedFamily.family.total := .member fibreKan

private def literal (Γ : Context.{0}) (value : Nat) : Synthesized Γ :=
  (natChart.resultName (parameter Γ)).read value

private def identity : SignatureSurface.Host.{0} where
  lookup Γ name := some (literal Γ name)
  names Γ name value := value = literal Γ name
  lookup_exact _ _ _ := ⟨fun h => (Option.some.inj h).symm, fun h => congrArg some h.symm⟩
  converts := Eq
  decide _ _ := Classical.propDecidable _
  sound := id

private def ordinary (Γ : Context.{0}) {i : sorts.Obj} {d : Nat} (source : Synthesized Γ) :
    Option ((diagram.carrier i).At d) :=
  match i with
  | .base => (point Γ NodeSort.base d).bind fun entry => natChart.read identity entry source
  | .fibre => none

private def regular : InfinitaryEnvironment.{0,0} domains rows where
  localCompiler := ⟨identity, fun _ _ => none⟩
  host Γ := ⟨ordinary Γ, fun source value => ordinary Γ source = some value,
    fun _ _ => Iff.rfl, fun _ input _ => ⟨input, fun _ => rfl⟩⟩
  result Γ
    | ⟨false, _⟩ => fibreChart.resultName (parameter Γ)
    | ⟨true, _⟩ => natChart.resultName (parameter Γ)

private def external : SignatureExternalProducts.Host.{0} where
  core := regular.localCompiler
  domain _ _ := none
  argument _ _ _ := none
  product _ _ := none

private def selectedArrow : ResultArrow diagram NodeSort.fibre := ⟨NodeSort.base, Arrow.index, indexedFamily.kan⟩

private def expectedMake : indexedFamily.family.total.At 1 := makeOutput (fun n => n+2)

private def indexedCharts (Γ : Context.{0}) : (i : sorts.Obj) → Option (IndexedChart diagram Γ i)
  | .base => none
  | .fibre => some (indexedOutput selectedArrow.arrow selectedArrow.kan (parameter Γ) expectedMake)

private abbrev environment := withIndexedOperands regular point indexedCharts

private theorem generic :
    (parameter lexicalContext).apply (⟨genericCube 1⟩ : lexicalContext.At 1) = genericCube 1 := by
  rw [parameter_current]
  rfl

private theorem literal_reads (n : Nat) :
    (environment.host lexicalContext).read (i := NodeSort.base) (d := 1) (literal lexicalContext n) = some n := by
  apply SignatureConstructorObservation.indexed_preserves_read
  change ((point lexicalContext NodeSort.base 1).bind fun entry =>
    natChart.read identity entry (literal lexicalContext n)) = _
  rw (config := { transparency := .default }) [point_current, Option.bind_some]
  exact natChart.read_result_generic identity (fun _ => rfl) (parameter lexicalContext) ⟨genericCube 1⟩ generic n

private def makeInputs : Inputs diagram makeOp
  | .inl impossible => impossible.elim
  | .inr n => n+2

private def consumeInputs : Inputs diagram consumeOp
  | .inl impossible => impossible.elim
  | .inr 0 => expectedMake
  | .inr (n+1) => n+3

private abbrev innerResult := indexedName environment lexicalContext makeOp makeInputs selectedArrow

private theorem chart_reads :
    indexedCharts lexicalContext NodeSort.fibre =
      some (selectedChart environment lexicalContext makeOp makeInputs selectedArrow) := rfl

/-- The indexed fallback, rather than the ordinary Nat reader, returns
    the actual selected dependent member at the enclosing input. -/
theorem inner_result_reads_as_operand :
    (environment.host lexicalContext).read (i := NodeSort.fibre) (d := 1) innerResult = some (rows.output makeInputs) := by
  exact read_indexed_result regular point indexedCharts (parameter lexicalContext) (rows.output makeInputs)
    selectedArrow.arrow selectedArrow.kan ⟨genericCube 1⟩ generic chart_reads (point_current NodeSort.fibre) rfl rfl

/-- Observe the same actual indexed row along arbitrary cube substitutions,
    including both signed faces and mixed substitutions. -/
theorem indexed_inner_restrict {d : Nat} (sub : CubeSub 1 d) :
    (selectedChart environment lexicalContext makeOp makeInputs selectedArrow).readAt identity
      (lexicalContext.restrict ⟨genericCube 1⟩ sub) innerResult =
        some ((diagram.carrier NodeSort.fibre).restrict (rows.output makeInputs) sub) :=
  SignatureInfinitaryIndexedResults.read_indexed_restriction environment lexicalContext makeOp makeInputs
    selectedArrow ⟨genericCube 1⟩ generic rfl sub

private def makeSelected : Resolved registry 0 [] := ⟨makeOp, ⟨rfl, rfl⟩⟩
private def consumeSelected : Resolved registry 1 [] := ⟨consumeOp, ⟨rfl, rfl⟩⟩

private theorem make_resolves : registry.check 0 [] = some makeSelected := rfl
private theorem consume_resolves : registry.check 1 [] = some consumeSelected := rfl

private theorem resolved_unique {h : Nat} {tape : List Nat} (first next : Resolved registry h tape) : first = next := by
  apply Subtype.ext
  have firstRead := (registry.lookup_iff h tape _).mpr first.property
  have nextRead := (registry.lookup_iff h tape _).mpr next.property
  have same := congrArg signature.encode (Option.some.inj (firstRead.symm.trans nextRead))
  exact (signature.encode_decode first.val).symm.trans (same.trans (signature.encode_decode next.val))

private def makeOperands (chosen : Resolved registry 0 []) (slot : Slot chosen.val) : Raw registry :=
  let actual : Slot makeOp := cast (congrArg (fun resolved : Resolved registry 0 [] => Slot resolved.val)
    (resolved_unique chosen makeSelected)) slot
  match actual with
  | .inl impossible => impossible.elim
  | .inr n => .global (n+2)

private def makeSource : Raw registry := .call 0 [] makeOperands

private def consumeOperands (chosen : Resolved registry 1 []) (slot : Slot chosen.val) : Raw registry :=
  let actual : Slot consumeOp := cast (congrArg (fun resolved : Resolved registry 1 [] => Slot resolved.val)
    (resolved_unique chosen consumeSelected)) slot
  match actual with
  | .inl impossible => impossible.elim
  | .inr 0 => makeSource
  | .inr (n+1) => .global (n+3)

def nestedSource : Raw registry := .call 1 [] consumeOperands

private abbrev adapter := termAdapter identity external

private def supplier : Supplier registry environment Value :=
  Supplier.classical (Value := Value) registry environment

private def indices : (op : signature.lower.Operation) →
    Option (ResultArrow diagram (signature.lower.head op).sort)
  | ⟨false, _⟩ => some selectedArrow
  | ⟨true, _⟩ => none

private def output (Γ : Context.{0}) : OutputReader (rows := rows) Γ :=
  fun op row => some (SignatureRecursiveIndexedResults.indexedOrOrdinaryCore environment indices Γ op row)

private abbrev Readback := Raw registry → Option (Value lexicalContext)

private theorem valid_inputs (op : signature.lower.Operation) (values : Inputs diagram op) :
    (domains.context op).Valid rows values :=
  ((domains.context op).valid_iff_checks rows full.functional values).mpr (full.reverse values)

private theorem call_at_actual_inputs (head : Nat)
    (operands : ∀ selected : Resolved registry head [], Slot selected.val → Raw registry)
    (read : Readback) (selected : Resolved registry head [])
    (resolved : registry.check head [] = some selected) (values : Inputs diagram selected.val)
    (each : ∀ slot, checkedInput environment (children registry adapter head [] operands read selected) slot = some (values slot)) :
    callWithOutput registry environment supplier adapter [] head [] operands read full (output lexicalContext) =
      (output lexicalContext selected.val values).map adapter.reflect := by
  let tried := children registry adapter head [] operands read selected
  have typed (slot : Slot selected.val) : ∃ core, tried slot = some core ∧
      (environment.host lexicalContext).operand core (values slot) := by
    obtain ⟨core, read, atSlot⟩ := Option.bind_eq_some_iff.mp (each slot)
    exact ⟨core, read, ((environment.host lexicalContext).read_exact _ _).mp atSlot⟩
  have available : Nonempty (NodeCertificate environment tried) :=
    (certificate_iff environment full tried).mpr ⟨values, typed, valid_inputs selected.val values⟩
  let offered := supplier.node lexicalContext [] head [] selected (operands selected) tried
  have present : offered.isSome :=
    (Supplier.classical_complete (Value := Value) registry environment) _ _ _ _ _ _ tried available
  let chosen := offered.get present
  have exactInputs : chosen.inputs = values :=
    (InfinitaryOperands.Pointwise.collect_iff _ chosen.each values).mpr each
  have exactRow : (chosen.row full).val = values := funext fun slot =>
    ((chosen.row full).property slot).trans (congrFun exactInputs slot)
  rw [call_eq_bind, resolved, Option.bind_some]
  change offered.bind (fun certificate => (output lexicalContext selected.val (certificate.row full).val).map adapter.reflect) = _
  rw [← Option.some_get present, Option.bind_some, exactRow]

private theorem make_call_reads (read : Readback)
    (literalAt : ∀ n, read (.global n) = some (.core (literal lexicalContext n))) :
    callWithOutput registry environment supplier adapter [] 0 [] makeOperands read full (output lexicalContext) =
      some (.core innerResult) := by
  rw [call_at_actual_inputs 0 makeOperands read makeSelected make_resolves makeInputs]
  · rfl
  · rintro (impossible | slot)
    · exact impossible.elim
    · change ((read (.global (slot+2))).bind Value.eraseCore).bind
        ((environment.host lexicalContext).read (i := NodeSort.base) (d := 1)) = some (slot+2)
      rw [literalAt, Option.bind_some, Value.eraseCore_core, Option.bind_some]
      exact literal_reads (slot+2)

private theorem consume_operand_family (read : Readback)
    (literalAt : ∀ n, read (.global n) = some (.core (literal lexicalContext n)))
    (innerAt : read makeSource = some (.core innerResult)) (slot : Slot consumeOp) :
    checkedInput environment (children registry adapter 1 [] consumeOperands read consumeSelected) slot =
      some (consumeInputs slot) := by
  rcases slot with impossible | slot
  · exact impossible.elim
  · cases slot with
    | zero =>
      change ((read makeSource).bind Value.eraseCore).bind
        ((environment.host lexicalContext).read (i := NodeSort.fibre) (d := 1)) = some (rows.output makeInputs)
      rw [innerAt, Option.bind_some, Value.eraseCore_core, Option.bind_some]
      exact inner_result_reads_as_operand
    | succ next =>
      change ((read (.global (next+3))).bind Value.eraseCore).bind
        ((environment.host lexicalContext).read (i := NodeSort.base) (d := 1)) = some (next+3)
      rw [literalAt, Option.bind_some, Value.eraseCore_core, Option.bind_some]
      exact literal_reads (next+3)

private theorem consume_call_reads (read : Readback)
    (literalAt : ∀ n, read (.global n) = some (.core (literal lexicalContext n)))
    (innerAt : read makeSource = some (.core innerResult)) :
    callWithOutput registry environment supplier adapter [] 1 [] consumeOperands read full (output lexicalContext) =
      some (.core (literal lexicalContext (rows.output consumeInputs))) :=
  call_at_actual_inputs 1 consumeOperands read consumeSelected consume_resolves consumeInputs
    (consume_operand_family read literalAt innerAt)

theorem inner_index_and_payload :
    (rows.output makeInputs).1 = 5 ∧ (rows.output makeInputs).2.val = 4 :=
  ⟨rfl, rfl⟩

theorem outer_value : rows.output consumeInputs = (12 : Nat) := rfl

def run : Raw registry → Option (Value lexicalContext) :=
  SignatureRecursiveIndexedResults.elaborate registry environment external full supplier indices lexicalContext []

private theorem run_global (n : Nat) : run (.global n) = some (.core (literal lexicalContext n)) := rfl

private theorem run_call (head : Nat)
    (operands : ∀ chosen : Resolved registry head [], Slot chosen.val → Raw registry) :
    run (.call head [] operands) =
      callWithOutput registry environment supplier adapter [] head [] operands run full (output lexicalContext) :=
  SignatureRecursiveIndexedResults.call_eq registry environment external full supplier indices [] head [] operands

/-- The inner actual raw call returns the selected dependent member
    under exactly the same recursive evaluator as the outer call. -/
theorem inner_elaborates : run makeSource = some (.core innerResult) :=
  (run_call 0 makeOperands).trans (make_call_reads run run_global)

/-- The ordinary observation has no read at the fibre slot. -/
theorem ordinary_inner_declines :
    (regular.host lexicalContext).read (i := NodeSort.fibre) (d := 1) innerResult = none := rfl

/-- Every actual upper input is read with the required sort and cube,
    including the inner indexed member at the distinguished slot. -/
theorem nested_operand_family (slot : Slot consumeOp) :
    checkedInput environment (children registry adapter 1 [] consumeOperands run consumeSelected) slot =
      some (consumeInputs slot) :=
  consume_operand_family run run_global inner_elaborates slot

/-- The enclosing actual raw call consumes the inner result through
    the indexed operand host and evaluates the same actual row to 12. -/
theorem nested_elaborates : run nestedSource = some (.core (literal lexicalContext 12)) :=
  (run_call 1 consumeOperands).trans ((consume_call_reads run run_global inner_elaborates).trans
    (congrArg (fun n => some (Value.core (literal lexicalContext n))) outer_value))

section IndexedElimination

open SignatureIdentityCompiler (Binder MemberIdentity MotiveJudgement Expr Arguments)
open SignatureSurface
open SignatureBasedJReplay (kernelCheck kernel_check_exact kernel_reflexivity KernelResult)
open SignatureRecursiveIndexedResults (elaborate)

private abbrev valueChart := selectedChart environment lexicalContext makeOp makeInputs selectedArrow
private abbrev valueIndex := valueChart.index
private abbrev memberCode := SignatureDependentResultRealization.code valueChart.kan valueIndex
private abbrev indexedMember : MemberAt memberCode :=
  SignatureDependentResultRealization.name valueChart.kan valueIndex
    ((parameter lexicalContext).thenMap (nameMap (rows.output makeInputs))) rfl

private abbrev based := Binder.members memberCode indexedMember.term.name indexedMember.atParameter
private abbrev identityAt := MemberIdentity.reflexive memberCode indexedMember.term.name indexedMember.atParameter
private abbrev baseEquality : Term lexicalContext russellUniverse.{0} := Term.named identityAt.code

private def checkedReflexivity : MemberAt identityAt.code :=
  cast (congrArg SectionAt identityAt.code_decodes.symm)
    ⟨Term.named (MemberIdentity.refl memberCode indexedMember.term.name indexedMember.atParameter), fun _ => rfl⟩

private abbrev reflection : Synthesized lexicalContext := .member identityAt.code checkedReflexivity
private abbrev openedMotive := SignatureLargeApplication.weakenTerm based.forget baseEquality

private theorem self_member {code : Map lexicalContext russellUniverse.{0}} (term : MemberAt code) :
    identity.member term = some term :=
  (identity.member_eq_some term term).mpr ⟨rfl, rfl⟩

private theorem motive_restriction : based.refl.thenMap openedMotive.name = identityAt.code :=
  Map.equal_of_apply_eq fun entry => congrArg identityAt.code.apply (based.refl_over entry)

private theorem motive_found : ∃ prepared, Binding.motive identity based openedMotive reflection = some prepared :=
  (Binding.motive_succeeds identity based openedMotive reflection).mpr motive_restriction.symm

private def prepared := Classical.choose motive_found
private theorem prepared_reads : Binding.motive identity based openedMotive reflection = some prepared :=
  Classical.choose_spec motive_found

private abbrev checkedKernel :=
  kernelCheck identity innerResult (binder := based) rfl prepared.1 prepared.2.1 prepared.2.2 innerResult reflection

private theorem kernel_present : checkedKernel.isSome := by
  change ((identity.member (expected := memberCode) indexedMember).bind fun reached =>
    (identity.member (expected := (Binding.memberMeaning indexedMember reached).code) checkedReflexivity).bind
      fun _ => some (_ : KernelResult prepared.1)).isSome
  erw [self_member indexedMember, Option.bind_some]
  change ((identity.member (expected := identityAt.code) checkedReflexivity).bind
    fun _ => some (_ : KernelResult prepared.1)).isSome
  erw [self_member checkedReflexivity, Option.bind_some]
  rfl

private def checkedElimination : KernelResult prepared.1 := checkedKernel.get kernel_present
private theorem kernel_reads : checkedKernel = some checkedElimination := (Option.some_get kernel_present).symm

private abbrev evalAt := elaborate registry environment external full supplier indices
private abbrev rawCode : Raw registry := .memberIdentity (.localVar 0) (.localVar 0)
private abbrev rawPoint : Raw registry := .localVar 1
private abbrev rawMotive : Raw registry := .localVar 2
private abbrev rawRefl : Raw registry := .refl rawPoint

private abbrev afterInner : List (Value lexicalContext) := [.core innerResult]
private abbrev afterCode : List (Value lexicalContext) := [.core (.code baseEquality), .core innerResult]

private theorem identity_reads :
    evalAt lexicalContext afterInner rawCode = some (.core (.code baseEquality)) := by
  unfold evalAt SignatureRecursiveIndexedResults.elaborate
  rw [SignatureCompleteTerms.elaborateWithOutput]
  change ((Binding.ordinaryIdentity identity innerResult innerResult).bind (fun code => some (Value.core (Synthesized.code code)))) = _
  change (((identity.member (expected := memberCode) indexedMember).bind (fun next =>
    some (Term.named (Binding.memberMeaning indexedMember next).code))).bind
      (fun code => some (Value.core (Synthesized.code code)))) = _
  erw [self_member indexedMember, Option.bind_some]
  rfl

/-- The recursive output policy reads the motive in the genuine opened
    scope. The two binders shift the inherited code to slot two. -/
theorem indexed_opened_motive_reads :
    evalAt based.scope (adapter.extendBinder based afterCode) rawMotive =
      some (.core (.code openedMotive)) := rfl

private theorem wrapped (body : Raw registry) :
    run (.letE makeSource (.letE rawCode body)) = evalAt lexicalContext afterCode body := by
  change (run makeSource).bind (fun value => evalAt lexicalContext [value] (.letE rawCode body)) = _
  rw [inner_elaborates, Option.bind_some]
  change (evalAt lexicalContext afterInner rawCode).bind (fun value => evalAt lexicalContext [value, .core innerResult] body) = _
  rw [identity_reads, Option.bind_some]

def indexedMemberJ : Raw registry :=
  .letE makeSource (.letE rawCode (.j rawPoint rawMotive rawRefl rawPoint rawRefl))

private theorem innerJ_reads :
    evalAt lexicalContext afterCode (.j rawPoint rawMotive rawRefl rawPoint rawRefl) =
      some (.core checkedElimination.output) := by
  unfold evalAt SignatureRecursiveIndexedResults.elaborate
  rw [SignatureCompleteTerms.elaborateWithOutput]
  change (SignatureNestedInfinitary.checkJ environment innerResult
    (fun binder => (evalAt binder.scope (adapter.extendBinder binder afterCode) rawMotive).bind Value.eraseCore)
    (some reflection) (some innerResult) (some reflection)).map Value.core = _
  unfold SignatureNestedInfinitary.checkJ
  change (((Binding.motive identity based openedMotive reflection).bind fun selected =>
    Binding.eliminate identity innerResult based rfl selected.1 selected.2.1 selected.2.2 innerResult reflection)).map Value.core = _
  rw [prepared_reads, Option.bind_some, ← kernel_check_exact identity innerResult (binder := based) rfl
    prepared.1 prepared.2.1 prepared.2.2 innerResult reflection]
  change (checkedKernel.map KernelResult.output).map Value.core = _
  rw [kernel_reads]
  rfl

/-- The constructor's actual indexed result flows through the lexical
    binding, the opened based motive, and member elimination. -/
theorem indexed_member_j_elaborates : run indexedMemberJ = some (.core checkedElimination.output) :=
  (wrapped _).trans innerJ_reads

theorem indexed_member_j_reflexivity :
    checkedElimination.arguments = Arguments.reflexivity based :=
  kernel_reflexivity identity innerResult rfl prepared.1 prepared.2.1 prepared.2.2 rfl kernel_reads

def indexedMemberBeta : Raw registry :=
  .letE makeSource (.letE rawCode (.jBeta rawPoint rawMotive rawRefl))

private theorem innerBeta_reads :
    evalAt lexicalContext afterCode (.jBeta rawPoint rawMotive rawRefl) =
      some (.core (Binding.beta prepared.1 prepared.2.1 prepared.2.2)) := by
  unfold evalAt SignatureRecursiveIndexedResults.elaborate
  rw [SignatureCompleteTerms.elaborateWithOutput]
  change (SignatureNestedInfinitary.checkJBeta environment innerResult
    (fun binder => (evalAt binder.scope (adapter.extendBinder binder afterCode) rawMotive).bind Value.eraseCore)
    (some reflection)).map Value.core = _
  unfold SignatureNestedInfinitary.checkJBeta
  change (((Binding.motive identity based openedMotive reflection).bind fun selected =>
    some (Binding.beta selected.1 selected.2.1 selected.2.2))).map Value.core = _
  rw [prepared_reads, Option.bind_some]
  rfl

/-- The same indexed row, reflexivity method and opened motive
    synthesize the genuine propositional beta member. -/
theorem indexed_member_beta_elaborates :
    run indexedMemberBeta = some (.core (Binding.beta prepared.1 prepared.2.1 prepared.2.2)) :=
  (wrapped _).trans innerBeta_reads

section ScopeTracking

open SignatureComputationScopes (State followWithOutput stepWithOutput)
open SignatureGeneratedComputations (Child Position)

private abbrev configured : SignatureCompleteTerms.OutputReader environment Value := SignatureRecursiveIndexedResults.indexedOrOrdinary environment indices full adapter
private abbrev initial : State Value := ⟨lexicalContext, []⟩
private abbrev enteredFirst : State Value := initial.bind (.core innerResult)
private abbrev enteredBoth : State Value := enteredFirst.bind (.core (.code baseEquality))
private abbrev opened : State Value := enteredBoth.based adapter based

private def firstBody (body : Raw registry) :
    Position (registry := registry) (.letE makeSource (.letE rawCode body)) (.letE rawCode body) :=
  .descend .here .letBody

private def secondBody (body : Raw registry) : Position (registry := registry) (.letE makeSource (.letE rawCode body)) body :=
  .descend (firstBody body) .letBody

private abbrev jBody : Raw registry := .j rawPoint rawMotive rawRefl rawPoint rawRefl
private abbrev betaBody : Raw registry := .jBeta rawPoint rawMotive rawRefl

def indexedJMotivePosition : Position (registry := registry) indexedMemberJ rawMotive :=
  .descend (secondBody jBody) .jMotive

def indexedBetaMotivePosition : Position (registry := registry) indexedMemberBeta rawMotive :=
  .descend (secondBody betaBody) .betaMotive

private abbrev followConfigured {root node : Raw registry} (position : Position (registry := registry) root node) :=
  followWithOutput registry environment external full supplier adapter configured initial position

/-- The first lexical binding receives the actual indexed output. -/
theorem indexed_first_let_scope (body : Raw registry) :
    followConfigured (firstBody body) = some enteredFirst := by
  change (run makeSource).map initial.bind = _
  rw [inner_elaborates]
  rfl

/-- The second lexical binding reads the identity of the returned
    indexed member in the exact scope reached by the first binding. -/
theorem indexed_second_let_scope (body : Raw registry) :
    followConfigured (secondBody body) = some enteredBoth := by
  change (followConfigured (firstBody body)).bind (fun state =>
    stepWithOutput registry environment external full supplier adapter configured state (Child.letBody (value := rawCode) (body := body))) = _
  rw [indexed_first_let_scope, Option.bind_some]
  change (evalAt lexicalContext afterInner rawCode).map enteredFirst.bind = _
  rw [identity_reads]
  rfl

/-- The tracked path enters the actual based scope of the returned
    native indexed point, with both new locals and the weakened old locals. -/
theorem indexed_j_motive_scope :
    followConfigured indexedJMotivePosition = some opened := by
  change (followConfigured (secondBody jBody)).bind (fun state =>
    stepWithOutput registry environment external full supplier adapter configured state
      (Child.jMotive (point := rawPoint) (motive := rawMotive) (method := rawRefl)
        (endpoint := rawPoint) (proof := rawRefl))) = _
  rw [indexed_second_let_scope, Option.bind_some]
  rfl

theorem indexed_beta_motive_scope :
    followConfigured indexedBetaMotivePosition = some opened := by
  change (followConfigured (secondBody betaBody)).bind (fun state =>
    stepWithOutput registry environment external full supplier adapter configured state
      (Child.betaMotive (point := rawPoint) (motive := rawMotive) (method := rawRefl))) = _
  rw [indexed_second_let_scope, Option.bind_some]
  rfl

/-- The reached motive still reads the exact weakened identity code. -/
theorem indexed_tracked_motive_read :
    evalAt opened.context opened.locals rawMotive = some (.core (.code openedMotive)) :=
  indexed_opened_motive_reads

private abbrev ordinaryRead :=
  SignatureCompleteTerms.elaborate registry environment external full supplier adapter lexicalContext []

private abbrev ordinaryMake : Synthesized lexicalContext :=
  (environment.result lexicalContext makeOp).read (rows.output makeInputs)

private theorem ordinary_make_reads : ordinaryRead makeSource = some (.core ordinaryMake) := by
  refine (SignatureCompleteTerms.call_iff registry environment external full supplier adapter
    (Supplier.classical_complete (Value := Value) registry environment) 0 [] makeOperands _).mpr ?_
  refine ⟨makeSelected, make_resolves, makeInputs, ?_, valid_inputs makeOp makeInputs, makeInputs, (fun _ => rfl), rfl⟩
  rintro (empty | n)
  · exact empty.elim
  · exact ⟨.core (literal lexicalContext (n+2)), literal lexicalContext (n+2), rfl, rfl,
      ((environment.host lexicalContext).read_exact _ _).mp (literal_reads (n+2))⟩

/-- Keeping the ordinary naming policy makes the original reader put
    the ordinary whole-carrier reading in the same lexical position. -/
theorem ordinary_first_let_scope (body : Raw registry) :
    SignatureComputationScopes.follow registry environment external full supplier adapter initial (firstBody body) =
      some (initial.bind (.core ordinaryMake)) := by
  change (ordinaryRead makeSource).map initial.bind = _
  rw [ordinary_make_reads]
  rfl

private theorem no_nat_injection {extent : Nat} (f : Nat → Fin extent) (injective : Function.Injective f) : False := by
  let sampled := (List.range (extent+1)).map (fun n => (f n).val)
  have distinct : sampled.Nodup := by
    unfold sampled List.Nodup
    rw [List.pairwise_map]
    exact (List.nodup_range (n := extent+1) : (List.range (extent+1)).Pairwise (· ≠ ·)).imp
      (fun {_ _} different same => different (injective (Fin.ext same)))
  have inside : sampled ⊆ List.range extent := by
    intro value found
    obtain ⟨atSlot, _, rfl⟩ := List.mem_map.mp found
    exact List.mem_range.mpr (f atSlot).isLt
  have impossible := distinct.length_le_of_subset inside
  simp only [sampled, List.length_map, List.length_range] at impossible
  omega

private abbrev oneFibre (index : Nat) := {cube : (indexedFamily.family.total).At 1 // cube.1 = index}

private def forgetIndex {index : Nat} (cube : oneFibre index) : Fin (index + 2) :=
  cube.property ▸ cube.val.2

private theorem forget_index_injective {index : Nat} : Function.Injective (@forgetIndex index) := by
  intro left right
  obtain ⟨⟨first, a⟩, atFirst⟩ := left
  obtain ⟨⟨last, b⟩, atLast⟩ := right
  change first = index at atFirst
  change last = index at atLast
  subst first
  subst last
  intro same
  change a = b at same
  cases same
  rfl

private abbrev ordinaryCode := SignatureInferredResultRealization.code fibreKan lexicalContext

private theorem equal_of_cast {X Y : Type} (shape : X = Y) {a b : X}
    (same : cast shape a = cast shape b) : a = b := by
  cases shape
  exact same

private theorem different_codes : ordinaryCode ≠ memberCode := by
  intro same
  have families := congrArg Russell.decodeFibrant same
  change Russell.decodeFibrant ((SignatureInferredResultRealization.ambient indexedFamily.family.total fibreKan).reindex
      (ConstructorIdentityIntegration.MemberInput.terminalMap lexicalContext)).classify =
    Russell.decodeFibrant (SignatureDependentResultRealization.pullback valueChart.kan valueIndex).classify at families
  rw [Russell.decodeFibrant_classify, Russell.decodeFibrant_classify] at families
  let genericEntry : lexicalContext.At 1 := ⟨genericCube 1⟩
  let atIndex := valueIndex.apply genericEntry
  have sameFibre : indexedFamily.family.total.At 1 = oneFibre atIndex :=
    congrArg (fun family : Fibrant.{1,0} lexicalContext => family.family.fibre genericEntry) families
  let samples (n : Nat) : indexedFamily.family.total.At 1 := ⟨n, ⟨0, by omega⟩⟩
  apply no_nat_injection (fun n => forgetIndex (cast sameFibre (samples n)))
  intro first next coincides
  have forced := forget_index_injective coincides
  exact congrArg Sigma.fst (equal_of_cast sameFibre forced)

private def codeView : Synthesized lexicalContext → Option (Map lexicalContext russellUniverse.{0})
  | .member code _ => some code
  | _ => none

private theorem ordinary_output_differs : ordinaryMake ≠ innerResult := by
  intro same
  have codeEq : some ordinaryCode = some memberCode := congrArg codeView same
  exact different_codes (Option.some.inj codeEq)

/-- The two actual lexical readings select different first-let states.
    The indexed reading's single fibre cannot equal the ordinary code
    for the whole dependent carrier. -/
theorem ordinary_first_scope_differs (body : Raw registry) :
    SignatureComputationScopes.follow registry environment external full supplier adapter initial (firstBody body) ≠
      followConfigured (firstBody body) := by
  rw [ordinary_first_let_scope, indexed_first_let_scope]
  intro same
  have fields := (State.mk.inj (Option.some.inj same)).2
  have locals : [Value.core ordinaryMake] = [Value.core innerResult] := eq_of_heq fields
  exact ordinary_output_differs (Value.core.inj (List.cons.inj locals).1)

section CheckedFaces

open SignatureBasedJReplay (InputsWithOutput CheckedJWithOutput CheckedBetaWithOutput
  j_exactWithOutput jBeta_exactWithOutput)

private abbrev actualBeta := Binding.beta prepared.1 prepared.2.1 prepared.2.2

private def configuredInputs :
    InputsWithOutput registry environment external full supplier adapter configured lexicalContext afterCode rawPoint rawMotive rawRefl :=
  ⟨innerResult, rfl, based, rfl, openedMotive, rfl, reflection, rfl,
    prepared.1, prepared.2.1, prepared.2.2, prepared_reads⟩

private def configuredJ :
    CheckedJWithOutput registry environment external full supplier adapter configured
      afterCode rawPoint rawMotive rawRefl rawPoint rawRefl (.core checkedElimination.output) :=
  ⟨configuredInputs, innerResult, rfl, reflection, rfl, checkedElimination, kernel_reads, rfl⟩

private def configuredBeta :
    CheckedBetaWithOutput registry environment external full supplier adapter configured
      afterCode rawPoint rawMotive rawRefl (.core actualBeta) :=
  ⟨configuredInputs, rfl⟩

/-- The actual J and beta sources replay through the generic output-aware
    computations. The lower and upper faces are their selected
    eliminator on reflexivity and their actual checked method. -/
theorem indexed_configured_j_beta_faces :
    run indexedMemberJ = some (.core checkedElimination.output) ∧
    run indexedMemberBeta = some (.core actualBeta) ∧
    HEq (configuredBeta.line.endpoint false) checkedElimination.expression.compile.code.execute ∧
      configuredBeta.line.endpoint true = prepared.1.method := by
  refine ⟨(wrapped jBody).trans ?_, (wrapped betaBody).trans ?_, ?_⟩
  · exact (j_exactWithOutput registry environment external full supplier adapter configured).mpr ⟨configuredJ⟩
  · exact (jBeta_exactWithOutput registry environment external full supplier adapter configured).mpr ⟨configuredBeta⟩
  · exact configuredBeta.compares_checked_j configuredJ (fun _ => rfl)

end CheckedFaces

end ScopeTracking

end IndexedElimination

end
end NatCubical.Glue.Sections.SignatureNestedIndexedResultsExample
