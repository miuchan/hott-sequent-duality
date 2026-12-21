import CubicalSignatureDependentComputationGuards
import CubicalSignatureInferredDomainGuards
import CubicalSignatureGeneratedComputationGuards
import CubicalSignatureInferredParameters
import CubicalSignatureCompleteSignature

namespace NatCubical.Glue.Sections.SignatureDependentComputationExample

open BoundSides (CubeSub)
open PrincipalMatching PrincipalMatching.DecodedConstructors
open ProfileCompiler ProfileCompiler.Independent
open LedgerIteration
open SignatureIdentityCompiler SignatureSurface SignatureLexicalTypeClosure
open SignatureUnifiedSurface
open ConstructorIdentityIntegration
open SignatureNestedInfinitary (NodeCertificate Resolved)
open InfinitaryOperands (Slot Inputs)

private abbrev sorts := UnboundedProfile.sorts
private abbrev chain := UnboundedProfile.chain
private abbrev nat := PresheafNat.fibrantNat

private def legacy : InterleavedSignature sorts where
  Constructor := Unit
  declare _ := .smallProduct PUnit (fun _ => ()) (fun _ => 0) (.result () 0)

private def registry : HeadResolution.Registry legacy where
  constructors :=
    { read := fun head => if head = 2 then some () else none
      denotes := fun head _ => head = 2
      exact_read := by intro head value; cases value; simp }
  binders _ := .smallProduct .result

private def target : Diagram sorts where
  carrier _ := PresheafNat.naturals
  arrow _ := Map.identityMap _
  identity _ := rfl
  compose _ _ _ := rfl

private abbrev active (op : legacy.lower.Operation) : Slot op := Sum.inr PUnit.unit

private def domains : Signature.Domains legacy.lower where
  context _ := .extend .empty (fun _ => none)

private def model : DemandInterpretation (legacy.lower.profile chain) target where
  Row op := Inputs target op
  input row slot := row slot
  output {op} row := Nat.succ (row (active op))

private theorem full : FullTarget model (domains.templates chain) where
  functional _ _ same := congrArg Nat.succ (same (active _))
  eligible inputs _ := ⟨inputs, fun _ => rfl⟩
  reverse _ guard := by
    rcases guard with impossible | ⟨_, absent⟩
    · exact impossible.elim
    · cases absent

private noncomputable def conversions : SignatureSurface.Host.{0} where
  lookup _ _ := none
  names _ _ _ := False
  lookup_exact _ _ _ := by simp
  converts := Eq
  decide _ _ := Classical.propDecidable _
  sound := id

private def parameter (Γ : Context.{0}) : Map Γ (representable 0) where
  apply _ := Quot.mk _ Fin.elim0
  natural _ _ := Quot.sound fun i => i.elim0

private def result (Γ : Context.{0}) : ResultName Γ PresheafNat.naturals 0 :=
  .member (parameter Γ) nat ⟨fun value => ⟨(), value⟩, fun _ _ => rfl⟩

private def literal (Γ : Context.{0}) (n : Nat) : Synthesized Γ :=
  (result Γ).read n

/-- Read an actual Nat member at a closed parameter. The constructor
    computes with this value, rather than a label attached to the operand. -/
private noncomputable def readToken {Γ : Context.{0}} (value : Synthesized Γ) : Option Nat := by
  classical
  exact if found : Nonempty (Γ.At 0) then
    match value with
    | .member _ supplied =>
      match conversions.member (expected := MemberInput.typeCode nat Γ) supplied with
      | none => none
      | some actual =>
        some ((MemberInput.realized nat).value.apply (actual.term.name.apply (Classical.choice found))).2
    | _ => none
  else none

private theorem reads_literal {Γ : Context.{0}} (closed : Γ.At 0) (n : Nat) :
    readToken (literal Γ n) = some n := by
  classical
  unfold readToken
  rw [dite_eq_left (show Nonempty (Γ.At 0) from ⟨closed⟩)]
  let name := (parameter Γ).thenMap ((nameMap (context := PresheafNat.naturals) (d := 0) n).thenMap
    (⟨fun value => ⟨(), value⟩, fun _ _ => rfl⟩ : Map PresheafNat.naturals nat.family.total))
  let member : MemberAt (MemberInput.typeCode nat Γ) :=
    ⟨Term.named (MemberInput.memberTerm nat name), MemberInput.memberTerm_at nat name⟩
  have converted : conversions.member member = some member :=
    (conversions.member_eq_some member member).mpr ⟨rfl, rfl⟩
  change (match conversions.member (expected := MemberInput.typeCode nat Γ) member with
    | none => none
    | some actual => some ((MemberInput.realized nat).value.apply (actual.term.name.apply (Classical.choice ⟨closed⟩))).2) = _
  rw [converted]
  exact congrArg some (congrArg Sigma.snd (MemberInput.memberTerm_reads nat name (Classical.choice ⟨closed⟩)))

private noncomputable def localCompiler : LocalCompiler.{0} := ⟨conversions, fun _ _ => none⟩

private noncomputable def environment : InfinitaryEnvironment.{0,0} domains model where
  localCompiler := localCompiler
  host _ :=
    { read := readToken
      operand := fun value n => readToken value = some n
      read_exact := fun _ _ => Iff.rfl
      row := fun _ values _ => ⟨values, fun _ => rfl⟩ }
  result Γ _ := result Γ

private noncomputable def external : SignatureExternalProducts.Host.{0} :=
  ⟨localCompiler, fun _ _ => none, fun _ _ _ => none, fun _ _ => none⟩

private noncomputable def supplier := SignatureCompleteTerms.Supplier.classical (Value := Value) registry environment
private noncomputable def adapter := SignatureCompleteSignature.termAdapter conversions external
private noncomputable def lexical := SignatureCompleteTerms.elaborate registry environment external full supplier adapter

private def context : Context.{0} where
  At _ := PUnit
  restrict _ _ := PUnit.unit
  identity value := by cases value; rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

private def start := Term.named (MemberInput.typeCode nat context)
private noncomputable def locals : SignatureCompleteSignature.Locals context :=
  [.core (.code start), .core (literal context 7)]

private def selected : Resolved registry 2 [] := ⟨⟨(), PUnit.unit⟩, ⟨rfl, rfl⟩⟩

private def methodOperands (head : Resolved registry 2 []) (slot : Slot head.val) : SignatureCompleteTerms.Raw registry :=
  match slot with
  | .inl impossible => impossible.elim
  | .inr _ => .localVar 1

def method : SignatureCompleteTerms.Raw registry := .call 2 [] methodOperands

theorem method_checks : lexical context locals method = some (.core (literal context 8)) := by
  have pointwise (slot : Slot selected.val) :
      SignatureNestedInfinitary.checkedInput environment
        (fun slot => (lexical context locals (methodOperands selected slot)).bind Value.eraseCore) slot = some (7 : Nat) := by
    rcases slot with impossible | mark
    · exact impossible.elim
    · cases mark
      exact reads_literal (Γ := context) PUnit.unit 7
  let defined := fun slot => Option.isSome_of_eq_some (pointwise slot)
  let children : SignatureNestedInfinitary.Attempts context selected.val :=
    fun slot => (lexical context locals (methodOperands selected slot)).bind Value.eraseCore
  have allValid : ∀ values : Inputs target selected.val, (domains.context selected.val).Valid model values := by
    intro values
    exact ⟨True.intro, fun slot => False.elim (by rcases slot with ⟨_, h⟩; cases h)⟩
  let cert : NodeCertificate environment children :=
    ⟨defined, (ConstructorOperands.Kernel.generated_domain_iff domains model full _ _).mpr (allValid _)⟩
  have available := SignatureCompleteTerms.Supplier.classical_complete registry environment context locals 2 [] selected
    (methodOperands selected) children (show Nonempty (NodeCertificate environment children) from ⟨cert⟩)
  obtain ⟨found, node⟩ := Option.isSome_iff_exists.mp available
  have actual : found.inputs (active selected.val) = (7 : Nat) := by
    obtain ⟨child, resolved, interpreted⟩ := found.typed (active selected.val)
    have same : some (found.inputs (active selected.val)) = some (7 : Nat) := by
      change readToken child = some (found.inputs (active selected.val)) at interpreted
      have whole : SignatureNestedInfinitary.checkedInput environment children (active selected.val) =
          some (found.inputs (active selected.val)) :=
        Option.bind_eq_some_iff.mpr ⟨child, resolved, interpreted⟩
      exact whole.symm.trans (pointwise _)
    exact Option.some.inj same
  have returned : found.result full = literal context 8 := by
    change (result context).read (Nat.succ (found.inputs (active selected.val))) = _
    rw [actual]
    rfl
  unfold lexical method
  rw [SignatureCompleteTerms.elaborate_call, show registry.check 2 [] = some selected from rfl, Option.bind_some]
  change (supplier.node context locals 2 [] selected (methodOperands selected) children).map _ = _
  rw (config := { transparency := .default }) [node]
  exact congrArg (some ∘ Value.core) returned


private abbrev binder : Binder context := .codes start.name

private def motiveName : Term binder.scope russellUniverse.{0} :=
  ⟨binder.forget.thenMap start.name, .substitute start.expr (.named binder.forget)⟩

private theorem prepares :
    ∃ checked, Binding.motive conversions binder motiveName (literal context 8) = some checked := by
  obtain ⟨value, real⟩ : ∃ value : MemberAt start.name, literal context 8 = .member start.name value :=
    ⟨_, rfl⟩
  have same : start.name = binder.refl.thenMap motiveName.name := Map.equal_of_apply_eq (fun _ => rfl)
  obtain ⟨typed, found⟩ :=
    (conversions.member_exists (expected := binder.refl.thenMap motiveName.name) value).mpr same
  rw [real]
  unfold Binding.motive
  change ∃ checked, (conversions.member (expected := binder.refl.thenMap motiveName.name) value).bind _ = some checked
  rw [found]
  exact ⟨_, rfl⟩

def beta : SignatureCompleteTerms.Raw registry := .jBeta (.localVar 0) (.localVar 2) method

/-- The complete lexical checker gets the reflexivity method from the
    actual registered successor constructor on its checked operand. -/
theorem beta_checks :
    ∃ (motive : MotiveJudgement binder) (body : Expr motive.code) (given : Expr motive.method),
      lexical context locals beta = some (.core (Binding.beta motive body given)) := by
  obtain ⟨⟨motive, body, given⟩, read⟩ := prepares
  refine ⟨motive, body, given, ?_⟩
  change (SignatureNestedInfinitary.checkJBeta environment (.code start)
    (fun scope => (lexical scope.scope (adapter.extendBinder scope locals) (.localVar 2)).bind adapter.eraseCore)
    ((lexical context locals method).bind adapter.eraseCore)).map Value.core = _
  rw [method_checks]
  change Option.map Value.core ((Binding.motive conversions binder motiveName (literal context 8)).bind
    (fun checked => some (Binding.beta checked.1 checked.2.1 checked.2.2))) = _
  rw [read]
  rfl


open SignatureGeneratedComputations
open SignatureGeneratedComputationGuards
open SignatureGeneratedReflexiveCompanions
open SignatureInferredParameters (Labels PrefixState)
open SignatureLexicalBoundaryLowering (HeadNames)
open SignatureIntrinsicBoundaries (Symbolic Local Extension ScopeBindings Checked Compiles)
open DeclarativeRaw.Named (Names)
open AppendConstruction.AdaptiveSequential

private abbrev SiteAddress := Fin 3
private abbrev lowerPosition : SiteAddress := 0
private abbrev betaPosition : SiteAddress := 1
private abbrev constructorPosition : SiteAddress := 2

private def sortNames : Names Unit sorts.Obj where
  lookup _ := some ()
  denotes _ sort := () = sort
  exact _ _ := ⟨Option.some.inj, congrArg some⟩

private abbrev emptyPrefix : PrefixState sorts Nat := .empty
private abbrev one : PrefixState sorts Nat := emptyPrefix.extend Labels.numeric 1 ((), 0)

private def parameters : Parameters (VarLabel := Nat) sortNames (Prefix.empty sorts) :=
  .extend emptyPrefix.names (fun _ : PUnit => .literal () 0) (fun _ => ((), 0)) (fun _ => .literal rfl) (.stop one.names)

private def betaSite : Site.{0,0} (VarLabel := Nat) sortNames registry where
  source := .jBeta (.localVar 0) (.localVar 2) method
  context := context
  parameter := ⟨0, PUnit.unit⟩
  resultToken := ()
  resultSort := ()
  sortRead := rfl
  parameters := parameters

-- The two computation sites share their original member argument. The
-- third address exposes the already registered unary method constructor.
def sites (position : SiteAddress) : Site.{0,0} (VarLabel := Nat) sortNames registry :=
  { betaSite with source :=
    if position.val = 1 then betaSite.source
    else if position.val = 0 then (companionSite betaSite rfl).source
    else companion (.localVar 0) (.localVar 2) (.localVar 1) }

private def pair : Pairing sites where
  beta := betaPosition
  companion := lowerPosition
  point := .localVar 0
  motive := .localVar 2
  method := method
  source := rfl
  companionExact := rfl

private def naming : NamesAtBeta (Token := Unit) sites pair where
  names := one.names
  token
    | .inl absent => absent.elim
    | .inr _ => ⟨1, rfl⟩

private abbrev headings := Allocated.checked (Token := Unit) sites

private def printRoot (token : Nat) : SiteAddress := ⟨token % 3, Nat.mod_lt _ (by decide)⟩
private def printToken (_ : Nat) : Unit := ()
private def bodyRegistry := headings.numericRegistry printRoot printToken
private def bodyHeads := HeadNames.numeric headings printRoot printToken
private noncomputable abbrev variables' := variables sites pair naming

private def bodySelected : Resolved bodyRegistry 2 [] :=
  ⟨Allocated.op (Token := Unit) sites constructorPosition, ⟨rfl, rfl⟩⟩

private def writtenMethod : SignatureCompleteTerms.Raw bodyRegistry :=
  .call 2 [] (fun _ _ => .localVar 1)

private def alignment : BranchAlignment registry bodyRegistry 2 [] 2 [] where
  first := selected
  firstRead := rfl
  next := bodySelected
  nextRead := rfl
  profile := rfl

theorem method_embeds : Embeds method writtenMethod := by
  apply Embeds.call alignment
  intro index
  rcases index with impossible | mark
  · exact impossible.elim
  · exact .variableAt 1

private abbrev memberSlot : ((headings).signature.head (Allocated.op (Token := Unit) sites betaPosition)).inputs.scope.Variable :=
  Sum.inr PUnit.unit

private noncomputable def memberSymbol : Symbolic headings variables' () 0 :=
  let name := spelling sites pair naming memberSlot
  Symbolic.ofVariable name.val memberSlot name.property

private noncomputable def rawLocals : List (Option (Local headings variables')) :=
  [none, some ⟨(), 0, memberSymbol⟩]

private theorem bindings : ScopeBindings headings variables' rawLocals := by
  intro entry found
  simp only [rawLocals, List.mem_cons, List.not_mem_nil, or_false] at found
  rcases found with rfl | rfl
  · exact .inl rfl
  · exact .inr ⟨(spelling sites pair naming memberSlot).val, memberSlot, (spelling sites pair naming memberSlot).property, rfl⟩

private def noExtension : Extension headings variables' bodyRegistry := fun _ _ {_} {_} _ => False

private noncomputable def children (slot : Slot bodySelected.val) :
    Symbolic headings variables' ((headings.signature.head bodySelected.val).inputs.scope.sort slot)
      ((headings.signature.head bodySelected.val).inputs.scope.cube slot) :=
  match slot with
  | .inl absent => absent.elim
  | .inr _ => memberSymbol

private theorem operands_derive (slot : Slot bodySelected.val) :
    Compiles headings variables' bodyRegistry bodyHeads noExtension rawLocals (.localVar 1) (children slot) := by
  rcases slot with impossible | mark
  · exact impossible.elim
  · cases mark
    exact .localVar rfl

private noncomputable def compiledMethod : Checked headings variables' bodyRegistry bodyHeads noExtension rawLocals writtenMethod () 0 :=
  ⟨Symbolic.call bodyHeads bodySelected children, .call bodySelected rfl children operands_derive⟩

noncomputable def upper : UpperMethod sites pair naming where
  registry := bodyRegistry
  heads := bodyHeads
  extra := noExtension
  locals := rawLocals
  binds := bindings
  source := writtenMethod
  original := method_embeds
  result := compiledMethod

theorem upper_operand : (children (Sum.inr PUnit.unit)).code =
    Signature.Code.var (sig := headings.signature)
      (scope := (headings.signature.head (Allocated.op (Token := Unit) sites betaPosition)).inputs.scope)
      memberSlot :=
  rfl

theorem upper_keeps_call :
    upper.result.body.code = .apply (Allocated.op (Token := Unit) sites constructorPosition) (fun slot => (children slot).code) :=
  rfl

private def pairs (_ : Unit) : Pairing sites := pair
private def names (_ : Unit) := naming
private noncomputable def methods (_ : Unit) := upper
private def sortEq : DecidableEq sorts.Obj := inferInstanceAs (DecidableEq Unit)

noncomputable def signed := signedBody sites pairs names methods

theorem signed_accepts : (check signed chain sortNames sortEq).isSome :=
  compileSigned_success sites pairs names chain sortEq methods

noncomputable def approved := (check signed chain sortNames sortEq).get signed_accepts

theorem adaptive_replays : check signed chain sortNames sortEq = some approved :=
  (Option.some_get signed_accepts).symm


theorem lexical_companion_checks :
    (lexical context locals (sites lowerPosition).source.raw).isSome := by
  obtain ⟨motive, body, given, read⟩ := beta_checks
  obtain ⟨_, companion, exactRead⟩ :=
    companion_check_succeeds environment external full supplier adapter (fun _ => rfl) (fun _ => rfl) read
  exact Option.isSome_of_eq_some exactRead

theorem typed_upper_is_method :
    (typedCell sites pairs names methods ()).endpoint true = upper.result.body.code :=
  rfl

private def suppliedArgument : Inputs target selected.val := fun _ => (7 : Nat)

private def methodOutput : Nat := model.output (op := selected.val) suppliedArgument

private def seed : approved.Rows target where
  Row _ := PUnit
  input _ _ := (7 : Nat)
  output _ := methodOutput

private noncomputable def seededRow (op : approved.headers.signature.Operation) :
    (approved.freeRows seed).Row op :=
  (approved.unitRows seed).row (op := op) PUnit.unit

theorem guarded_model : approved.Models (approved.freeRows seed) :=
  approved.free_is_source_model seed

/-- The beta row in the actual free model has the supplied live operand
    and computes the originally selected constructor at its upper face. -/
theorem canonical_faces :
    ∃ cell : approved.scope.direct.Cell,
      HEq (approved.written.identity cell) (typedCell sites pairs names methods ()) ∧
      let generated := seededRow (approved.written.cell cell)
      (∀ slot, (approved.freeRows seed).input generated slot =
        ((approved.unit seed).component _).apply (7 : Nat)) ∧
      (approved.freeRows seed).output generated =
        ((approved.unit seed).component _).apply (8 : Nat) ∧
      ∀ side,
        let path := approved.written.identity cell
        DemandTerm.Eval (approved.freeRows seed) (fun slot => (approved.freeRows seed).input generated slot)
          ((path.endpoint side).lower chain)
          (((approved.Free seed).carrier _).restrict ((approved.freeRows seed).output generated) (path.face side)) := by
  obtain ⟨cell, found, computes⟩ := canonical_signed sites pairs names chain sortEq methods approved seed ()
  exact ⟨cell, found,
    fun slot => (approved.unitRows seed).input (op := approved.written.cell cell) PUnit.unit slot,
    (approved.unitRows seed).output (op := approved.written.cell cell) PUnit.unit,
    fun side => computes side (seededRow (approved.written.cell cell))⟩


namespace CopiedInputs

open SignatureDependentComputationGuards (Copied lower_defined_iff)

private abbrev older := emptyPrefix.extend Labels.numeric 1 ((), 0)
private abbrev newest := older.extend Labels.numeric 2 ((), 0)

private def parameters : Parameters (VarLabel := Nat) sortNames (Prefix.empty sorts) :=
  .extend emptyPrefix.names (fun _ : PUnit => .literal () 0) (fun _ => ((), 0)) (fun _ => .literal rfl)
    (.extend older.names (fun _ : PUnit => .literal () 0) (fun _ => ((), 0)) (fun _ => .literal rfl)
      (.stop newest.names))

private def writtenBeta := { betaSite with parameters := parameters }

private def sites (isBeta : Bool) : Site.{0,0} (VarLabel := Nat) sortNames registry :=
  { writtenBeta with source := if isBeta then writtenBeta.source else (companionSite writtenBeta rfl).source }

private def pair : Pairing sites :=
  ⟨true, false, .localVar 0, .localVar 2, method, rfl, rfl⟩

private abbrev headings := Allocated.checked (Token := Unit) sites
private abbrev sigma := headings.signature
private abbrev betaOp := Allocated.op (Token := Unit) sites true

private abbrev lowerOp := Allocated.op (Token := Unit) sites false
private abbrev first (operation : sigma.Operation) : Slot operation := Sum.inl (Sum.inr PUnit.unit)
private abbrev second (operation : sigma.Operation) : Slot operation := Sum.inr PUnit.unit

private def firstScope : Arity sorts := .small .empty () 0

private def equalityGuard : Signature.IndexAt sigma firstScope.scope () 0 where
  parent := ()
  indexCube := 0
  project := ()
  restrict := CubeSub.identity
  expected := Signature.Code.var (sig := sigma) (scope := firstScope.scope) (Sum.inr PUnit.unit)

private def firstContext : Signature.Context sigma firstScope := .extend .empty (fun _ => none)

private def dependentDomains : Signature.Domains sigma :=
  ⟨fun _ => .extend firstContext (fun _ => some equalityGuard)⟩

private theorem copied : Copied (Token := Unit) sites pair dependentDomains := rfl

private def Matching (op : sigma.Operation) (input : Inputs target op) : Prop :=
  input (first op) = input (second op)

private def rows : DemandInterpretation (sigma.profile chain) target where
  Row op := {input : Inputs target op // Matching op input}
  input row slot := row.val slot
  output {op} row := Nat.succ (row.val (first op))

private theorem functional : TargetEvaluation.Functional rows := by
  intro op left right same
  exact congrArg Nat.succ (same (first op))

private theorem valid_iff (op : sigma.Operation) (input : Inputs target op) :
    (dependentDomains.context op).Valid rows input ↔ Matching op input := by
  constructor
  · rintro ⟨_, fields⟩
    exact TargetEvaluation.inspect rows _ (fields ⟨PUnit.unit, rfl⟩)
  · intro matching
    refine ⟨⟨True.intro, ?_⟩, ?_⟩
    · rintro ⟨_, absent⟩
      cases absent
    · rintro ⟨⟨⟩, _⟩
      exact matching ▸ DemandTerm.Eval.var (records := rows) (env := fun slot => input (.inl slot))
        (scope := firstScope.scope) (Sum.inr PUnit.unit)

private theorem full : FullTarget rows (dependentDomains.templates chain) where
  functional := functional
  eligible {op} inputs checks :=
    ⟨⟨inputs, (valid_iff op inputs).mp (((dependentDomains.context op).valid_iff_checks rows functional inputs).mpr checks)⟩,
      fun _ => rfl⟩
  reverse {op} row :=
    ((dependentDomains.context op).valid_iff_checks rows functional row.val).mp ((valid_iff op row.val).mpr row.property)

def tuple (firstValue secondValue : Nat) : Inputs target betaOp
  | .inl (.inl absent) => absent.elim
  | .inl (.inr _) => firstValue
  | .inr _ => secondValue

/-- The lower face uses the two genuine typed constructor slots, and is
    defined exactly when the second argument agrees with the first. -/
theorem lower_defined_exact (firstValue secondValue : Nat) :
    (∃ value, DemandTerm.Eval rows (tuple firstValue secondValue)
      ((lowerCode (Token := Unit) sites pair).lower chain) value) ↔ firstValue = secondValue :=
  (lower_defined_iff sites pair dependentDomains rows copied full (tuple firstValue secondValue)).trans
    (valid_iff betaOp (tuple firstValue secondValue))

theorem equal_inputs_compute :
    ∃ value, DemandTerm.Eval rows (tuple 7 7) ((lowerCode (Token := Unit) sites pair).lower chain) value :=
  (lower_defined_exact 7 7).mpr rfl

theorem unequal_inputs_rejected :
    ¬ ∃ value, DemandTerm.Eval rows (tuple 7 8) ((lowerCode (Token := Unit) sites pair).lower chain) value := by
  rw [lower_defined_exact]
  decide


open SignatureInferredDomainGuards (Field prefixNames)
open SignatureDependentComputationGuards (DomainRead lowerBody lowerCompiled lower_compile_replay)
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Telescope)

private abbrev table := Allocated.table (Token := Unit) sites

private def expectedField : Field (J := sorts) table ((), 0) :=
  Field.fromEarlier older (Sum.inr PUnit.unit) 1 () CubeSub.identity

private def sources (op : table.RawOperation) : Domains (J := sorts) table (table.rawLayout op) :=
  .extend (.extend .empty emptyPrefix.names (fun _ => none)) older.names (fun _ => expectedField.emit)

private def earlierFit : Layout.Fits sorts (.extend .empty PUnit) firstScope := .extend .empty

private def entireFit (op : sigma.Operation) :
    Layout.Fits sorts (table.rawLayout (headings.rawOperation op)) (sigma.head op).inputs :=
  .extend earlierFit

private noncomputable def telescope (op : sigma.Operation) : Telescope Nat headings.names (sigma.head op).inputs :=
  .extend (.extend .empty ((Layout.Fits.empty (J := sorts)).bindings emptyPrefix.names) (fun _ => none))
    (earlierFit.bindings older.names) (fun _ => expectedField.named headings firstScope)

private theorem telescope_read (op : sigma.Operation) :
    (sources (headings.rawOperation op)).lower headings sortEq Assembly.classical (headings.inputFit op) = some (telescope op) := by
  have same : headings.inputFit op = entireFit op := Subsingleton.elim _ _
  rw [same]
  simp only [entireFit, sources]
  change (((DeclarativeRaw.Named.Assembly.collect Assembly.classical
    (fun _ : PUnit => some (none : Option (DeclarativeRaw.Named.IndexDecl Nat headings.names .empty () 0)))).bind
    (fun fields => some (Telescope.extend .empty _ fields))).bind _) = _
  rw [DeclarativeRaw.Named.Assembly.collect_of_exact _ Assembly.classical_complete (fun _ => none) (fun _ => rfl)]
  change (DeclarativeRaw.Named.Assembly.collect Assembly.classical (fun _ : PUnit =>
    match expectedField.emit with
    | none => some none
    | some index => (index.lower (arity := firstScope) headings sortEq () 0).map some)).bind _ = _
  rw (config := {transparency := .default}) [DeclarativeRaw.Named.Assembly.collect_of_exact _ Assembly.classical_complete
    (fun _ => expectedField.named headings firstScope) (fun _ => Field.lower_exact headings sortEq expectedField firstScope)]
  rfl

private theorem telescope_scoped (op : sigma.Operation) :
    (telescope op).Reads (dependentDomains.context op) := by
  unfold telescope dependentDomains
  refine .extend (.extend .empty (fun _ => .absent)) ?_
  intro tag
  apply Telescope.FieldRead.present _
  change DeclarativeRaw.Named.Reads (heads := headings.names) (earlierFit.bindings older.names)
    (.var 1) equalityGuard.expected
  exact DeclarativeRaw.Named.Reads.var (scope := firstScope.scope) (heads := headings.names)
    (variables := earlierFit.bindings older.names) 1 (Sum.inr PUnit.unit) rfl

private noncomputable def reading : DomainRead sites sortEq sources :=
  ⟨telescope, telescope_read, fun op => ⟨dependentDomains.context op, telescope_scoped op⟩⟩

private theorem prefix_licensed (op : sigma.Operation) :
    AdaptiveGuards.PrefixReads (C := chain) reading.decoded (reading.decoded.context op) := by
  refine ⟨⟨True.intro, ?_⟩, ?_⟩
  · rintro ⟨_, unavailable⟩
    cases unavailable
  · intro _
    change equalityGuard.expected.Licensed reading.decoded chain (AdaptiveGuards.Writer firstContext)
    exact Signature.Code.Licensed.var (scope := firstScope.scope) (Sum.inr PUnit.unit)

private def namesAtBeta : NamesAtBeta (Token := Unit) sites pair where
  names := newest.names
  token
    | .inl (.inl absent) => absent.elim
    | .inl (.inr ⟨⟩) => ⟨1, ⟨by decide, rfl⟩⟩
    | .inr _ => ⟨2, rfl⟩

private def pairs (_ : Unit) := pair
private def names (_ : Unit) := namesAtBeta
private abbrev familyCopy (_ : Unit) : Copied (Token := Unit) sites pair reading.decoded := copied

/-- The exact adaptive checker accepts the generated lower equation and
    both copies of the original dependent input telescope. -/
noncomputable def guardedCompilation :=
  lowerCompiled sites pairs names sortEq sources reading prefix_licensed familyCopy

theorem adaptive_dependent_replay :
    check (lowerBody sites pairs names sources) chain sortNames sortEq = some guardedCompilation :=
  lower_compile_replay sites pairs names sortEq sources reading prefix_licensed familyCopy

end CopiedInputs

end NatCubical.Glue.Sections.SignatureDependentComputationExample
