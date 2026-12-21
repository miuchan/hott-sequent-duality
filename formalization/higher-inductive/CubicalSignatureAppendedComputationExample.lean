import CubicalSignatureOutputLocatedMethodDriver
import CubicalSignatureOutputRetainedMethodSemantics
import CubicalSignatureOutputGeneratedGuardDriver
import CubicalSignatureOutputInheritedMethodReader
import CubicalSignatureOutputInheritedGuardLicensing
import CubicalSignatureOutputComputationAppend
import CubicalSignatureRecursiveIndexedResults
import CubicalSignatureDependentComputationExample
import CubicalSignatureAppendedComputationGuards
import CubicalSignatureOrdinalRawCompiler

namespace NatCubical.Glue.Sections.SignatureAppendedComputationExample

open PrincipalMatching PrincipalMatching.DecodedConstructors
open ProfileCompiler ProfileCompiler.Independent
open AppendConstruction.AdaptiveSequential
open AppendConstruction (newTyped newDomain NewRead)
open SignatureGeneratedComputations
open SignatureGeneratedComputationGuards
open SignatureGeneratedReflexiveCompanions
open SignatureInferredParameters (Labels PrefixState)
open SignatureIdentityCompiler SignatureLexicalTypeClosure
open SignatureNestedInfinitary (Resolved)
open ConstructorOperands (Layout)
open FiniteRawScope (WrittenLayouts)
open DeclarativeRaw.Named (Names)
open LedgerIteration
open BoundSides (CubeSub)

private abbrev sorts := UnboundedProfile.sorts
private abbrev chain := UnboundedProfile.chain

private def sortNames : Names Unit sorts.Obj where
  lookup _ := some ()
  denotes _ sort := () = sort
  exact _ _ := ⟨Option.some.inj, congrArg some⟩

private def oldNames : Names Nat (PUnit : Type) where
  lookup token := if token = 2 then some PUnit.unit else none
  denotes token _ := token = 2
  exact token root := by cases root; simp

private abbrev beforeParameters : PrefixState sorts Nat := .empty
private abbrev afterParameter : PrefixState sorts Nat := beforeParameters.extend Labels.numeric 1 ((), 0)

private def unary : Parameters (VarLabel := Nat) sortNames (Prefix.empty sorts) :=
  .extend beforeParameters.names (fun _ : PUnit => .literal () 0) (fun _ => ((), 0)) (fun _ => .literal rfl)
    (.stop afterParameter.names)

private def oldTable : Table Unit Nat Unit PUnit Nat :=
  ⟨oldNames, fun _ => unary.emit () 0⟩

private def oldBody : Independent.Body (J := sorts) oldTable where
  arguments _ := .extend .empty beforeParameters.names (fun _ => none)
  IndexLaw _ _ := PEmpty
  index name := name.elim
  Identity := PEmpty
  identity name := name.elim

private def oldLayouts : WrittenLayouts oldBody where
  roots := Layout.unit
  binders _ := .product Layout.unit .result
  indices := ⟨[], fun addressed => addressed.2.2.elim⟩
  cells := AdaptiveGuards.ArityLayout.cover Layout.empty

private def sortEq : DecidableEq sorts.Obj := inferInstanceAs (DecidableEq Unit)
private def arrowEq (i k : sorts.Obj) : DecidableEq (sorts.Hom i k) := inferInstanceAs (DecidableEq Unit)

private def oldCompilation := oldLayouts.compile chain sortNames sortEq arrowEq

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem old_accepts : oldCompilation.isSome := by decide

private def earlier : Stage (VarLabel := Nat) (Token := Unit) chain sortNames sortEq :=
  ⟨PUnit, Nat, oldTable, oldBody, oldCompilation.get old_accepts⟩

theorem old_replays : check oldBody chain sortNames sortEq = some earlier.compiled := earlier.replays

private def registryOf {signature : InterleavedSignature sorts} {registry : HeadResolution.Registry signature}
    (_ : SignatureCompleteTerms.Raw registry) := registry

private abbrev registry := registryOf SignatureDependentComputationExample.method

private def contextOf {Γ : Context.{0}} {binder : Binder Γ} (_ : MotiveJudgement binder) := Γ
private noncomputable abbrev context := contextOf (Classical.choose SignatureDependentComputationExample.beta_checks)

private abbrev Address := OrdinalRawCompiler.Position.{0} 2
private abbrev lowerAddress : Address := ULift.up 0
private abbrev betaAddress : Address := ULift.up 1

private noncomputable def betaSite : Site.{0,0} (VarLabel := Nat) sortNames registry where
  source := .jBeta (.localVar 0) (.localVar 2) SignatureDependentComputationExample.method
  context := context
  parameter := ⟨0, PUnit.unit⟩
  resultToken := ()
  resultSort := ()
  sortRead := rfl
  parameters := unary

noncomputable def sites (position : Address) := { betaSite with source :=
  if position.down.val = 1 then betaSite.source else (companionSite betaSite rfl).source }

private noncomputable def pair : Pairing sites :=
  ⟨betaAddress, lowerAddress, .localVar 0, .localVar 2, SignatureDependentComputationExample.method, rfl, rfl⟩

theorem beta_is_original : (sites betaAddress).source.raw = SignatureDependentComputationExample.beta := rfl

private noncomputable abbrev headings := Allocated.appendedHeader (Token := Unit) sites earlier.compiled.headers
private noncomputable abbrev oldOp : earlier.signature.Operation := ⟨PUnit.unit, PUnit.unit⟩
private noncomputable def retainedOp : headings.signature.Operation :=
  Table.oldTyped oldTable (Allocated.table sites) sortNames earlier.compiled.headers (Allocated.checked sites) oldOp

private def printJoined (token : Nat) : Nat ⊕ Address :=
  if token = 2 then .inl 2 else .inr (ULift.up ⟨token % 2, Nat.mod_lt _ (by decide)⟩)

private def printToken (_ : Nat) : Unit := ()
private noncomputable def joinedRegistry := headings.numericRegistry printJoined printToken

private noncomputable def selected : Resolved joinedRegistry 2 [] := ⟨retainedOp, ⟨rfl, rfl⟩⟩
private def sourceSelected : Resolved registry 2 [] := (registry.check 2 []).get rfl

private noncomputable def alignment : BranchAlignment registry joinedRegistry 2 [] 2 [] where
  first := sourceSelected
  firstRead := rfl
  next := selected
  nextRead := rfl
  profile := rfl

def oldSourceCall : SignatureCompleteTerms.Raw joinedRegistry :=
  .call 2 [] (fun _ _ => .localVar 1)

theorem old_constructor_embeds : Embeds SignatureDependentComputationExample.method oldSourceCall := by
  apply Embeds.call alignment
  intro slot
  rcases slot with absent | mark
  · exact absent.elim
  · exact .variableAt 1

/-- The actual target branch is in the old tagged namespace. -/
theorem old_tagged_lookup : headings.names.lookup (Sum.inl (2 : Nat), []) = some retainedOp := rfl


open SignatureLexicalBoundaryLowering (HeadNames)
open SignatureIntrinsicBoundaries (Symbolic)
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Telescope)

private noncomputable abbrev fresh := Allocated.table (Token := Unit) sites
private noncomputable abbrev joined := Table.append earlier.table fresh
private noncomputable abbrev freshHeads := Allocated.checked (Token := Unit) sites

private noncomputable abbrev betaOp := Allocated.appendedOp (Token := Unit) sites earlier.compiled.headers betaAddress
private noncomputable abbrev lowerOp := Allocated.appendedOp (Token := Unit) sites earlier.compiled.headers lowerAddress

private noncomputable def naming : NamesAtBeta (Token := Unit) sites pair where
  names := afterParameter.names
  token
    | .inl absent => absent.elim
    | .inr _ => ⟨1, rfl⟩

private noncomputable abbrev variables' :=
  SignatureAppendedComputationGuards.variables earlier sites pair naming

private noncomputable abbrev betaSlot : ((headings).signature.head betaOp).inputs.scope.Variable :=
  Sum.inr PUnit.unit

private noncomputable def member : Symbolic headings variables' () 0 :=
  let named := SignatureAppendedComputationGuards.variableNamed earlier sites pair naming betaSlot
  Symbolic.ofVariable named.val betaSlot named.property

private noncomputable def oldArguments (slot : (headings.signature.head retainedOp).inputs.scope.Variable) :
    Symbolic headings variables' ((headings.signature.head retainedOp).inputs.scope.sort slot)
      ((headings.signature.head retainedOp).inputs.scope.cube slot) :=
  match slot with
  | .inl absent => absent.elim
  | .inr _ => member

private noncomputable def upper : Symbolic headings variables' () 0 :=
  Symbolic.call (HeadNames.numeric headings printJoined printToken) selected oldArguments

theorem upper_is_old_call :
    upper.code = .apply retainedOp (fun slot => (oldArguments slot).code) := rfl

private noncomputable def pairs (_ : PUnit) := pair
private noncomputable def names (_ : PUnit) := naming
private noncomputable def methods (_ : PUnit) := upper
private noncomputable def domains (op : fresh.RawOperation) : Domains (J := sorts) joined (fresh.rawLayout op) :=
  .extend .empty beforeParameters.names (fun _ => none)

private noncomputable abbrev added :=
  SignatureAppendedComputationGuards.additions earlier sites pairs names methods domains

private noncomputable def request :=
  SignatureAppendedComputationGuards.request earlier sites pairs names methods domains

private noncomputable def plainContext (op : headings.signature.Operation) :
    Signature.Context headings.signature (headings.signature.head op).inputs := by
  rcases op with ⟨old | new, choice⟩
  · exact .extend .empty (fun _ => none)
  · exact .extend .empty (fun _ => none)

private noncomputable def freshFit (op : freshHeads.signature.Operation) :
    Layout.Fits sorts (fresh.rawLayout (freshHeads.rawOperation op))
      (headings.signature.head (newTyped earlier.compiled.headers freshHeads op)).inputs :=
  .extend .empty

private noncomputable def freshNamed (op : freshHeads.signature.Operation) :
    Telescope Nat headings.names (headings.signature.head (newTyped earlier.compiled.headers freshHeads op)).inputs :=
  .extend .empty ((Layout.Fits.empty (J := sorts)).bindings beforeParameters.names) (fun _ => none)

private theorem freshLowered (op : freshHeads.signature.Operation) :
    Domains.lower headings sortEq Assembly.classical ((headings).inputFit (newTyped earlier.compiled.headers freshHeads op))
      (newDomain earlier.compiled.headers freshHeads added op) = some (freshNamed op) := by
  have same : headings.inputFit (newTyped earlier.compiled.headers freshHeads op) = freshFit op :=
    Subsingleton.elim _ _
  rw [same]
  change (DeclarativeRaw.Named.Assembly.collect Assembly.classical
    (fun _ : PUnit => some (none : Option (DeclarativeRaw.Named.IndexDecl Nat headings.names .empty () 0)))).bind _ = _
  rw (config := { transparency := .default })
    [DeclarativeRaw.Named.Assembly.collect_of_exact _ Assembly.classical_complete (fun _ => none) (fun _ => rfl)]
  rfl

private noncomputable def domainRead (op : freshHeads.signature.Operation) :
    NewRead.DomainResult earlier.compiled.headers freshHeads added sortEq Assembly.classical op :=
  ⟨freshNamed op, freshLowered op, ⟨plainContext _, .extend .empty (fun _ => .absent)⟩⟩

private noncomputable abbrev rawRead :=
  SignatureAppendedComputationGuards.read earlier sites pairs names methods domains domainRead

private noncomputable abbrev whole := scopedAppend earlier freshHeads added rawRead

private theorem noChecks (op : headings.signature.Operation) : (plainContext op).Guard → False := by
  have test (op : headings.signature.Operation) : (plainContext op).Guard → False := by
    rcases op with ⟨old | new, choice⟩
    all_goals
      rintro (impossible | ⟨_, absent⟩)
      · exact impossible.elim
      · cases absent
  exact test op

private theorem prefixes (op : freshHeads.signature.Operation) :
    AdaptiveGuards.PrefixReads (C := chain) whole.scope.domains (domainRead op).checked.context := by
  refine ⟨True.intro, ?_⟩
  rintro ⟨_, impossible⟩
  cases impossible

private theorem copied (position : PUnit) :
    SignatureAppendedComputationGuards.Copied earlier sites pairs names methods domains domainRead position := rfl

private theorem retains_old_context : whole.scope.domains.context retainedOp = plainContext retainedOp :=
  original_domains_exact earlier freshHeads added rawRead oldOp

private theorem upper_licensed (position : PUnit) :
    (methods position).code.Licensed whole.scope.domains chain
      (AdaptiveGuards.Writer (whole.scope.domains.context (Allocated.appendedOp sites earlier.compiled.headers (pairs position).beta))) := by
  change upper.code.Licensed whole.scope.domains chain _
  rw [upper_is_old_call]
  refine .apply retainedOp _ ?_ ?_
  · intro slot
    rcases slot with absent | mark
    · exact absent.elim
    · cases mark
      exact Signature.Code.Licensed.var (scope := (headings.signature.head betaOp).inputs.scope) betaSlot
  · intro guard
    exact (noChecks retainedOp (retains_old_context ▸ guard)).elim

private noncomputable def acceptedEvidence :=
  SignatureAppendedComputationGuards.accepted earlier sites pairs names methods domains domainRead prefixes copied upper_licensed

noncomputable def step : Step earlier := ⟨request, acceptedEvidence⟩

theorem native_append_replays :
    Allocated.append sites earlier added = some step.next :=
  (Allocated.append_replay sites earlier added acceptedEvidence).1

theorem tagged_compiler_replays :
    check request.written chain sortNames sortEq = some step.next.compiled :=
  SignatureAppendedComputationGuards.compiled_replay earlier sites pairs names methods domains domainRead prefixes copied upper_licensed


private noncomputable abbrev sequel := step.next.compiled

private def natDiagram : Diagram sorts where
  carrier _ := PresheafNat.naturals
  arrow _ := Map.identityMap _
  identity _ := rfl
  compose _ _ _ := rfl

private def earlierSuccessors : earlier.Rows natDiagram where
  Row op := (earlier.signature.head op).inputs.scope.Env natDiagram
  input row slot := row slot
  output {_op} row := Nat.succ (row (Sum.inr PUnit.unit))

private noncomputable abbrev seed := step.seedRows earlierSuccessors
private noncomputable abbrev rows := sequel.freeRows seed
private noncomputable abbrev carrier := (sequel.Free seed).carrier ()
private noncomputable abbrev includeSeed := (sequel.unit seed).component ()

private def storedRow : seed.Row retainedOp := fun _ => (7 : Nat)
private noncomputable def retainedRow : rows.Row retainedOp :=
  (sequel.unitRows seed).row (op := retainedOp) storedRow

theorem retained_result :
    rows.output retainedRow = includeSeed.apply (8 : Nat) :=
  (sequel.unitRows seed).output (op := retainedOp) storedRow

private noncomputable def demanded :
    (headings.signature.head betaOp).inputs.scope.Env (sequel.Free seed) :=
  fun _ => includeSeed.apply (7 : Nat)

private theorem argument_admitted :
    (sequel.written.domains.context betaOp).Valid rows demanded := by
  change (whole.scope.domains.context (newTyped earlier.compiled.headers freshHeads (Allocated.op sites betaAddress))).Valid rows demanded
  rw [SignatureAppendedComputationGuards.fresh_context earlier sites pairs names methods domains domainRead]
  refine ⟨True.intro, ?_⟩
  rintro ⟨_, absent⟩
  cases absent

private noncomputable abbrev freshPath : sequel.scope.direct.Cell :=
  SignatureAppendedComputationGuards.freshName earlier sites pairs names methods domains domainRead PUnit.unit

private theorem fresh_subject_exact : sequel.written.cell freshPath = betaOp :=
  SignatureAppendedComputationGuards.fresh_subject earlier sites pairs names methods domains domainRead PUnit.unit

private theorem fresh_degree_exact : sequel.written.dimension freshPath = 0 :=
  SignatureAppendedComputationGuards.fresh_dimension earlier sites pairs names methods domains domainRead PUnit.unit

private theorem fresh_upper_exact : HEq ((sequel.written.identity freshPath).endpoint true) upper.code := by
  have compare :
      ∀ {first next : (d : Nat) × DeclarativeRaw.Named.Cell Nat headings.names d},
        first = next → ∀ (start : first.2.Checked) (finish : next.2.Checked),
          HEq start finish → HEq (start.ends true).code (finish.ends true).code := by
    rintro _ _ rfl first next same
    obtain rfl := eq_of_heq same
    rfl
  have same := compare
    (SignatureAppendedComputationGuards.fresh_named_cell earlier sites pairs names methods domains domainRead PUnit.unit)
    (whole.scope.cells freshPath)
    (SignatureAppendedComputationGuards.checkedCell earlier sites pair naming upper)
    (SignatureAppendedComputationGuards.fresh_cell_exact earlier sites pairs names methods domains domainRead PUnit.unit)
  exact same

private theorem certified_incidence {op : headings.signature.Operation} {d : Nat}
    (path : Signature.IdentityConstructor headings.signature op d)
    (actualOp : op = betaOp) (actualDegree : d = 0) (actualCode : HEq (path.endpoint true) upper.code)
    (betaRow : rows.Row betaOp) (input : ∀ slot, rows.input betaRow slot = demanded slot)
    (certified :
      let actual : rows.Row op := actualOp.symm ▸ betaRow
      DemandTerm.Eval rows (fun slot => rows.input actual slot) ((path.endpoint true).lower chain)
        (((sequel.Free seed).carrier _).restrict (rows.output actual) (path.face true))) :
    carrier.restrict (rows.output betaRow) (CubeSub.close true) = rows.output retainedRow := by
  subst op
  subst d
  change DemandTerm.Eval rows (fun slot => rows.input betaRow slot) ((path.endpoint true).lower chain)
    (carrier.restrict (rows.output betaRow) (CubeSub.close true)) at certified
  rw (config := {transparency := .default}) [eq_of_heq actualCode, upper_is_old_call] at certified
  have oldInput : rows.input retainedRow (Sum.inr PUnit.unit) = includeSeed.apply (7 : Nat) :=
    (sequel.unitRows seed).input (op := retainedOp) storedRow (Sum.inr PUnit.unit)
  have alignedInput : rows.input betaRow betaSlot = rows.input retainedRow (Sum.inr PUnit.unit) :=
    (input betaSlot).trans oldInput.symm
  exact TargetEvaluation.unique rows _ (sequel.free_full seed).functional _ certified
    (DemandTerm.Eval.call (records := rows) (op := retainedOp) _ retainedRow (fun slot => by
      rcases slot with impossible | mark
      · exact impossible.elim
      · cases mark
        exact alignedInput ▸ DemandTerm.Eval.var (records := rows)
          (env := fun slot => rows.input betaRow slot) betaSlot))

/-- The native appended free model contains a genuine beta row. Its
    upper face computes the inherited successor at the retained input. -/
theorem canonical_old_upper :
    ∃ row : rows.Row betaOp,
      (∀ slot, rows.input row slot = demanded slot) ∧
      carrier.restrict (rows.output row) (CubeSub.close true) = rows.output retainedRow := by
  obtain ⟨row, supplied⟩ := (sequel.argument_fibres rows (sequel.free_is_source_model seed) _ demanded).mp argument_admitted
  refine ⟨row, supplied, ?_⟩
  apply certified_incidence (sequel.written.identity freshPath) fresh_subject_exact fresh_degree_exact fresh_upper_exact row supplied
  dsimp only
  exact (sequel.original_endpoint rows (sequel.free_is_source_model seed) freshPath true
    (fresh_subject_exact.symm ▸ row)).2

theorem upper_is_successor_of_seven :
    ∃ row : rows.Row betaOp,
      (∀ slot, rows.input row slot = demanded slot) ∧
      carrier.restrict (rows.output row) (CubeSub.close true) = includeSeed.apply (8 : Nat) := by
  obtain ⟨row, retainedInputs, equation⟩ := canonical_old_upper
  exact ⟨row, retainedInputs, equation.trans retained_result⟩

section ConfiguredAppend

noncomputable section

open SignatureSurface
open SignatureUnifiedSurface (ResultName InfinitaryEnvironment)
open SignatureInfinitaryIndexedResults (indexedName selectedChart)
open SignatureConstructorObservation (Chart)
open SignatureFiniteIndexedResults (ResultArrow)
open SignatureCompleteTerms (Raw Supplier)
open InfinitaryOperands (Inputs Slot)

private def signatureOf {signature : InterleavedSignature sorts} {reg : HeadResolution.Registry signature}
    (_ : Raw reg) := signature

private abbrev nativeSignature := signatureOf SignatureDependentComputationExample.method

private def nativeDomains : Signature.Domains nativeSignature.lower where
  context _ := .extend .empty (fun _ => none)

private def nativeRows : DemandInterpretation (nativeSignature.lower.profile chain) natDiagram where
  Row := Inputs natDiagram
  input row slot := row slot
  output {_op} row := Nat.succ (row (.inr PUnit.unit))

private theorem nativeFull : FullTarget nativeRows (nativeDomains.templates chain) where
  functional := fun _ _ same => congrArg Nat.succ (same (.inr PUnit.unit))
  eligible values _ := ⟨values, fun _ => rfl⟩
  reverse _ guard := by
    rcases guard with absent | unsupported
    · exact absent.elim
    · cases unsupported.property

private def nativeIdentity : Host.{0} where
  lookup _ _ := none
  names _ _ _ := False
  lookup_exact _ _ _ := by simp
  converts := Eq
  decide _ _ := Classical.propDecidable _
  sound := id

private def nativeParameter (Γ : Context.{0}) : Map Γ (representable 0) where
  apply _ := Quot.mk _ Fin.elim0
  natural _ _ := Quot.sound fun i => i.elim0

private def nativeNatChart : Chart PresheafNat.naturals := .member PresheafNat.natKan

private def nativeNat (Γ : Context.{0}) (value : Nat) : Synthesized Γ :=
  (nativeNatChart.resultName (nativeParameter Γ)).read value

private def ordinaryNativeRead (Γ : Context.{0}) {d : Nat} (entry : Synthesized Γ) :
    Option (PresheafNat.naturals.At d) := by
  classical
  exact if found : Nonempty (Γ.At d) then nativeNatChart.read nativeIdentity (Classical.choice found) entry else none

private def nativeEnv : InfinitaryEnvironment.{0,0} nativeDomains nativeRows where
  localCompiler := ⟨nativeIdentity, fun _ _ => none⟩
  host Γ := ⟨ordinaryNativeRead Γ, fun entry value => ordinaryNativeRead Γ entry = some value,
    fun _ _ => Iff.rfl, fun _ values _ => ⟨values, fun _ => rfl⟩⟩
  result Γ _ := nativeNatChart.resultName (nativeParameter Γ)

private def nativeExternal : SignatureExternalProducts.Host.{0} :=
  ⟨nativeEnv.localCompiler, fun _ _ => none, fun _ _ _ => none, fun _ _ => none⟩

private abbrev nativeAdapter := SignatureCompleteSignature.termAdapter nativeIdentity nativeExternal

private def nativeSupply : Supplier registry nativeEnv Value :=
  Supplier.classical (Value := Value) registry nativeEnv

private def indexKan : Kan Cofibrations.original (Map.identityMap PresheafNat.naturals) where
  compose box _ := box.upper
  atUpper _ _ := rfl
  natural box _ sub := Box.end_restrict box.parameter sub true
  full box _ active := by
    have agrees := box.sideAt CubeSub.identity active
    change box.side.value CubeSub.identity active =
      PresheafNat.naturals.restrict box.parameter CubeSub.identity.lift at agrees
    rw [cube_lift_identity, PresheafNat.naturals.identity] at agrees
    exact congrArg (fun line => PresheafNat.naturals.restrict line (CubeSub.close true)) agrees.symm

private def indexArrow : ResultArrow natDiagram () := ⟨(), (), indexKan⟩
private def nativeIndices (op : nativeSignature.lower.Operation) :
    Option (ResultArrow natDiagram (nativeSignature.lower.head op).sort) := some indexArrow

private abbrev configuredOutput : SignatureCompleteTerms.OutputReader nativeEnv Value :=
  SignatureRecursiveIndexedResults.indexedOrOrdinary nativeEnv nativeIndices nativeFull nativeAdapter

private abbrev nativeRead := SignatureRecursiveIndexedResults.elaborate registry nativeEnv nativeExternal nativeFull nativeSupply nativeIndices
private abbrev typedRow : nativeRows.Row sourceSelected.val := fun _ => (7 : Nat)

private abbrev indexedChart := selectedChart nativeEnv context sourceSelected.val typedRow indexArrow
private abbrev indexedCode := SignatureDependentResultRealization.code indexedChart.kan indexedChart.index
private abbrev indexedMethod := indexedName nativeEnv context sourceSelected.val typedRow indexArrow
private abbrev universeCode : Term context russellUniverse.{0} := Term.named indexedCode
private abbrev atStart : Synthesized context := .code universeCode
private abbrev nativeLocals : List (Value context) := [.core atStart, .core (nativeNat context 7)]

private theorem native_read_literal (value : Nat) :
    (nativeEnv.host context).read (i := ()) (d := 0) (nativeNat context value)  = some value := by
  classical
  let point : context.At 0 := betaSite.parameter.2
  have present : Nonempty (context.At 0) := ⟨point⟩
  change ordinaryNativeRead context (nativeNat context value) = _
  unfold ordinaryNativeRead
  rw [dite_eq_left present]
  have generically :
      (nativeParameter context).apply (Classical.choice present) = genericCube 0 :=
    Quot.sound fun impossible => impossible.elim0
  exact nativeNatChart.read_result_generic nativeIdentity (fun _ => rfl) (nativeParameter context)
    (Classical.choice present) generically value


private theorem native_read_seven :
    (nativeEnv.host context).read (i := ()) (d := 0) (nativeNat context 7) = some (7 : Nat) :=
  native_read_literal 7

private theorem native_successor_reads
    (operands : ∀ selected : Resolved registry 2 [], Slot selected.val → Raw registry)
    (reads : ∀ slot : Slot sourceSelected.val, operands sourceSelected slot = .localVar 1) :
    nativeRead context nativeLocals (.call 2 [] operands) = some (.core indexedMethod) := by
  let read := nativeRead context nativeLocals
  let tried := SignatureInfinitaryIndexedResults.children registry nativeAdapter 2 [] operands read sourceSelected
  have each (slot : Slot sourceSelected.val) :
      SignatureNestedInfinitary.checkedInput nativeEnv tried slot = some (typedRow slot) := by
    rcases slot with absent | marker
    · exact absent.elim
    · cases marker
      have source := reads (Sum.inr PUnit.unit)
      exact (congrArg (fun node : Raw registry => ((read node).bind Value.eraseCore).bind
        ((nativeEnv.host context).read (i := ()) (d := 0))) source).trans native_read_seven
  have inputs : ∀ slot : Slot sourceSelected.val,
      ∃ core, tried slot = some core ∧ (nativeEnv.host context).operand core (typedRow slot) := by
    intro slot
    obtain ⟨core, seen, exactValue⟩ := Option.bind_eq_some_iff.mp (each slot)
    exact ⟨core, seen, ((nativeEnv.host context).read_exact _ _).mp exactValue⟩
  have valid : (nativeDomains.context sourceSelected.val).Valid nativeRows typedRow :=
    ((nativeDomains.context _).valid_iff_checks nativeRows nativeFull.functional typedRow).mpr (nativeFull.reverse typedRow)
  have present : Nonempty (SignatureNestedInfinitary.NodeCertificate nativeEnv tried) :=
    (SignatureNestedInfinitary.certificate_iff nativeEnv nativeFull tried).mpr ⟨typedRow, inputs, valid⟩
  let offered := nativeSupply.node context nativeLocals 2 [] sourceSelected (operands sourceSelected) tried
  have offeredAt : offered.isSome :=
    (Supplier.classical_complete (Value := Value) registry nativeEnv) _ _ _ _ _ _ tried present
  let accepted : SignatureInfinitaryIndexedResults.Checked registry nativeEnv nativeSupply nativeAdapter
      nativeLocals 2 [] operands read :=
    ⟨sourceSelected, rfl, offered.get offeredAt, (Option.some_get offeredAt).symm⟩
  have tuple : accepted.certificate.inputs = typedRow :=
    (InfinitaryOperands.Pointwise.collect_iff _ accepted.certificate.each typedRow).mpr each
  have row : accepted.row nativeFull = typedRow := funext fun slot =>
    (accepted.row_input nativeFull slot).trans (congrFun tuple slot)
  exact (SignatureRecursiveIndexedResults.call_replays registry nativeEnv nativeExternal nativeFull nativeSupply nativeIndices
    nativeLocals 2 [] operands accepted).trans (by
      change some (Value.core (indexedName nativeEnv context sourceSelected.val (accepted.row nativeFull) indexArrow)) = _
      rw [row])

theorem indexed_method_at_source :
    nativeRead context nativeLocals SignatureDependentComputationExample.method = some (.core indexedMethod) := by
  unfold SignatureDependentComputationExample.method
  apply native_successor_reads
  rintro (absent | mark)
  · exact absent.elim
  · cases mark
    rfl

private abbrev indexedBinder := Binder.codes indexedCode
private abbrev openedCode := SignatureLargeApplication.weakenTerm indexedBinder.forget universeCode

private abbrev nativeProof : Synthesized context :=
  .codePath (CodeIdentity.reflexive indexedCode)
    ⟨Term.named (CodeIdentity.refl indexedCode), fun _ => rfl⟩

private theorem native_method_type :
    indexedBinder.refl.thenMap openedCode.name = indexedCode :=
  Map.equal_of_apply_eq fun point => congrArg indexedCode.apply (indexedBinder.refl_over point)

private theorem native_prepared_exists :
    ∃ state, Binding.motive nativeIdentity indexedBinder openedCode indexedMethod = some state :=
  (Binding.motive_succeeds nativeIdentity indexedBinder openedCode indexedMethod).mpr native_method_type.symm

private def nativePrepared := Classical.choose native_prepared_exists
private theorem native_prepared_reads :
    Binding.motive nativeIdentity indexedBinder openedCode indexedMethod = some nativePrepared :=
  Classical.choose_spec native_prepared_exists

private theorem native_prepared_code : nativePrepared.1.code = openedCode.name := by
  have found := native_prepared_reads
  unfold Binding.motive at found
  obtain ⟨member, _, yielded⟩ := Option.bind_eq_some_iff.mp found
  exact (congrArg (fun value => value.1.code) (Option.some.inj yielded)).symm

private abbrev nativeKernel :=
  SignatureBasedJReplay.kernelCheck nativeIdentity atStart (binder := indexedBinder) rfl nativePrepared.1
    nativePrepared.2.1 nativePrepared.2.2 atStart nativeProof

private theorem native_kernel_available : nativeKernel.isSome := by
  obtain ⟨converted, found⟩ := (nativeIdentity.conversion_exists indexedCode indexedCode).mpr rfl
  change ((nativeIdentity.conversion indexedCode indexedCode).bind (fun _ =>
    (nativeIdentity.conversion indexedCode indexedCode).bind (fun _ =>
      some (_ : SignatureBasedJReplay.KernelResult nativePrepared.1)))).isSome
  rw [found, Option.bind_some, Option.bind_some]
  rfl

private def actualKernel := nativeKernel.get native_kernel_available
private theorem native_kernel_reads : nativeKernel = some actualKernel :=
  (Option.some_get native_kernel_available).symm

open SignatureBasedJReplay (InputsWithOutput CheckedJWithOutput CheckedBetaWithOutput)

private def configuredInputs :
    InputsWithOutput registry nativeEnv nativeExternal nativeFull nativeSupply nativeAdapter configuredOutput context nativeLocals
      (.localVar 0) (.localVar 2) SignatureDependentComputationExample.method :=
  ⟨atStart, rfl, indexedBinder, rfl, openedCode, rfl, indexedMethod,
    congrArg (fun output => output.bind Value.eraseCore) indexed_method_at_source,
    nativePrepared.1, nativePrepared.2.1, nativePrepared.2.2, native_prepared_reads⟩

private def configuredJ :
    CheckedJWithOutput registry nativeEnv nativeExternal nativeFull nativeSupply nativeAdapter configuredOutput nativeLocals
      (.localVar 0) (.localVar 2) SignatureDependentComputationExample.method (.localVar 0) (.refl (.localVar 0))
      (.core actualKernel.output) :=
  ⟨configuredInputs, atStart, rfl, nativeProof, rfl, actualKernel, native_kernel_reads, rfl⟩

private def configuredBeta :
    CheckedBetaWithOutput registry nativeEnv nativeExternal nativeFull nativeSupply nativeAdapter configuredOutput nativeLocals
      (.localVar 0) (.localVar 2) SignatureDependentComputationExample.method
      (.core (Binding.beta nativePrepared.1 nativePrepared.2.1 nativePrepared.2.2)) :=
  ⟨configuredInputs, rfl⟩

private def configuredReading (position : Address) :
    ReadingWithOutput nativeEnv nativeExternal nativeFull nativeSupply nativeAdapter configuredOutput nativeLocals (sites position).source := by
  rcases position with ⟨position⟩
  refine Fin.cases ?_ (fun next => ?_) position
  · exact .elimination configuredJ
  · have same : next = 0 := Subsingleton.elim _ _
    subst next
    exact .computation configuredBeta

private abbrev openedIndex := indexedBinder.forget.thenMap indexedChart.index
private abbrev openedDependentCode := SignatureDependentResultRealization.code indexedChart.kan openedIndex

private theorem opened_code_exact : nativePrepared.1.code = openedDependentCode :=
  native_prepared_code.trans
    (SignatureDependentResultRealization.code_base_change indexedChart.kan indexedChart.index indexedBinder.forget)

private theorem selected_target_exact (position : Address) :
    (configuredReading position).target = (Russell.decodeFibrant openedDependentCode).family.total := by
  rcases position with ⟨position⟩
  refine Fin.cases ?_ (fun next => ?_) position
  · exact congrArg (fun code => (Russell.decodeFibrant code).family.total) opened_code_exact
  · have same : next = 0 := Subsingleton.elim _ _
    subst next
    exact congrArg (fun code => (Russell.decodeFibrant code).family.total) opened_code_exact

private def interpretation (position : Address)
    (reading : ReadingWithOutput nativeEnv nativeExternal nativeFull nativeSupply nativeAdapter configuredOutput
      nativeLocals (sites position).source) : Map reading.target (natDiagram.carrier (sites position).resultSort) :=
  let target := (congrArg (fun read => read.target)
    (ReadingWithOutput.unique reading (configuredReading position))).trans (selected_target_exact position)
  cast (congrArg (fun fibre => Map fibre PresheafNat.naturals) target.symm)
    (SignatureDependentResultRealization.projection indexedChart.kan openedIndex).value

private def configuredRuntime :
    SignatureOutputComputationAppend.Runtime nativeEnv nativeExternal nativeFull nativeSupply nativeAdapter
      configuredOutput sites natDiagram where
  locals _ := nativeLocals
  Parameter _ := PUnit
  point position _ := (sites position).parameter.2
  inputs _ _ _ := (7 : Nat)
  interpretation := interpretation

private def configuredInstallation :
    SignatureOutputComputationAppend.Installed configuredRuntime added :=
  ⟨acceptedEvidence, configuredReading⟩

/-- The actual append checker and all the output-aware lexical checks
    return the installed computation rows together. -/
theorem indexed_append_checks :
    SignatureOutputComputationAppend.compile configuredRuntime added = some configuredInstallation :=
  SignatureOutputComputationAppend.compile_replay configuredRuntime added configuredInstallation

theorem indexed_append_fresh : SignatureAppendedComputationSemantics.FreshOnly
    configuredInstallation.step configuredInstallation.batch :=
  configuredInstallation.fresh

theorem indexed_append_guards :
    check request.written chain sortNames sortEq = some configuredInstallation.step.next.compiled :=
  configuredInstallation.guard_replays

/-- The computed beta row inhabits the new free model at the actually
    allocated right tag. Its ordinary source input is the retained 7. -/
theorem indexed_append_beta_row :
    configuredInstallation.batch.Realizes (configuredInstallation.freeRows earlierSuccessors)
      (configuredInstallation.unit earlierSuccessors) betaAddress PUnit.unit
      (configuredInstallation.generatedRow earlierSuccessors betaAddress PUnit.unit) :=
  configuredInstallation.generated_exact earlierSuccessors betaAddress PUnit.unit

private abbrev wholeNatCode := SignatureInferredResultRealization.code PresheafNat.natKan context

/-- At the actual site the indexed result is a singleton fibre of the
    named Nat value, while ordinary naming uses the entire Nat family. -/
theorem indexed_native_code_changes : indexedCode ≠ wholeNatCode := by
  intro same
  have families := congrArg Russell.decodeFibrant same
  change Russell.decodeFibrant (SignatureDependentResultRealization.pullback indexedChart.kan indexedChart.index).classify =
    Russell.decodeFibrant ((SignatureInferredResultRealization.ambient PresheafNat.naturals
      PresheafNat.natKan).reindex (ConstructorIdentityIntegration.MemberInput.terminalMap context)).classify at families
  rw [Russell.decodeFibrant_classify, Russell.decodeFibrant_classify] at families
  let atIndex := indexedChart.index.apply betaSite.parameter.2
  let family := { n : Nat // n = atIndex }
  have shape : family = Nat :=
    congrArg (fun fibrant : Fibrant.{1,0} context => fibrant.family.fibre betaSite.parameter.2) families
  have singleton (left right : family) : left = right :=
    Subtype.ext (left.property.trans right.property.symm)
  have impossible := congrArg (cast shape) (singleton (cast shape.symm 0) (cast shape.symm 1))
  simp at impossible

private theorem native_index_at {d : Nat} (entry : context.At d) : indexedChart.index.apply entry = (8 : Nat) := rfl

private theorem map_cast_apply {X Y : Context.{0}} (shape : X = Y) (map : Map Y PresheafNat.naturals)
    {d : Nat} (point : X.At d) :
    (cast (congrArg (fun fibre : Context.{0} => Map fibre PresheafNat.naturals) shape.symm) map).apply point =
      map.apply (cast (congrArg (fun fibre : Context.{0} => fibre.At d) shape) point) := by
  cases shape
  rfl

private theorem interpretation_reads_index (position : Address) {d : Nat}
    (point : (configuredReading position).target.At d) :
    (interpretation position (configuredReading position)).apply point = (8 : Nat) := by
  let projection := SignatureDependentResultRealization.projection indexedChart.kan openedIndex
  let domain :=
    (congrArg (fun read => read.target)
      (ReadingWithOutput.unique (configuredReading position) (configuredReading position))).trans (selected_target_exact position)
  let source := cast (congrArg (fun fibre : Context.{0} => fibre.At d) domain) point
  exact (map_cast_apply domain projection.value point).trans
    ((projection.over source).trans (native_index_at (indexedBinder.forget.apply source.1)))

private theorem evaluate_on_index {occurrence : Occurrence registry}
    (reading : ReadingWithOutput nativeEnv nativeExternal nativeFull nativeSupply nativeAdapter configuredOutput nativeLocals occurrence)
    (map : Map reading.target PresheafNat.naturals)
    (casts : ∀ {d : Nat} (entry : reading.target.At d), map.apply entry = (8 : Nat))
    (point : context.At 0) :
    reading.evaluate map point = (8 : Nat) := by
  cases reading <;> exact casts _

/-- The installed row uses the output of the configured kernel through
    its actual varying-fibre projection to the original lexical index. -/
theorem indexed_observation_is_eight (position : Address) :
    configuredInstallation.observedOutput earlierSuccessors position PUnit.unit =
      ((configuredInstallation.unit earlierSuccessors).component ()).apply (8 : Nat) := by
  have read := configuredInstallation.observedOutput_exact earlierSuccessors position PUnit.unit
  exact read.trans (congrArg ((configuredInstallation.unit earlierSuccessors).component ()).apply
    (evaluate_on_index (configuredReading position) (interpretation position (configuredReading position))
      (interpretation_reads_index position) (sites position).parameter.2))

private abbrev enlargedSeed := configuredInstallation.seed earlierSuccessors
private abbrev enlargedRows := configuredInstallation.freeRows earlierSuccessors
private abbrev enlargedCarrier := (sequel.Free enlargedSeed).carrier ()
private abbrev enlargedUnit := (configuredInstallation.unit earlierSuccessors).component ()
private abbrev actualBetaRow := configuredInstallation.generatedRow earlierSuccessors betaAddress PUnit.unit

private def retainedSeedRow : enlargedSeed.Row retainedOp :=
  (configuredInstallation.batch.original (step.seedRows earlierSuccessors)).row storedRow

private def retainedEnlargedRow : enlargedRows.Row retainedOp :=
  (sequel.unitRows enlargedSeed).row retainedSeedRow

private theorem indexed_cap {op : headings.signature.Operation} {dimension : Nat}
    (path : Signature.IdentityConstructor headings.signature op dimension)
    (subject : op = betaOp) (degree : dimension = 0)
    (cap : HEq (path.endpoint true) upper.code)
    (licensedEvaluation :
      let actual : enlargedRows.Row op := subject.symm ▸ actualBetaRow
      DemandTerm.Eval enlargedRows (fun slot => enlargedRows.input actual slot) ((path.endpoint true).lower chain)
        (((sequel.Free enlargedSeed).carrier _).restrict (enlargedRows.output actual) (path.face true))) :
    enlargedCarrier.restrict (enlargedRows.output actualBetaRow) (CubeSub.close true) =
      enlargedRows.output retainedEnlargedRow := by
  subst op
  subst dimension
  change DemandTerm.Eval enlargedRows (fun slot => enlargedRows.input actualBetaRow slot) ((path.endpoint true).lower chain)
    (enlargedCarrier.restrict (enlargedRows.output actualBetaRow) (CubeSub.close true)) at licensedEvaluation
  rw (config := { transparency := .default }) [eq_of_heq cap, upper_is_old_call] at licensedEvaluation
  have oldInput : enlargedRows.input retainedEnlargedRow (Sum.inr PUnit.unit) = enlargedUnit.apply (7 : Nat) :=
    (sequel.unitRows enlargedSeed).input (op := retainedOp) retainedSeedRow (Sum.inr PUnit.unit)
  have newInput : enlargedRows.input actualBetaRow betaSlot = enlargedUnit.apply (7 : Nat) :=
    indexed_append_beta_row.1 betaSlot
  have aligned := newInput.trans oldInput.symm
  exact TargetEvaluation.unique enlargedRows _ (sequel.free_full enlargedSeed).functional _ licensedEvaluation
    (DemandTerm.Eval.call (records := enlargedRows) (op := retainedOp) _ retainedEnlargedRow (fun slot => by
      rcases slot with absent | marker
      · exact absent.elim
      · cases marker
        exact aligned ▸ DemandTerm.Eval.var (records := enlargedRows)
          (env := fun slot => enlargedRows.input actualBetaRow slot) betaSlot))

/-- The guarded upper endpoint on the actual generated beta row is the
    exact inherited successor call at its old tagged operation. -/
theorem indexed_upper_is_retained :
    enlargedCarrier.restrict (enlargedRows.output actualBetaRow) (CubeSub.close true) =
      enlargedRows.output retainedEnlargedRow := by
  apply indexed_cap (sequel.written.identity freshPath) fresh_subject_exact fresh_degree_exact fresh_upper_exact
  dsimp only
  exact (sequel.original_endpoint enlargedRows (sequel.free_is_source_model enlargedSeed) freshPath true
    (fresh_subject_exact.symm ▸ actualBetaRow)).2

theorem indexed_upper_is_eight :
    enlargedCarrier.restrict (enlargedRows.output actualBetaRow) (CubeSub.close true) = enlargedUnit.apply (8 : Nat) :=
  indexed_upper_is_retained.trans ((sequel.unitRows enlargedSeed).output (op := retainedOp) retainedSeedRow)

private def nativeCompanion : CompanionWithOutput configuredBeta :=
  ⟨.core actualKernel.output, configuredJ, rfl,
    SignatureBasedJReplay.kernel_reflexivity nativeIdentity atStart rfl nativePrepared.1 nativePrepared.2.1
      nativePrepared.2.2 rfl native_kernel_reads⟩

private abbrev actualCompanionRow :=
  configuredInstallation.generatedRow earlierSuccessors lowerAddress PUnit.unit

/-- The lower face is the actual generated companion row, using the
    common checked kernel and the same indexed method. -/
theorem indexed_lower_is_companion :
    enlargedCarrier.restrict (enlargedRows.output actualBetaRow) (CubeSub.close false) =
      enlargedRows.output actualCompanionRow := by
  have faces := configuredInstallation.observedOutput_beta_faces earlierSuccessors betaAddress PUnit.unit
    configuredBeta rfl nativeCompanion
  exact faces.1.trans (configuredInstallation.observedOutput_exact earlierSuccessors lowerAddress PUnit.unit).symm

section GeneratedInheritedMethod

open SignatureComputationScopes (State)
open SignatureInferredParameters (Classifies Unique)
open SignatureOutputInferredSites (Request ScopedReading)

private def inheritedState : SignatureDynamicComputationSource.State chain sortNames sortEq Nat Unit :=
  ⟨earlier, natDiagram, earlierSuccessors⟩

private abbrev inheritedRegistry :=
  inheritedState.stage.compiled.headers.numericRegistry id printToken

private abbrev inheritedDomain := inheritedState.stage.written.domains

set_option maxHeartbeats 800000 in
private theorem inheritedFull :
    FullTarget inheritedState.rows (inheritedDomain.templates chain) where
  functional _ _ same := congrArg Nat.succ (same (Sum.inr PUnit.unit))
  eligible values _ := ⟨values, fun _ => rfl⟩
  reverse _ guard := by
    rcases guard with absent | unsupported
    · exact absent.elim
    · cases unsupported.property

private def ordinaryInheritedEnv : InfinitaryEnvironment.{0,0} inheritedDomain inheritedState.rows where
  localCompiler := ⟨nativeIdentity, fun _ _ => none⟩
  host Γ := ⟨ordinaryNativeRead Γ, fun entry value => ordinaryNativeRead Γ entry = some value,
    fun _ _ => Iff.rfl, fun _ values _ => ⟨values, fun _ => rfl⟩⟩
  result Γ _ := nativeNatChart.resultName (nativeParameter Γ)

private def unaryPositions : Layout (PEmpty ⊕ PUnit) where
  size := 1
  slot _ := .inr PUnit.unit
  number := Sum.elim PEmpty.elim (fun _ => 0)
  slot_number := by
    rintro (missing | named)
    · exact missing.elim
    · cases named
      rfl
  number_slot := by intro index; exact Subsingleton.elim _ _

private theorem inherited_domain_unguarded (operation : earlier.signature.Operation) :
    (inheritedDomain.context operation).Guard → False := by
  intro guard
  change (Signature.Context.extend (sig := earlier.signature) .empty (fun _ : PUnit => none)).Guard at guard
  rcases guard with absent | absent
  · exact absent.elim
  · cases absent.property

private def registeredFiniteLayouts : SignatureFiniteIndexedResults.Layouts inheritedDomain where
  positions _ := unaryPositions
  guards operation :=
    ⟨0, Fin.elim0, fun guard => (inherited_domain_unguarded operation guard).elim,
      fun guard => (inherited_domain_unguarded operation guard).elim, fun index => index.elim0⟩

private abbrev ordinaryIndices (operation : earlier.signature.Operation) :
    Option (ResultArrow natDiagram (earlier.signature.head operation).sort) := none

private def inheritedEnv : InfinitaryEnvironment.{0,0} inheritedDomain inheritedState.rows :=
  SignatureFiniteIndexedResults.withFiniteResults inheritedRegistry ordinaryInheritedEnv inheritedFull
    registeredFiniteLayouts ordinaryIndices

private def inheritedExternal : SignatureExternalProducts.Host.{0} :=
  ⟨inheritedEnv.localCompiler, fun _ _ => none, fun _ _ _ => none, fun _ _ => none⟩

private abbrev inheritedAdapter := SignatureCompleteSignature.termAdapter nativeIdentity inheritedExternal

private abbrev inheritedSupplier := Supplier.classical (Value := Value) inheritedRegistry inheritedEnv

private abbrev inheritedOutput : SignatureCompleteTerms.OutputReader inheritedEnv Value :=
  SignatureCompleteTerms.ordinaryOutput inheritedEnv inheritedFull inheritedAdapter

private abbrev inheritedRead :=
  SignatureCompleteTerms.elaborateWithOutput inheritedRegistry inheritedEnv inheritedExternal inheritedFull
    inheritedSupplier inheritedAdapter inheritedOutput

private abbrev naturalCode (Γ : Context.{0}) :=
  SignatureInferredResultRealization.code PresheafNat.natKan Γ

private abbrev inheritedCenter : Synthesized context :=
  .code (Term.named (naturalCode context))

private abbrev inheritedLocals : List (Value context) :=
  [.core inheritedCenter, .core (nativeNat context 7)]

private abbrev nativeScope : State.{0} Value := ⟨context, inheritedLocals⟩

private abbrev inheritedOperands (op : Resolved inheritedRegistry 2 []) (_ : Slot op.val) : Raw inheritedRegistry :=
  .localVar 1

private abbrev inheritedCall : Raw inheritedRegistry := .call 2 [] inheritedOperands

private def inheritedOldRow : inheritedState.rows.Row oldOp := fun _ => (7 : Nat)

private def resolvedSuccessor : Resolved inheritedRegistry 2 [] :=
  (inheritedRegistry.check 2 []).get rfl

private theorem checked_successor_from_observation (value : Nat)
    (operands : ∀ op : Resolved inheritedRegistry 2 [], Slot op.val → Raw inheritedRegistry)
    (child : ∀ slot, ((inheritedRead context inheritedLocals (operands resolvedSuccessor slot)).bind Value.eraseCore).bind
      ((inheritedEnv.host context).read (i := ()) (d := 0)) = some value) :
    inheritedRead context inheritedLocals (.call 2 [] operands) = some (.core (nativeNat context (value + 1))) := by
  let read := inheritedRead context inheritedLocals
  let rowFor : inheritedState.rows.Row oldOp := fun _ => value
  let tried := SignatureInfinitaryIndexedResults.children inheritedRegistry inheritedAdapter 2 [] operands read resolvedSuccessor
  have each (slot : Slot resolvedSuccessor.val) :
      SignatureNestedInfinitary.checkedInput inheritedEnv tried slot = some (rowFor slot) := by
    rcases slot with absent | mark
    · exact absent.elim
    · cases mark
      exact child (Sum.inr PUnit.unit)
  have inputs : ∀ slot : Slot resolvedSuccessor.val,
      ∃ core, tried slot = some core ∧ (inheritedEnv.host context).operand core (rowFor slot) := by
    intro slot
    obtain ⟨core, seen, exactValue⟩ := Option.bind_eq_some_iff.mp (each slot)
    exact ⟨core, seen, ((inheritedEnv.host context).read_exact _ _).mp exactValue⟩
  have valid : (inheritedDomain.context resolvedSuccessor.val).Valid inheritedState.rows rowFor :=
    ((inheritedDomain.context _).valid_iff_checks inheritedState.rows inheritedFull.functional rowFor).mpr
      (inheritedFull.reverse rowFor)
  have present : Nonempty (SignatureNestedInfinitary.NodeCertificate inheritedEnv tried) :=
    (SignatureNestedInfinitary.certificate_iff inheritedEnv inheritedFull tried).mpr ⟨rowFor, inputs, valid⟩
  let offered := inheritedSupplier.node context inheritedLocals 2 [] resolvedSuccessor (operands resolvedSuccessor) tried
  have offeredAt : offered.isSome :=
    (Supplier.classical_complete (Value := Value) inheritedRegistry inheritedEnv) _ _ _ _ _ _ tried present
  let accepted : SignatureInfinitaryIndexedResults.Checked inheritedRegistry inheritedEnv inheritedSupplier inheritedAdapter
      inheritedLocals 2 [] operands read :=
    ⟨resolvedSuccessor, rfl, offered.get offeredAt, (Option.some_get offeredAt).symm⟩
  have tuple : accepted.certificate.inputs = rowFor :=
    (InfinitaryOperands.Pointwise.collect_iff _ accepted.certificate.each rowFor).mpr each
  have row : accepted.row inheritedFull = rowFor := funext fun slot =>
    (accepted.row_input inheritedFull slot).trans (congrFun tuple slot)
  change read (.call 2 [] operands) = _
  have resolved := (Option.some_get (show (inheritedRegistry.check 2 []).isSome from rfl)).symm
  change (inheritedRegistry.check 2 []).bind _ = _
  rw [resolved, Option.bind_some]
  change offered.bind _ = _
  rw [(Option.some_get offeredAt).symm]
  change some (Value.core (nativeNat context (Nat.succ ((accepted.row inheritedFull) (Sum.inr PUnit.unit))))) = _
  exact congrArg (fun actual : inheritedState.rows.Row oldOp =>
    some (Value.core (nativeNat context (Nat.succ (actual (Sum.inr PUnit.unit)))))) row

private theorem checked_successor_call (value : Nat)
    (operands : ∀ op : Resolved inheritedRegistry 2 [], Slot op.val → Raw inheritedRegistry)
    (child : ∀ slot, inheritedRead context inheritedLocals (operands resolvedSuccessor slot) =
      some (.core (nativeNat context value))) :
    inheritedRead context inheritedLocals (.call 2 [] operands) = some (.core (nativeNat context (value + 1))) :=
  checked_successor_from_observation value operands fun slot =>
    (congrArg (fun result : Option (Value context) => (result.bind Value.eraseCore).bind
      ((inheritedEnv.host context).read (i := ()) (d := 0))) (child slot)).trans (native_read_literal value)

private theorem native_inherited_call_reads :
    inheritedRead context inheritedLocals inheritedCall = some (.core (nativeNat context 8)) :=
  checked_successor_call 7 inheritedOperands (fun _ => rfl)

private abbrev nestedOperands (op : Resolved inheritedRegistry 2 []) (_ : Slot op.val) : Raw inheritedRegistry :=
  inheritedCall

private abbrev nestedCall : Raw inheritedRegistry := .call 2 [] nestedOperands

theorem native_nested_call_reads :
    inheritedRead context inheritedLocals nestedCall = some (.core (nativeNat context 9)) :=
  checked_successor_call 8 nestedOperands (fun _ => native_inherited_call_reads)

private abbrev inheritedBinder := Binder.codes (naturalCode context)

private abbrev inheritedMotiveName :=
  SignatureLargeApplication.weakenTerm inheritedBinder.forget (Term.named (naturalCode context))

private theorem inherited_method_type :
    inheritedBinder.refl.thenMap inheritedMotiveName.name = naturalCode context :=
  Map.equal_of_apply_eq fun point => congrArg (naturalCode context).apply (inheritedBinder.refl_over point)

private theorem successor_motive_exists (value : Nat) :
    ∃ data, Binding.motive nativeIdentity inheritedBinder inheritedMotiveName (nativeNat context value) = some data ∧
      data.1.code = inheritedMotiveName.name := by
  have same := inherited_method_type.symm
  let methodName := SignatureInferredResultRealization.name PresheafNat.natKan
    ((nativeParameter context).thenMap (nameMap (context := PresheafNat.naturals) (d := 0) value))
  let converted : MemberAt (inheritedBinder.refl.thenMap inheritedMotiveName.name) := same ▸ methodName
  have found : nativeIdentity.member (expected := inheritedBinder.refl.thenMap inheritedMotiveName.name) methodName =
      some converted :=
    (nativeIdentity.member_eq_some methodName converted).mpr ⟨same, rfl⟩
  unfold Binding.motive
  change ∃ data, (nativeIdentity.member (expected := inheritedBinder.refl.thenMap inheritedMotiveName.name)
    methodName).bind _ = some data ∧ _
  rw [found]
  exact ⟨_, rfl, rfl⟩

private def successorMotive (value : Nat) := Classical.choose (successor_motive_exists value)

private def successorBeta (method : Raw inheritedRegistry) (value : Nat)
    (reads : inheritedRead context inheritedLocals method = some (.core (nativeNat context value))) :
    CheckedBetaWithOutput inheritedRegistry inheritedEnv inheritedExternal inheritedFull
      inheritedSupplier inheritedAdapter inheritedOutput inheritedLocals (.localVar 0) (.localVar 2) method
        (.core (Binding.beta (successorMotive value).1 (successorMotive value).2.1 (successorMotive value).2.2)) :=
  ⟨⟨inheritedCenter, rfl, inheritedBinder, rfl, inheritedMotiveName, rfl, nativeNat context value,
    congrArg (fun outcome => outcome.bind Value.eraseCore) reads,
    (successorMotive value).1, (successorMotive value).2.1, (successorMotive value).2.2,
    (Classical.choose_spec (successor_motive_exists value)).1⟩, rfl⟩

private def classify :
    Classifies (J := sorts) (SortLabel := Unit) (VarLabel := Nat) context :=
  fun _ _ _ _ core shape profile => core = nativeNat context 7 ∧ shape = .literal () 0 ∧ profile = ((), 0)

private def retain (_ : Nat) : Synthesized context → Bool
  | .member _ _ => true
  | _ => false

private def inferredSlot :
    Unique sortNames classify (PrefixState.empty (J := sorts) (VarLabel := Nat)) 1 (nativeNat context 7) :=
  ⟨⟨.literal () 0, ((), 0), .literal rfl, rfl, rfl, rfl⟩,
    fun ⟨_, _, _, _, rfl, rfl⟩ => rfl⟩

private abbrev inheritedTypeHost :=
  SignatureOutputAwareDeclarations.fullHostWithOutput inheritedRegistry inheritedEnv inheritedExternal inheritedFull
    inheritedSupplier inheritedOutput

open SignatureOutputDeclarationAppend.Exact (Located Profiles)

/-- Both written computations use the same native state and the original
    retained parameter. The method supplies its actual lexical check. -/
private structure WrittenSuccessor where
  method : Raw inheritedRegistry
  result : Nat
  replay : inheritedRead context inheritedLocals method = some (.core (nativeNat context result))

namespace WrittenSuccessor

variable (fixture : WrittenSuccessor)

abbrev betaSource : Occurrence inheritedRegistry :=
  .jBeta (.localVar 0) (.localVar 2) fixture.method

abbrev beta := successorBeta fixture.method fixture.result fixture.replay

private abbrev motive_exists := successor_motive_exists fixture.result

abbrev reading :
    ReadingWithOutput inheritedEnv inheritedExternal inheritedFull inheritedSupplier inheritedAdapter inheritedOutput
      inheritedLocals fixture.betaSource :=
  .computation fixture.beta

abbrev catalog : SignatureInferredResultSorts.Candidate sortNames natDiagram fixture.reading.binder.scope :=
  ⟨(), (), rfl, naturalCode _, SignatureInferredResultRealization.projection PresheafNat.natKan _⟩

theorem catalog_agrees : fixture.reading.motive.code = fixture.catalog.code :=
  (Classical.choose_spec fixture.motive_exists).2.trans
    (SignatureInferredResultRealization.code_reindex PresheafNat.natKan inheritedBinder.forget)

def request : Request sortNames natDiagram Nat nativeScope fixture.reading :=
  ⟨⟨0, PUnit.unit⟩, Labels.numeric, classify, retain, sortEq, [fixture.catalog]⟩

def trace : fixture.request.Trace :=
  .retained (.core (nativeNat context 7)) rfl (nativeNat context 7) rfl rfl inferredSlot
    (.omitted (.core inheritedCenter) rfl inheritedCenter rfl rfl .done)

theorem result_exists : ∃ result, fixture.request.readSort = some result := by
  have accepted := (SignatureInferredResultSorts.resolve_iff nativeIdentity fixture.reading.motive.code
    sortEq fixture.request.catalog).mpr ?_
  · exact ⟨_, (Option.some_get accepted).symm⟩
  · exact ⟨fixture.catalog, List.mem_singleton_self _, fixture.catalog_agrees, fun other found _ =>
      congrArg SignatureInferredResultSorts.Candidate.sort (List.mem_singleton.mp found)⟩

def checked : fixture.request.Checked :=
  ⟨fixture.trace, SignatureInferredParameters.infer_replay Labels.numeric sortNames nativeScope classify retain fixture.trace,
    Classical.choose fixture.result_exists, Classical.choose_spec fixture.result_exists⟩

theorem provides : fixture.request.ProvidesInputs := by
  intro _ _ _ _ _ core shape profile classified
  change core = nativeNat context 7 ∧ shape = .literal () 0 ∧ profile = ((), 0) at classified
  obtain ⟨rfl, rfl, rfl⟩ := classified
  exact ⟨(7 : Nat), native_read_seven⟩

abbrev root : Raw inheritedRegistry := .letE fixture.betaSource.raw (.localVar 1)

abbrev written : List (SignatureLargeFormations.Raw (Raw inheritedRegistry)) := [.decode fixture.root]

def place : SignatureOutputDeclarationAppend.Location inheritedState (registry := inheritedRegistry) fixture.written :=
  ⟨fixture.root, .first .decode, fixture.betaSource, .descend .here .letValue⟩

theorem root_reads :
    inheritedRead context inheritedLocals fixture.root = some (.core (.code (Term.named (naturalCode context)))) := by
  change (inheritedRead context inheritedLocals fixture.betaSource.raw).bind
    (fun value => some ((value :: inheritedLocals)[1])) = _
  exact congrArg (fun read => read.bind (fun value : Value context => some ((value :: inheritedLocals)[1])))
    fixture.reading.lexical_exact

theorem declares :
    (SignatureCompleteSignature.elaborate inheritedTypeHost context inheritedLocals fixture.written).isSome := by
  have reads : inheritedTypeHost.code context inheritedLocals fixture.root = some (Term.named (naturalCode context)) := by
    change (inheritedRead context inheritedLocals fixture.root).bind _ = _
    rw [fixture.root_reads]
    rfl
  apply Option.isSome_of_eq_some
  apply (SignatureCompleteSignature.elaborate_iff inheritedTypeHost).mpr
  exact .extend ⟨_, .decode reads, rfl⟩ (.empty _ _)

abbrev located : ScopedReading (external := inheritedExternal) (full := inheritedFull)
    (supplier := inheritedSupplier) (output := inheritedOutput) fixture.betaSource :=
  ⟨nativeScope, fixture.reading⟩

theorem location_replays :
    SignatureOutputDeclarationScope.locateComputation inheritedRegistry inheritedEnv inheritedExternal inheritedFull
      inheritedSupplier inheritedOutput nativeScope fixture.place.declaration fixture.place.position = some fixture.located := by
  unfold SignatureOutputDeclarationScope.locateComputation
  change (some nativeScope).bind _ = _
  let stamp (found : ReadingWithOutput inheritedEnv inheritedExternal inheritedFull inheritedSupplier inheritedAdapter
      inheritedOutput inheritedLocals fixture.betaSource) : ScopedReading (external := inheritedExternal) (full := inheritedFull)
        (supplier := inheritedSupplier) (output := inheritedOutput) fixture.betaSource := ⟨nativeScope, found⟩
  exact congrArg (Option.map stamp)
    (readWithOutput_replay inheritedEnv inheritedExternal inheritedFull inheritedSupplier inheritedAdapter inheritedOutput
      inheritedLocals fixture.reading)

abbrev places (_ : PUnit) := fixture.place

abbrev Reached (index : PUnit) :=
  Located inheritedState (environment := inheritedEnv) (external := inheritedExternal) (full := inheritedFull)
    (supplier := inheritedSupplier) (output := inheritedOutput) nativeScope fixture.places index

def selected (index : PUnit) : fixture.Reached index := ⟨fixture.located, fixture.location_replays⟩

def requests (index : PUnit) (located : fixture.Reached index) :
    Request sortNames natDiagram Nat located.val.1 located.val.2 :=
  congrArg Subtype.val (Located.unique inheritedState nativeScope fixture.places (fixture.selected index) located) ▸ fixture.request

theorem provided (index : PUnit) (located : fixture.Reached index) :
    (fixture.requests index located).ProvidesInputs := by
  have same := Located.unique inheritedState nativeScope fixture.places (fixture.selected index) located
  subst located
  change fixture.request.ProvidesInputs
  exact fixture.provides

def profiles : Profiles inheritedState nativeScope fixture.places fixture.requests :=
  fun index => ⟨fixture.selected index, fixture.checked⟩

theorem profiles_replayed :
    SignatureOutputDeclarationAppend.Exact.inferAll inheritedState nativeScope fixture.places fixture.requests =
      some fixture.profiles :=
  SignatureOutputDeclarationAppend.Exact.inferAll_of_profiles _ _ _ _ fixture.profiles

end WrittenSuccessor

private abbrev inheritedFixture : WrittenSuccessor := ⟨inheritedCall, 8, native_inherited_call_reads⟩
private abbrev inheritedBeta := inheritedFixture.beta
private abbrev inheritedReading := inheritedFixture.reading
private abbrev inferredRequest := inheritedFixture.request
private abbrev inferredTrace := inheritedFixture.trace
private abbrev inferredCheck := inheritedFixture.checked
private theorem inferredProvides : inferredRequest.ProvidesInputs := inheritedFixture.provides
private abbrev written_declarations_check := inheritedFixture.declares
private abbrev writtenPlaces := inheritedFixture.places
private abbrev assemblyRequest := inheritedFixture.requests
private abbrev assemblyProvides := inheritedFixture.provided
private abbrev assemblyProfiles := inheritedFixture.profiles
private abbrev profiles_replayed := inheritedFixture.profiles_replayed

private abbrev nestedFixture : WrittenSuccessor := ⟨nestedCall, 9, native_nested_call_reads⟩

theorem native_nested_declaration_location :
    SignatureOutputDeclarationScope.locateComputation inheritedRegistry inheritedEnv inheritedExternal inheritedFull
      inheritedSupplier inheritedOutput nativeScope nestedFixture.place.declaration nestedFixture.place.position =
        some nestedFixture.located :=
  nestedFixture.location_replays

open SignatureInferredComputationAssembly (BetaSites generatedPair)
open SignatureOutputInheritedMethodReader (Printing Policy readCall ReadCall originalCall)
open SignatureOutputInheritedMethod (LocalOperand prepareUpper_iff)

private abbrev assemblySites := SignatureOutputDeclarationAppend.Exact.sites inheritedState nativeScope
  writtenPlaces assemblyRequest assemblyProfiles

private abbrev assemblyExpanded := withCompanions assemblySites

private abbrev assemblyHeaders :=
  Allocated.appendedHeader (Token := Unit) assemblyExpanded earlier.compiled.headers

private def printing : Printing earlier := ⟨id, printToken⟩

private abbrev policy := Policy.inherited printing assemblySites

private abbrev upperRead (point : BetaSites assemblySites) :=
  readCall (state := nativeScope) (request := inferredRequest) printing assemblySites policy
    inheritedOperands inheritedBeta inferredCheck point

private abbrev original :=
  originalCall (state := nativeScope) printing inheritedOperands inheritedBeta

theorem written_inherited_branch_exact :
    original.selected = resolvedSuccessor :=
  Option.some.inj (original.resolved.symm.trans rfl)

private def localOperand (slot : Slot original.selected.val) :
    LocalOperand printing.oldRoot printing.token inferredCheck original.selected inheritedOperands slot := by
  rcases slot with absent | mark
  · exact absent.elim
  · cases mark
    exact ⟨1, rfl, ⟨inferredTrace.typedSlot (Sum.inr PUnit.unit), rfl, rfl⟩⟩

private theorem inherited_upper_available (point : BetaSites assemblySites) : (upperRead point).isSome := by
  have prepared :=
    (prepareUpper_iff printing.oldRoot printing.token inferredCheck original.selected inheritedOperands
      assemblySites point).mpr ⟨fun slot => ⟨localOperand slot⟩, rfl⟩
  unfold upperRead readCall
  let target : {next : Nat // policy.joinedRoot next = Sum.inl (printing.oldRoot 2)} := ⟨2, rfl⟩
  have found : policy.forward 2 [] original.selected = some target := rfl
  rw [Option.attach_eq_some _ ⟨target, found⟩, Option.bind_some, Option.isSome_map, Option.isSome_attach]
  exact prepared

private def selectedMethod (point : BetaSites assemblySites) := (upperRead point).get (inherited_upper_available point)

private abbrev exactSpelling (point : BetaSites assemblySites) :=
  SignatureOutputGuardAssembly.spellings (Token := Unit)
    (fun index => (assemblyProfiles index).1.val.1) (fun index => (assemblyProfiles index).1.val.2)
    (fun index => assemblyRequest index (assemblyProfiles index).1) (fun index => (assemblyProfiles index).2) point

private def selectedSymbolic (point : BetaSites assemblySites) :=
  ReadCall.symbolic (state := nativeScope) (request := inferredRequest) printing assemblySites policy inheritedOperands
    inheritedBeta inferredCheck point (selectedMethod point) rfl (exactSpelling point)

private abbrev legacyReaderFamily (profiles : Profiles inheritedState nativeScope writtenPlaces assemblyRequest) :=
  SignatureOutputGeneratedGuardDriver.localOrInheritedReader inheritedState nativeScope writtenPlaces
    assemblyRequest profiles printing rfl

private abbrev legacyReader := legacyReaderFamily assemblyProfiles

private def legacyRead (point : BetaSites assemblySites) : legacyReader.Read point :=
  .inr (.inherited (selectedMethod point))

private theorem legacy_read (point : BetaSites assemblySites) :
    legacyReader.read point = some (legacyRead point) := by
  let lift (call : ReadCall (state := nativeScope) (request := inferredRequest) printing assemblySites policy inheritedOperands
      inheritedBeta inferredCheck point) :=
    SignatureOutputInheritedMethodReader.Read.inherited call
  let finish (calls : Option (ReadCall (state := nativeScope) (request := inferredRequest) printing assemblySites policy
      inheritedOperands inheritedBeta inferredCheck point)) : Option (legacyReader.Read point) :=
    (calls.map lift).map Sum.inr
  exact congrArg finish (Option.some_get (inherited_upper_available point)).symm

private abbrev readerFamily (profiles : Profiles inheritedState nativeScope writtenPlaces assemblyRequest) :=
  SignatureOutputGeneratedGuardDriver.inheritedReaders inheritedState nativeScope writtenPlaces
    assemblyRequest profiles printing rfl

private abbrev exactReader := readerFamily assemblyProfiles

private def selectedRead (point : BetaSites assemblySites) : exactReader.Read point := .inl (legacyRead point)

private theorem selected_read (point : BetaSites assemblySites) :
    exactReader.read point = some (selectedRead point) :=
  SignatureOutputGeneratedGuardDriver.MethodReader.orElse_replay_first legacyReader
    (SignatureOutputGeneratedGuardDriver.nestedMethodReader inheritedState nativeScope writtenPlaces assemblyRequest
      assemblyProfiles printing rfl) point (legacyRead point) (legacy_read point)

private def reifyFamily (profiles : Profiles inheritedState nativeScope writtenPlaces assemblyRequest) :
    SignatureOutputGeneratedGuardDriver.Reification inheritedState nativeScope writtenPlaces assemblyRequest profiles :=
  fun _ _ _ _ _ _ field => field = .free

open SignatureOutputGeneratedGuardDriver (PreparedWithMethod readMethods)
open SignatureOutputGuardAssembly (Plans NamedPlans)

private abbrev assemblyScope (index : PUnit) := (assemblyProfiles index).1.val.1
private abbrev assemblyReading (index : PUnit) := (assemblyProfiles index).1.val.2
private abbrev assemblyRequests (index : PUnit) := assemblyRequest index (assemblyProfiles index).1
private abbrev assemblyChecks (index : PUnit) := (assemblyProfiles index).2
private abbrev assemblyReify := reifyFamily assemblyProfiles

private def inferredPlans : Plans earlier assemblyScope assemblyReading assemblyRequests assemblyChecks assemblyReify :=
  fun _ => .retained ⟨.free, rfl, fun _ same => same⟩ (.omitted .done)

private theorem plan_check :
    SignatureOutputGuardAssembly.inferPlans earlier assemblyScope assemblyReading assemblyRequests assemblyChecks assemblyReify =
      some inferredPlans :=
  SignatureOutputGuardAssembly.inferPlans_replay earlier assemblyScope assemblyReading assemblyRequests
    assemblyChecks assemblyReify inferredPlans

private theorem method_check :
    readMethods inheritedState nativeScope writtenPlaces assemblyRequest assemblyProfiles exactReader = some selectedRead := by
  let checked := readMethods inheritedState nativeScope writtenPlaces assemblyRequest assemblyProfiles exactReader
  have available : checked.isSome :=
    (SignatureOutputGeneratedGuardDriver.readMethods_iff _ _ _ _ _ _).mpr
      fun point => Option.isSome_of_eq_some (selected_read point)
  let methods := checked.get available
  have actual : checked = some methods := (Option.some_get available).symm
  exact actual.trans (congrArg some (funext fun point =>
    Option.some.inj ((SignatureOutputGeneratedGuardDriver.readMethods_exact _ _ _ _ _ _ actual point).symm.trans
      (selected_read point))))

private def prepared :
    PreparedWithMethod inheritedState nativeScope writtenPlaces assemblyRequest assemblyProfiles
      (readerFamily assemblyProfiles) assemblyReify :=
  ⟨inferredPlans, plan_check, selectedRead, method_check⟩

private def assemblyNamed :
    NamedPlans earlier assemblyScope assemblyReading assemblyRequests assemblyChecks assemblyReify inferredPlans :=
  fun address => by
    cases address <;> exact ⟨.extend .empty (fun _ => none), .extend .empty (fun _ => .absent)⟩

private theorem assembly_pointwise :
    prepared.OriginalPrefixes assemblyNamed := by
  intro point
  cases point
  refine ⟨⟨none, .absent⟩, ?_, rfl⟩
  intro impossible
  cases impossible

private abbrev freshRead := SignatureOutputGuardAssembly.freshRead earlier assemblyScope assemblyReading
  assemblyRequests assemblyChecks assemblyReify inferredPlans selectedSymbolic assemblyNamed

private theorem earlier_guard_empty (op : earlier.signature.Operation)
    (guard : (earlier.compiled.scope.domains.context op).Guard) : False := by
  change (Signature.Context.extend (sig := earlier.signature) .empty (fun _ : PUnit => none)).Guard at guard
  rcases guard with absent | absent
  · exact absent.elim
  · cases absent.property

private theorem method_licensed : prepared.UpperLicenses assemblyNamed := by
  intro point
  let method := selectedMethod point
  exact (SignatureOutputInheritedGuardLicensing.emitUpper_iff
    (state := nativeScope) (request := inferredRequest)
    printing.oldRoot printing.token inferredCheck original.selected inheritedOperands assemblySites point rfl
      (exactSpelling point) method.target.val policy.joinedRoot method.target.property original.resolved method.prepared
      prepared.additions freshRead).mpr (fun guard => (earlier_guard_empty original.selected.val guard).elim)

private theorem assemblyLicense :
    SignatureOutputGuardAssembly.Licenses earlier assemblyScope assemblyReading assemblyRequests assemblyChecks
      assemblyReify inferredPlans selectedSymbolic assemblyNamed :=
  ⟨SignatureOutputGuardAssembly.prefixes_of_original earlier assemblyScope assemblyReading assemblyRequests
    assemblyChecks assemblyReify inferredPlans selectedSymbolic assemblyNamed assembly_pointwise, method_licensed⟩

private abbrev assemblyEvidence :=
  SignatureOutputGuardAssembly.admission earlier assemblyScope assemblyReading assemblyRequests assemblyChecks
    assemblyReify inferredPlans selectedSymbolic assemblyNamed assemblyLicense

private abbrev nativeBatchRuntime := SignatureOutputGeneratedGuardDriver.expandedRuntime inheritedState nativeScope
  writtenPlaces assemblyRequest assemblyProfiles assemblyProvides

private def inheritedCompanion : CompanionWithOutput inheritedBeta :=
  Classical.choice (CompanionWithOutput.available inheritedBeta (fun _ => rfl) (fun _ => rfl))

private def assemblyInstalled : SignatureOutputComputationAppend.Installed nativeBatchRuntime prepared.additions :=
  ⟨assemblyEvidence, fun address => by
    cases address with
    | inl point => exact inheritedReading
    | inr point => exact inheritedCompanion.reading⟩

private def actualAssembly :
    SignatureOutputGeneratedGuardDriver.AcceptedWithInheritedMethods inheritedState nativeScope writtenPlaces assemblyRequest
      assemblyProvides reifyFamily printing rfl :=
  ⟨_, (Option.some_get written_declarations_check).symm, assemblyProfiles, profiles_replayed, prepared, assemblyInstalled⟩

/-- Native compilation locates the written call and installs the
    guarded computation alongside its generated reflexive companion. -/
theorem written_inherited_computation_compiles :
    SignatureOutputGeneratedGuardDriver.compileWithInheritedMethods inheritedState nativeScope writtenPlaces
      assemblyRequest assemblyProvides reifyFamily printing rfl = some actualAssembly :=
  SignatureOutputGeneratedGuardDriver.compileWithInheritedMethods_replay _ _ _ _ _ _ _ _ actualAssembly

private abbrev generatedBetaIndex : BetaSites assemblySites := ⟨PUnit.unit, True.intro⟩
private abbrev generatedBeta : CompanionAddresses assemblySites := .inl PUnit.unit
private abbrev generatedLower : CompanionAddresses assemblySites := .inr generatedBetaIndex

private abbrev generatedStage := assemblyInstalled.step.next.compiled
private abbrev generatedSeed := assemblyInstalled.seed earlierSuccessors
private abbrev generatedRows := assemblyInstalled.freeRows earlierSuccessors
private abbrev generatedCarrier := (generatedStage.Free generatedSeed).carrier ()
private abbrev generatedUnit := (assemblyInstalled.unit earlierSuccessors).component ()
private abbrev actualNewBeta := assemblyInstalled.generatedRow earlierSuccessors generatedBeta PUnit.unit

private abbrev generatedPairing := generatedPair assemblySites
private abbrev generatedDomains :=
  SignatureOutputGuardAssembly.expandedPlans earlier assemblyScope assemblyReading assemblyRequests assemblyChecks
    assemblyReify inferredPlans
private abbrev generatedRawDomains := SignatureAppendedDomainAssembly.rawDomains earlier assemblyExpanded generatedDomains
private abbrev generatedDomainsRead :=
  SignatureOutputGuardAssembly.domainsRead earlier assemblyScope assemblyReading assemblyRequests assemblyChecks
    assemblyReify inferredPlans selectedSymbolic assemblyNamed

private abbrev generatedIdentity : generatedStage.scope.direct.Cell :=
  SignatureAppendedComputationGuards.freshName earlier assemblyExpanded generatedPairing exactSpelling selectedSymbolic
    generatedRawDomains generatedDomainsRead generatedBetaIndex

private theorem generated_subject : generatedStage.written.cell generatedIdentity = assemblyInstalled.batch.operation generatedBeta :=
  SignatureAppendedComputationGuards.fresh_subject earlier assemblyExpanded generatedPairing exactSpelling selectedSymbolic
    generatedRawDomains generatedDomainsRead generatedBetaIndex

private theorem generated_degree : generatedStage.written.dimension generatedIdentity = 0 :=
  SignatureAppendedComputationGuards.fresh_dimension earlier assemblyExpanded generatedPairing exactSpelling selectedSymbolic
    generatedRawDomains generatedDomainsRead generatedBetaIndex

private theorem generated_upper_code :
    HEq ((generatedStage.written.identity generatedIdentity).endpoint true) (selectedSymbolic generatedBetaIndex).code := by
  have compare :
      ∀ {first next : (d : Nat) × DeclarativeRaw.Named.Cell Nat assemblyHeaders.names d},
        first = next → ∀ (start : first.2.Checked) (finish : next.2.Checked),
          HEq start finish → HEq (start.ends true).code (finish.ends true).code := by
    rintro _ _ rfl first next same
    obtain rfl := eq_of_heq same
    rfl
  exact compare
    (SignatureAppendedComputationGuards.fresh_named_cell earlier assemblyExpanded generatedPairing exactSpelling selectedSymbolic
      generatedRawDomains generatedDomainsRead generatedBetaIndex)
    (generatedStage.scope.cells generatedIdentity)
    (SignatureAppendedComputationGuards.checkedCell earlier assemblyExpanded (generatedPairing generatedBetaIndex)
      (exactSpelling generatedBetaIndex) (selectedSymbolic generatedBetaIndex))
    (SignatureAppendedComputationGuards.fresh_cell_exact earlier assemblyExpanded generatedPairing exactSpelling selectedSymbolic
      generatedRawDomains generatedDomainsRead generatedBetaIndex)

private theorem generated_companion_meaning :
    nativeBatchRuntime.interpretation generatedLower inheritedCompanion.reading =
      inheritedCompanion.companionInterpretation inferredCheck.interpretation := by
  rfl

private theorem generated_beta_meaning :
    nativeBatchRuntime.interpretation generatedBeta inheritedReading = inferredCheck.interpretation := by
  rfl

/-- The lower signed face is the actual free row output of the
    automatically generated reflexive companion. -/
theorem written_inherited_lower_is_companion :
    generatedCarrier.restrict (assemblyInstalled.observedOutput earlierSuccessors generatedBeta PUnit.unit)
      (CubeSub.close false) = assemblyInstalled.observedOutput earlierSuccessors generatedLower PUnit.unit := by
  have faces := assemblyInstalled.observedOutput_beta_faces earlierSuccessors generatedBeta PUnit.unit
    inheritedBeta rfl inheritedCompanion
  have replay := assemblyInstalled.observedOutput_exact earlierSuccessors generatedLower PUnit.unit
  change assemblyInstalled.observedOutput earlierSuccessors generatedLower PUnit.unit =
    generatedUnit.apply (inheritedCompanion.reading.evaluate
      (nativeBatchRuntime.interpretation generatedLower inheritedCompanion.reading) PUnit.unit) at replay
  have lower := replay.trans (congrArg (fun meaning => generatedUnit.apply
    (inheritedCompanion.reading.evaluate meaning PUnit.unit)) generated_companion_meaning)
  have first := faces.1
  change generatedCarrier.restrict (assemblyInstalled.observedOutput earlierSuccessors generatedBeta PUnit.unit)
    (CubeSub.close false) = generatedUnit.apply (inheritedCompanion.reading.evaluate
      (inheritedCompanion.companionInterpretation (nativeBatchRuntime.interpretation generatedBeta inheritedReading))
      PUnit.unit) at first
  exact (first.trans (congrArg (fun meaning => generatedUnit.apply
    (inheritedCompanion.reading.evaluate (inheritedCompanion.companionInterpretation meaning) PUnit.unit))
    generated_beta_meaning)).trans lower.symm

private abbrev assemblyFreshHeaders := Allocated.checked (Token := Unit) assemblyExpanded
private abbrev assemblyOldOp :=
  Table.oldTyped oldTable (Allocated.table (Token := Unit) assemblyExpanded) sortNames earlier.compiled.headers
    assemblyFreshHeaders oldOp
private abbrev assemblyBetaOp := assemblyInstalled.batch.operation generatedBeta
private abbrev assemblySlot : (assemblyHeaders.signature.head assemblyBetaOp).inputs.scope.Variable :=
  Sum.inr PUnit.unit

private def assemblyArguments (slot : (assemblyHeaders.signature.head assemblyOldOp).inputs.scope.Variable) :
    Signature.Code assemblyHeaders.signature (assemblyHeaders.signature.head assemblyBetaOp).inputs.scope
      ((assemblyHeaders.signature.head assemblyOldOp).inputs.scope.sort slot)
      ((assemblyHeaders.signature.head assemblyOldOp).inputs.scope.cube slot) := by
  rcases slot with absent | named
  · exact absent.elim
  · cases named
    exact .var assemblySlot

private theorem unique_beta_slot (slot : inferredCheck.site.parameters.inputs.scope.Variable) :
    slot = Sum.inr PUnit.unit := by
  rcases slot with absent | named
  · exact absent.elim
  · cases named
    rfl

private theorem captured_is_variable {index : Nat}
    (fit : SignatureOutputInheritedMethod.OperandFit printing.oldRoot printing.token inferredCheck index ((), 0)) :
    ((SignatureOutputInheritedMethod.capture printing.oldRoot printing.token inferredCheck assemblySites generatedBetaIndex
      rfl (exactSpelling generatedBetaIndex) fit).symbolic earlier.compiled.headers assemblyFreshHeaders).code =
        (.var assemblySlot : Signature.Code assemblyHeaders.signature
          (assemblyHeaders.signature.head assemblyBetaOp).inputs.scope () 0) := by
  rcases fit with ⟨slot, origin, grade⟩
  have exactSlot := unique_beta_slot slot
  subst slot
  rfl

private theorem emitted_old_call :
    (selectedSymbolic generatedBetaIndex).code = .apply assemblyOldOp assemblyArguments := by
  let selected := selectedMethod generatedBetaIndex
  let children := SignatureOutputInheritedMethod.capturedOperands
    (printOld := printing.oldRoot) (printToken := printing.token) (checked := inferredCheck)
    (selected := original.selected) (operands := inheritedOperands) (sites := assemblySites) (position := generatedBetaIndex)
    (atSite := rfl) (spelling := exactSpelling generatedBetaIndex) selected.prepared
  have applications := SignatureOutputInheritedMethod.symbolicCall_operation earlier.compiled.headers assemblyFreshHeaders
    printing.oldRoot policy.joinedRoot printing.token selected.target.property original.selected original.resolved
    (SignatureAppendedComputationGuards.variables earlier assemblyExpanded (generatedPairing generatedBetaIndex)
      (exactSpelling generatedBetaIndex)) children
  change (SignatureOutputInheritedMethod.symbolicCallBeforeAppend earlier.compiled.headers assemblyFreshHeaders
    printing.oldRoot policy.joinedRoot printing.token selected.target.property original.selected original.resolved
    (SignatureAppendedComputationGuards.variables earlier assemblyExpanded (generatedPairing generatedBetaIndex)
      (exactSpelling generatedBetaIndex)) children).code = _
  refine applications.trans ?_
  apply congrArg (Signature.Code.apply assemblyOldOp)
  funext slot
  rcases slot with absent | named
  · exact absent.elim
  · cases named
    exact captured_is_variable (selected.prepared.locals (Sum.inr PUnit.unit)).fit

private def actualOldSeed : generatedSeed.Row assemblyOldOp :=
  (assemblyInstalled.batch.original (assemblyInstalled.step.seedRows earlierSuccessors)).row inheritedOldRow

private def actualOldFree : generatedRows.Row assemblyOldOp :=
  (generatedStage.unitRows generatedSeed).row actualOldSeed

private theorem written_input_is_seven (fixture : WrittenSuccessor) : fixture.checked.operandTuple fixture.provides (Sum.inr PUnit.unit) = (7 : Nat) := by
  let slot : fixture.checked.site.parameters.inputs.scope.Variable := Sum.inr PUnit.unit
  let origin := fixture.checked.inputOrigin slot
  have fromOne : nativeScope.locals[1]? = some origin.value := origin.found
  have valueExact : origin.value = .core (nativeNat context 7) := (Option.some.inj fromOne).symm
  have coreExact : origin.core = nativeNat context 7 := by
    have reads := origin.read
    rw [valueExact] at reads
    exact (Option.some.inj reads).symm
  have fromInput := (fixture.checked.operand_exact fixture.provides slot).2.2
  change ordinaryNativeRead context (d := 0) origin.core = some _ at fromInput
  exact Option.some.inj (fromInput.symm.trans (congrArg (ordinaryNativeRead context (d := 0)) coreExact |>.trans native_read_seven))

private theorem input_is_seven : inferredCheck.operandTuple inferredProvides (Sum.inr PUnit.unit) = (7 : Nat) :=
  written_input_is_seven inheritedFixture

set_option maxHeartbeats 1000000 in
private theorem actual_upper_face {op : assemblyHeaders.signature.Operation} {dimension : Nat}
    (path : Signature.IdentityConstructor assemblyHeaders.signature op dimension)
    (subject : op = assemblyBetaOp) (degree : dimension = 0)
    (cap : HEq (path.endpoint true) (selectedSymbolic generatedBetaIndex).code)
    (licensed : let actual : generatedRows.Row op := subject.symm ▸ actualNewBeta
      DemandTerm.Eval generatedRows (fun slot => generatedRows.input actual slot) ((path.endpoint true).lower chain)
        (((generatedStage.Free generatedSeed).carrier _).restrict (generatedRows.output actual) (path.face true))) :
    generatedCarrier.restrict (assemblyInstalled.observedOutput earlierSuccessors generatedBeta PUnit.unit)
      (CubeSub.close true) = generatedRows.output actualOldFree := by
  subst op
  subst dimension
  change DemandTerm.Eval generatedRows (fun slot => generatedRows.input actualNewBeta slot) ((path.endpoint true).lower chain)
    (generatedCarrier.restrict (assemblyInstalled.observedOutput earlierSuccessors generatedBeta PUnit.unit)
      (CubeSub.close true)) at licensed
  rw (config := { transparency := .default }) [eq_of_heq cap, emitted_old_call] at licensed
  have oldInput : generatedRows.input actualOldFree (Sum.inr PUnit.unit) = generatedUnit.apply (7 : Nat) :=
    (generatedStage.unitRows generatedSeed).input (op := assemblyOldOp) actualOldSeed (Sum.inr PUnit.unit)
  have newInput : generatedRows.input actualNewBeta assemblySlot = generatedUnit.apply (7 : Nat) :=
    ((assemblyInstalled.generated_exact earlierSuccessors generatedBeta PUnit.unit).1 assemblySlot).trans
      (congrArg generatedUnit.apply input_is_seven)
  have agrees := newInput.trans oldInput.symm
  exact TargetEvaluation.unique generatedRows _ (generatedStage.free_full generatedSeed).functional _ licensed
    (DemandTerm.Eval.call (records := generatedRows) (op := assemblyOldOp) _ actualOldFree (fun slot => by
      rcases slot with absent | marker
      · exact absent.elim
      · cases marker
        exact agrees ▸ DemandTerm.Eval.var (records := generatedRows)
          (env := fun slot => generatedRows.input actualNewBeta slot) assemblySlot))

/-- The upper signed guard of the generated beta selects the same
    inherited successor row when the retained input is seven. -/
theorem written_inherited_upper_is_old_row :
    generatedCarrier.restrict (assemblyInstalled.observedOutput earlierSuccessors generatedBeta PUnit.unit)
      (CubeSub.close true) = generatedRows.output actualOldFree := by
  apply actual_upper_face (generatedStage.written.identity generatedIdentity) generated_subject generated_degree generated_upper_code
  exact (generatedStage.original_endpoint generatedRows (generatedStage.free_is_source_model generatedSeed) generatedIdentity true
    (generated_subject.symm ▸ actualNewBeta)).2

theorem written_inherited_upper_is_eight :
    generatedCarrier.restrict (assemblyInstalled.observedOutput earlierSuccessors generatedBeta PUnit.unit)
      (CubeSub.close true) = generatedUnit.apply (8 : Nat) :=
  written_inherited_upper_is_old_row.trans ((generatedStage.unitRows generatedSeed).output (op := assemblyOldOp) actualOldSeed)

/-- The generated signature continues to resolve the inherited
    numerical constructor under its old tag. -/
theorem written_inherited_old_tag :
    assemblyHeaders.names.lookup (Sum.inl (2 : Nat), []) = some assemblyOldOp :=
  rfl

/-- The emitted target call embeds the method from the original written
    occurrence, including the actual selected lexical operand. -/
theorem written_inherited_method_embeds :
    Embeds (generatedPairing generatedBetaIndex).method
      (ReadCall.source (state := nativeScope) (request := inferredRequest) printing assemblySites policy inheritedOperands
        inheritedBeta inferredCheck generatedBetaIndex (selectedMethod generatedBetaIndex)) :=
  ReadCall.embeds (state := nativeScope) (request := inferredRequest) printing assemblySites policy inheritedOperands
    inheritedBeta inferredCheck generatedBetaIndex (selectedMethod generatedBetaIndex) rfl

section NestedInheritedMethod

open SignatureNestedInheritedOperands (CheckedOperand wholeCall structural widen localEntry localTable localTable_lookup)
open SignatureNestedInheritedMethodReader (ReadCall readCall)

private abbrev nestedSites :=
  SignatureOutputDeclarationAppend.Exact.sites inheritedState nativeScope nestedFixture.places
    nestedFixture.requests nestedFixture.profiles

private abbrev nestedExpanded := withCompanions nestedSites
private abbrev nestedHeaders := Allocated.appendedHeader (Token := Unit) nestedExpanded earlier.compiled.headers
private abbrev nestedPairing := generatedPair nestedSites

private abbrev nestedSpell (point : BetaSites nestedSites) :=
  SignatureOutputGuardAssembly.spellings (Token := Unit)
    (fun index => (nestedFixture.profiles index).1.val.1) (fun index => (nestedFixture.profiles index).1.val.2)
    (fun index => nestedFixture.requests index (nestedFixture.profiles index).1) (fun index => (nestedFixture.profiles index).2)
    point

private abbrev nestedNames (point : BetaSites nestedSites) :=
  SignatureAppendedComputationGuards.variables earlier nestedExpanded (nestedPairing point) (nestedSpell point)

private abbrev nestedLocals (point : BetaSites nestedSites) :=
  localTable (state := nativeScope) (request := nestedFixture.request)
    printing nestedFixture.checked nestedSites point rfl (nestedSpell point)

private abbrev nestedLocal (point : BetaSites nestedSites) :=
  localEntry (state := nativeScope) (request := nestedFixture.request)
    printing nestedFixture.checked nestedSites point rfl (nestedSpell point) (Sum.inr PUnit.unit)

private theorem nested_local_found (point : BetaSites nestedSites) :
    (nestedLocals point)[1]? = some (some (nestedLocal point)) :=
  localTable_lookup (state := nativeScope) (request := nestedFixture.request)
    printing nestedFixture.checked nestedSites point rfl (nestedSpell point) 1 (Sum.inr PUnit.unit) rfl

private abbrev nestedOldHeads := SignatureLexicalBoundaryLowering.HeadNames.numeric
  earlier.compiled.headers printing.oldRoot printing.token

private abbrev nestedOriginal :=
  originalCall (state := nativeScope) printing nestedOperands nestedFixture.beta

theorem native_nested_branch_exact : nestedOriginal.selected = resolvedSuccessor :=
  Option.some.inj (nestedOriginal.resolved.symm.trans rfl)

private def innerOperands (point : BetaSites nestedSites) (slot : Slot resolvedSuccessor.val) :
    Symbolic earlier.compiled.headers (nestedNames point)
      ((earlier.signature.head resolvedSuccessor.val).inputs.scope.sort slot)
      ((earlier.signature.head resolvedSuccessor.val).inputs.scope.cube slot) := by
  rcases slot with absent | marked
  · exact absent.elim
  · cases marked
    exact (nestedLocal point).2.2

private theorem inner_operand_derives (point : BetaSites nestedSites) (slot : Slot resolvedSuccessor.val) :
    SignatureIntrinsicBoundaries.Compiles earlier.compiled.headers (nestedNames point) inheritedRegistry
      nestedOldHeads (structural printing (nestedNames point)) (nestedLocals point)
      (inheritedOperands resolvedSuccessor slot) (innerOperands point slot) := by
  rcases slot with absent | marked
  · exact absent.elim
  · cases marked
    exact .localVar (nested_local_found point)

private def rawInner (point : BetaSites nestedSites) :
    Symbolic earlier.compiled.headers (nestedNames point) () 0 :=
  Symbolic.call nestedOldHeads resolvedSuccessor (innerOperands point)

private theorem inner_derives (point : BetaSites nestedSites) :
    SignatureIntrinsicBoundaries.Compiles earlier.compiled.headers (nestedNames point) inheritedRegistry
      nestedOldHeads (structural printing (nestedNames point)) (nestedLocals point) inheritedCall (rawInner point) :=
  .call resolvedSuccessor rfl (innerOperands point) (inner_operand_derives point)

private def nestedChild (point : BetaSites nestedSites) (slot : Slot nestedOriginal.selected.val) :
    CheckedOperand printing (nestedNames point) nestedOperands nestedOriginal (nestedLocals point) slot := by
  rcases slot with absent | marked
  · exact absent.elim
  · cases marked
    exact ⟨rawInner point, inner_derives point⟩

private abbrev nestedCallRead (point : BetaSites nestedSites) :=
  SignatureNestedInheritedMethodReader.readCall (state := nativeScope) (request := nestedFixture.request)
    printing nestedSites point (nestedSpell point) nestedOperands nestedFixture.beta nestedFixture.checked rfl

private theorem nested_method_available (point : BetaSites nestedSites) : (nestedCallRead point).isSome :=
  (SignatureNestedInheritedMethodReader.readCall_iff (state := nativeScope) (request := nestedFixture.request)
    printing nestedSites point (nestedSpell point) nestedOperands nestedFixture.beta nestedFixture.checked rfl).mpr
    ⟨rfl, fun slot => ⟨nestedChild point slot⟩⟩

private def nestedPacket (point : BetaSites nestedSites) := (nestedCallRead point).get (nested_method_available point)

private abbrev nestedReaderFamily (profiles : Profiles inheritedState nativeScope nestedFixture.places nestedFixture.requests) :=
  SignatureOutputGeneratedGuardDriver.inheritedReaders inheritedState nativeScope nestedFixture.places nestedFixture.requests
    profiles printing rfl

private abbrev nestedReader := nestedReaderFamily nestedFixture.profiles

private abbrev nestedLegacyReader :=
  SignatureOutputGeneratedGuardDriver.localOrInheritedReader inheritedState nativeScope nestedFixture.places
    nestedFixture.requests nestedFixture.profiles printing rfl

private theorem old_reader_declines_nested (point : BetaSites nestedSites) :
    nestedLegacyReader.read point = none := by
  let older := SignatureOutputInheritedMethodReader.readCall (state := nativeScope) (request := nestedFixture.request)
    printing nestedSites (Policy.inherited printing nestedSites) nestedOperands nestedFixture.beta nestedFixture.checked point
  have declined : older = none := by
    cases found : older with
    | none => rfl
    | some accepted =>
      have child := accepted.prepared.locals (Sum.inr PUnit.unit)
      have impossible : inheritedCall = .localVar child.index := child.written
      cases impossible
  let finish (found : Option _) : Option (nestedLegacyReader.Read point) :=
    (found.map SignatureOutputInheritedMethodReader.Read.inherited).map Sum.inr
  exact congrArg finish declined

private abbrev recursiveReader :=
  SignatureOutputGeneratedGuardDriver.nestedMethodReader inheritedState nativeScope nestedFixture.places
    nestedFixture.requests nestedFixture.profiles printing rfl

private def nestedSelected (point : BetaSites nestedSites) : nestedReader.Read point :=
  .inr (.inherited (nestedPacket point))

private theorem nested_reader_replays (point : BetaSites nestedSites) :
    nestedReader.read point = some (nestedSelected point) := by
  let retain (found : Option (ReadCall (state := nativeScope) (request := nestedFixture.request)
      printing nestedSites point (nestedSpell point) nestedOperands nestedFixture.beta nestedFixture.checked rfl)) :
      Option (recursiveReader.Read point) :=
    found.map SignatureNestedInheritedMethodReader.Read.inherited
  have selects : recursiveReader.read point = some (.inherited (nestedPacket point)) :=
    congrArg retain (Option.some_get (nested_method_available point)).symm
  exact SignatureOutputGeneratedGuardDriver.MethodReader.orElse_replay_next nestedLegacyReader recursiveReader point _
    (old_reader_declines_nested point) selects

private def nestedSymbolic (point : BetaSites nestedSites) :=
  nestedReader.symbolic point (nestedSelected point)

private def nestedReifyFamily (profiles : Profiles inheritedState nativeScope nestedFixture.places nestedFixture.requests) :
    SignatureOutputGeneratedGuardDriver.Reification inheritedState nativeScope nestedFixture.places nestedFixture.requests profiles :=
  fun _ _ _ _ _ _ field => field = .free

private abbrev nestedScope (point : PUnit) := (nestedFixture.profiles point).1.val.1
private abbrev nestedReading (point : PUnit) := (nestedFixture.profiles point).1.val.2
private abbrev nestedRequests (point : PUnit) := nestedFixture.requests point (nestedFixture.profiles point).1
private abbrev nestedChecks (point : PUnit) := (nestedFixture.profiles point).2
private abbrev nestedReify := nestedReifyFamily nestedFixture.profiles

private def nestedPlans : Plans earlier nestedScope nestedReading nestedRequests nestedChecks nestedReify :=
  fun _ => .retained ⟨.free, rfl, fun _ same => same⟩ (.omitted .done)

private theorem nested_methods_read :
    readMethods inheritedState nativeScope nestedFixture.places nestedFixture.requests nestedFixture.profiles nestedReader =
      some nestedSelected := by
  let read := readMethods inheritedState nativeScope nestedFixture.places nestedFixture.requests nestedFixture.profiles nestedReader
  have found : read.isSome := (SignatureOutputGeneratedGuardDriver.readMethods_iff _ _ _ _ _ _).mpr
    fun point => Option.isSome_of_eq_some (nested_reader_replays point)
  let packet := read.get found
  have exactRead : read = some packet := (Option.some_get found).symm
  exact exactRead.trans (congrArg some (funext fun point =>
    Option.some.inj ((SignatureOutputGeneratedGuardDriver.readMethods_exact _ _ _ _ _ _ exactRead point).symm.trans
      (nested_reader_replays point))))

private def nestedPrepared :
    PreparedWithMethod inheritedState nativeScope nestedFixture.places nestedFixture.requests nestedFixture.profiles
      nestedReader nestedReify :=
  ⟨nestedPlans, SignatureOutputGuardAssembly.inferPlans_replay _ _ _ _ _ _ nestedPlans, nestedSelected, nested_methods_read⟩

private def nestedNamed :
    NamedPlans earlier nestedScope nestedReading nestedRequests nestedChecks nestedReify nestedPlans :=
  fun address => by
    cases address <;> exact ⟨.extend .empty (fun _ => none), .extend .empty (fun _ => .absent)⟩

private theorem nested_pointwise : nestedPrepared.OriginalPrefixes nestedNamed := by
  intro point
  cases point
  refine ⟨⟨none, .absent⟩, ?_, rfl⟩
  intro impossible
  cases impossible

private abbrev nestedFresh := Allocated.checked (Token := Unit) nestedExpanded

private abbrev nestedRawRead :=
  SignatureOutputGuardAssembly.freshRead earlier nestedScope nestedReading nestedRequests
    nestedChecks nestedReify nestedPlans nestedSymbolic nestedNamed

private theorem inherited_unguarded_tree {arity : Arity sorts}
    (caller : Signature.Context nestedHeaders.signature arity) {i d}
    (body : Signature.Code earlier.signature arity.scope i d) :
    SignatureNestedInheritedGuardLicensing.Requirements earlier nestedFresh caller body := by
  induction body with
  | var _ => exact True.intro
  | restrict _ _ child => exact child
  | project _ _ child => exact child
  | apply operation _ children => exact ⟨children, fun guard => (earlier_guard_empty operation guard).elim⟩

private theorem nested_method_licensed : nestedPrepared.UpperLicenses nestedNamed := by
  intro point
  let packet := nestedPacket point
  let scope := SignatureOutputGuardAssembly.joinedScope earlier nestedScope nestedReading nestedRequests
    nestedChecks nestedReify nestedPlans nestedSymbolic nestedNamed
  let caller := scope.domains.context (Allocated.appendedOp nestedExpanded earlier.compiled.headers
    (nestedPairing point).beta)
  exact (SignatureNestedInheritedGuardLicensing.widenAt_licensed_iff earlier nestedFresh nestedPrepared.additions
    nestedRawRead caller packet.grade packet.oldBody).mpr (inherited_unguarded_tree caller packet.oldBody.code)

private theorem nestedLicense :
    SignatureOutputGuardAssembly.Licenses earlier nestedScope nestedReading nestedRequests nestedChecks
      nestedReify nestedPlans nestedSymbolic nestedNamed :=
  ⟨SignatureOutputGuardAssembly.prefixes_of_original earlier nestedScope nestedReading nestedRequests
    nestedChecks nestedReify nestedPlans nestedSymbolic nestedNamed nested_pointwise, nested_method_licensed⟩

private abbrev nestedEvidence :=
  SignatureOutputGuardAssembly.admission earlier nestedScope nestedReading nestedRequests nestedChecks
    nestedReify nestedPlans nestedSymbolic nestedNamed nestedLicense

private abbrev nestedRuntime := SignatureOutputGeneratedGuardDriver.expandedRuntime inheritedState nativeScope
  nestedFixture.places nestedFixture.requests nestedFixture.profiles nestedFixture.provided

private def nestedCompanion : CompanionWithOutput nestedFixture.beta :=
  Classical.choice (CompanionWithOutput.available nestedFixture.beta (fun _ => rfl) (fun _ => rfl))

private def nestedInstalled : SignatureOutputComputationAppend.Installed nestedRuntime nestedPrepared.additions :=
  ⟨nestedEvidence, fun address => by
    cases address with
    | inl point => exact nestedFixture.reading
    | inr point => exact nestedCompanion.reading⟩

private def nestedAssembly :
    SignatureOutputGeneratedGuardDriver.AcceptedWithInheritedMethods inheritedState nativeScope nestedFixture.places
      nestedFixture.requests nestedFixture.provided nestedReifyFamily printing rfl :=
  ⟨_, (Option.some_get nestedFixture.declares).symm, nestedFixture.profiles,
    nestedFixture.profiles_replayed, nestedPrepared, nestedInstalled⟩

/-- Compile the written nested successor as a beta method inside the
    decoded declaration, retaining the recursive read on acceptance. -/
theorem written_nested_inherited_compiles :
    SignatureOutputGeneratedGuardDriver.compileWithInheritedMethods inheritedState nativeScope nestedFixture.places
      nestedFixture.requests nestedFixture.provided nestedReifyFamily printing rfl = some nestedAssembly :=
  SignatureOutputGeneratedGuardDriver.compileWithInheritedMethods_replay _ _ _ _ _ _ _ _ nestedAssembly

/-- The retained outer certificate reads the output of the original
    inner call, so its actual unary input is eight. -/
theorem native_nested_outer_input :
    inheritedState.rows.input (nestedOriginal.certificate.row inheritedFull).val (Sum.inr PUnit.unit) = (8 : Nat) := by
  let slot : Slot nestedOriginal.selected.val := Sum.inr PUnit.unit
  obtain ⟨source, found, operand⟩ := nestedOriginal.certificate.typed slot
  have actual := congrArg (fun output => output.bind Value.eraseCore) native_inherited_call_reads
  change (inheritedRead context inheritedLocals inheritedCall).bind Value.eraseCore = some source at found
  have same : source = nativeNat context 8 := Option.some.inj (found.symm.trans actual)
  subst source
  have seen := (inheritedEnv.host context).read_exact _ _ |>.mpr operand
  change ordinaryNativeRead context (d := 0) (nativeNat context 8) = some _ at seen
  have eight := Option.some.inj (seen.symm.trans (native_read_literal 8))
  exact ((nestedOriginal.certificate.row inheritedFull).property slot).trans eight

private theorem inner_code_unique (point : BetaSites nestedSites)
    {returned : Symbolic earlier.compiled.headers (nestedNames point) () 0}
    (actual : SignatureIntrinsicBoundaries.Compiles earlier.compiled.headers (nestedNames point) inheritedRegistry
      nestedOldHeads (structural printing (nestedNames point)) (nestedLocals point) inheritedCall returned) :
    returned.code = (rawInner point).code := by
  cases actual with
  | call chosen seen children proven =>
    have same : chosen = resolvedSuccessor := Option.some.inj (seen.symm.trans rfl)
    subst chosen
    change Signature.Code.apply resolvedSuccessor.val (fun slot => (children slot).code) =
      Signature.Code.apply resolvedSuccessor.val (fun slot => (innerOperands point slot).code)
    apply congrArg (Signature.Code.apply resolvedSuccessor.val)
    funext slot
    rcases slot with absent | marked
    · exact absent.elim
    · cases marked
      have source := proven (Sum.inr PUnit.unit)
      have agrees : children (Sum.inr PUnit.unit) = (nestedLocal point).2.2 := by
        cases source with
        | localVar read =>
          have same := Option.some.inj (Option.some.inj (read.symm.trans (nested_local_found point)))
          exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj same).2)).2
        | extension supported extra => exact extra.elim
      exact congrArg Symbolic.code agrees
  | extension supported extra => exact extra.elim

private def nestedBetaIndex : BetaSites nestedSites := ⟨PUnit.unit, True.intro⟩
private abbrev nestedBetaAddress : CompanionAddresses nestedSites := .inl PUnit.unit
private abbrev nestedLowerAddress : CompanionAddresses nestedSites := .inr nestedBetaIndex

private abbrev nestedOldOp :=
  Table.oldTyped oldTable (Allocated.table (Token := Unit) nestedExpanded) sortNames earlier.compiled.headers
    nestedFresh oldOp
private abbrev nestedActualOp := nestedInstalled.batch.operation nestedBetaAddress
private abbrev nestedSlot : (nestedHeaders.signature.head nestedActualOp).inputs.scope.Variable :=
  Sum.inr PUnit.unit

private def leafArguments (slot : (nestedHeaders.signature.head nestedOldOp).inputs.scope.Variable) :
    Signature.Code nestedHeaders.signature (nestedHeaders.signature.head nestedActualOp).inputs.scope
      ((nestedHeaders.signature.head nestedOldOp).inputs.scope.sort slot)
      ((nestedHeaders.signature.head nestedOldOp).inputs.scope.cube slot) := by
  rcases slot with absent | marked
  · exact absent.elim
  · cases marked
    exact .var nestedSlot

private def outerArguments (slot : (nestedHeaders.signature.head nestedOldOp).inputs.scope.Variable) :
    Signature.Code nestedHeaders.signature (nestedHeaders.signature.head nestedActualOp).inputs.scope
      ((nestedHeaders.signature.head nestedOldOp).inputs.scope.sort slot)
      ((nestedHeaders.signature.head nestedOldOp).inputs.scope.cube slot) := by
  rcases slot with absent | marked
  · exact absent.elim
  · cases marked
    exact .apply nestedOldOp leafArguments

/-- Both nodes in the generated upper boundary refer to the same old
    registered operation, with the retained variable at the innermost slot. -/
theorem written_nested_old_calls :
    (nestedSymbolic nestedBetaIndex).code = .apply nestedOldOp outerArguments := by
  let packet := nestedPacket nestedBetaIndex
  change (widen nestedFresh packet.oldBody).code = _
  change Signature.Code.apply nestedOldOp (fun slot => (widen nestedFresh (packet.children slot).body).code) = _
  apply congrArg (Signature.Code.apply nestedOldOp)
  funext slot
  rcases slot with absent | marked
  · exact absent.elim
  · cases marked
    have inner := inner_code_unique nestedBetaIndex (packet.children (Sum.inr PUnit.unit)).derives
    have widened := congrArg (OperationReindex.code nestedHeaders.signature (Sum.inl : earlier.Root → earlier.Root ⊕ _)) inner
    exact widened.trans (by
      change Signature.Code.apply nestedOldOp (fun slot => (widen nestedFresh (innerOperands nestedBetaIndex slot)).code) = _
      apply congrArg (Signature.Code.apply nestedOldOp)
      funext slot
      rcases slot with absent | marked
      · exact absent.elim
      · cases marked
        rfl)

theorem written_nested_old_tag :
    nestedHeaders.names.lookup (Sum.inl (2 : Nat), []) = some nestedOldOp :=
  rfl

private abbrev nestedStage := nestedInstalled.step.next.compiled
private abbrev nestedSeed := nestedInstalled.seed earlierSuccessors
private abbrev nestedRows := nestedInstalled.freeRows earlierSuccessors
private abbrev nestedCarrier := (nestedStage.Free nestedSeed).carrier ()
private abbrev nestedUnit := (nestedInstalled.unit earlierSuccessors).component ()
private abbrev nestedFreeBeta := nestedInstalled.generatedRow earlierSuccessors nestedBetaAddress PUnit.unit

private abbrev nestedDomains :=
  SignatureOutputGuardAssembly.expandedPlans earlier nestedScope nestedReading nestedRequests nestedChecks
    nestedReify nestedPlans
private abbrev nestedRawDomains := SignatureAppendedDomainAssembly.rawDomains earlier nestedExpanded nestedDomains
private abbrev nestedDomainsRead :=
  SignatureOutputGuardAssembly.domainsRead earlier nestedScope nestedReading nestedRequests nestedChecks
    nestedReify nestedPlans nestedSymbolic nestedNamed

private abbrev nestedIdentity : nestedStage.scope.direct.Cell :=
  SignatureAppendedComputationGuards.freshName earlier nestedExpanded nestedPairing nestedSpell nestedSymbolic
    nestedRawDomains nestedDomainsRead nestedBetaIndex

private theorem nested_subject : nestedStage.written.cell nestedIdentity = nestedInstalled.batch.operation nestedBetaAddress :=
  SignatureAppendedComputationGuards.fresh_subject earlier nestedExpanded nestedPairing nestedSpell nestedSymbolic
    nestedRawDomains nestedDomainsRead nestedBetaIndex

private theorem nested_degree : nestedStage.written.dimension nestedIdentity = 0 :=
  SignatureAppendedComputationGuards.fresh_dimension earlier nestedExpanded nestedPairing nestedSpell nestedSymbolic
    nestedRawDomains nestedDomainsRead nestedBetaIndex

private theorem nested_upper_code :
    HEq ((nestedStage.written.identity nestedIdentity).endpoint true) (nestedSymbolic nestedBetaIndex).code := by
  have compare :
      ∀ {first next : (d : Nat) × DeclarativeRaw.Named.Cell Nat nestedHeaders.names d},
        first = next → ∀ (start : first.2.Checked) (finish : next.2.Checked),
          HEq start finish → HEq (start.ends true).code (finish.ends true).code := by
    rintro _ _ rfl first next same
    obtain rfl := eq_of_heq same
    rfl
  exact compare
    (SignatureAppendedComputationGuards.fresh_named_cell earlier nestedExpanded nestedPairing nestedSpell nestedSymbolic
      nestedRawDomains nestedDomainsRead nestedBetaIndex)
    (nestedStage.scope.cells nestedIdentity)
    (SignatureAppendedComputationGuards.checkedCell earlier nestedExpanded (nestedPairing nestedBetaIndex)
      (nestedSpell nestedBetaIndex) (nestedSymbolic nestedBetaIndex))
    (SignatureAppendedComputationGuards.fresh_cell_exact earlier nestedExpanded nestedPairing nestedSpell nestedSymbolic
      nestedRawDomains nestedDomainsRead nestedBetaIndex)

private theorem nested_companion_meaning :
    nestedRuntime.interpretation nestedLowerAddress nestedCompanion.reading =
      nestedCompanion.companionInterpretation nestedFixture.checked.interpretation := by
  rfl

private theorem nested_beta_meaning :
    nestedRuntime.interpretation nestedBetaAddress nestedFixture.reading = nestedFixture.checked.interpretation := by
  rfl

/-- The lower signed face is the actual free row output of the
    automatically generated reflexive companion. -/
theorem written_nested_lower_is_companion :
    nestedCarrier.restrict (nestedInstalled.observedOutput earlierSuccessors nestedBetaAddress PUnit.unit)
      (CubeSub.close false) = nestedInstalled.observedOutput earlierSuccessors nestedLowerAddress PUnit.unit := by
  have faces := nestedInstalled.observedOutput_beta_faces earlierSuccessors nestedBetaAddress PUnit.unit
    nestedFixture.beta rfl nestedCompanion
  have replay := nestedInstalled.observedOutput_exact earlierSuccessors nestedLowerAddress PUnit.unit
  change nestedInstalled.observedOutput earlierSuccessors nestedLowerAddress PUnit.unit =
    nestedUnit.apply (nestedCompanion.reading.evaluate
      (nestedRuntime.interpretation nestedLowerAddress nestedCompanion.reading) PUnit.unit) at replay
  have lower := replay.trans (congrArg (fun meaning => nestedUnit.apply
    (nestedCompanion.reading.evaluate meaning PUnit.unit)) nested_companion_meaning)
  have first := faces.1
  change nestedCarrier.restrict (nestedInstalled.observedOutput earlierSuccessors nestedBetaAddress PUnit.unit)
    (CubeSub.close false) = nestedUnit.apply (nestedCompanion.reading.evaluate
      (nestedCompanion.companionInterpretation (nestedRuntime.interpretation nestedBetaAddress nestedFixture.reading))
      PUnit.unit) at first
  exact (first.trans (congrArg (fun meaning => nestedUnit.apply
    (nestedCompanion.reading.evaluate (nestedCompanion.companionInterpretation meaning) PUnit.unit))
    nested_beta_meaning)).trans lower.symm

private theorem native_nested_operation :
    nestedOriginal.selected.val = oldOp :=
  (congrArg (fun selected : Resolved inheritedRegistry 2 [] => selected.val) native_nested_branch_exact).trans rfl

/-- Keep the actual outer supplier row, transported to the exact old tag
    that the source resolver selected. -/
private def nativeOuterRow : earlierSuccessors.Row oldOp :=
  cast (congrArg (fun operation => earlierSuccessors.Row operation) native_nested_operation)
    (nestedOriginal.certificate.row inheritedFull).val

private theorem old_row_input_retag {operation : earlier.signature.Operation}
    (same : operation = oldOp) (row : earlierSuccessors.Row operation) :
    earlierSuccessors.input (cast (congrArg (fun selected => earlierSuccessors.Row selected) same) row)
      (Sum.inr PUnit.unit) = earlierSuccessors.input row (Sum.inr PUnit.unit) := by
  subst operation
  rfl

private theorem native_outer_row_reads :
    earlierSuccessors.input nativeOuterRow (Sum.inr PUnit.unit) = (8 : Nat) :=
  (old_row_input_retag native_nested_operation (nestedOriginal.certificate.row inheritedFull).val).trans native_nested_outer_input

private def nestedInnerSeed : nestedSeed.Row nestedOldOp :=
  (nestedInstalled.batch.original (nestedInstalled.step.seedRows earlierSuccessors)).row inheritedOldRow

private def nestedOuterSeed : nestedSeed.Row nestedOldOp :=
  (nestedInstalled.batch.original (nestedInstalled.step.seedRows earlierSuccessors)).row nativeOuterRow

private def nestedInnerFree : nestedRows.Row nestedOldOp :=
  (nestedStage.unitRows nestedSeed).row nestedInnerSeed

private def nestedOuterFree : nestedRows.Row nestedOldOp :=
  (nestedStage.unitRows nestedSeed).row nestedOuterSeed

private theorem nested_inner_output : nestedRows.output nestedInnerFree = nestedUnit.apply (8 : Nat) :=
  (nestedStage.unitRows nestedSeed).output (op := nestedOldOp) nestedInnerSeed

private theorem nested_outer_output : nestedRows.output nestedOuterFree = nestedUnit.apply (9 : Nat) :=
  ((nestedStage.unitRows nestedSeed).output (op := nestedOldOp) nestedOuterSeed).trans
    (congrArg (fun input : Nat => nestedUnit.apply (Nat.succ input)) native_outer_row_reads)

set_option maxHeartbeats 1100000 in
private theorem nested_checked_upper {op : nestedHeaders.signature.Operation} {dimension : Nat}
    (path : Signature.IdentityConstructor nestedHeaders.signature op dimension)
    (subject : op = nestedActualOp) (degree : dimension = 0)
    (cap : HEq (path.endpoint true) (nestedSymbolic nestedBetaIndex).code)
    (licensed : let actual : nestedRows.Row op := subject.symm ▸ nestedFreeBeta
      DemandTerm.Eval nestedRows (fun slot => nestedRows.input actual slot) ((path.endpoint true).lower chain)
        (((nestedStage.Free nestedSeed).carrier _).restrict (nestedRows.output actual) (path.face true))) :
    nestedCarrier.restrict (nestedInstalled.observedOutput earlierSuccessors nestedBetaAddress PUnit.unit)
      (CubeSub.close true) = nestedRows.output nestedOuterFree := by
  subst op
  subst dimension
  let env := fun slot => nestedRows.input nestedFreeBeta slot
  change DemandTerm.Eval nestedRows env ((path.endpoint true).lower chain)
    (nestedCarrier.restrict (nestedInstalled.observedOutput earlierSuccessors nestedBetaAddress PUnit.unit)
      (CubeSub.close true)) at licensed
  rw (config := { transparency := .default }) [eq_of_heq cap, written_nested_old_calls] at licensed
  have innerInput : nestedRows.input nestedInnerFree (Sum.inr PUnit.unit) = nestedUnit.apply (7 : Nat) :=
    (nestedStage.unitRows nestedSeed).input (op := nestedOldOp) nestedInnerSeed (Sum.inr PUnit.unit)
  have betaInput : env nestedSlot = nestedUnit.apply (7 : Nat) :=
    ((nestedInstalled.generated_exact earlierSuccessors nestedBetaAddress PUnit.unit).1 nestedSlot).trans
      (congrArg nestedUnit.apply (written_input_is_seven nestedFixture))
  have outerInput : nestedRows.input nestedOuterFree (Sum.inr PUnit.unit) = nestedUnit.apply (8 : Nat) :=
    ((nestedStage.unitRows nestedSeed).input (op := nestedOldOp) nestedOuterSeed (Sum.inr PUnit.unit)).trans
      (congrArg nestedUnit.apply native_outer_row_reads)
  have inner : DemandTerm.Eval nestedRows env ((Signature.Code.apply nestedOldOp leafArguments).lower chain)
      (nestedRows.output nestedInnerFree) :=
    DemandTerm.Eval.call (records := nestedRows) (op := nestedOldOp) _ nestedInnerFree (fun slot => by
      rcases slot with absent | marker
      · exact absent.elim
      · cases marker
        exact (betaInput.trans innerInput.symm) ▸ DemandTerm.Eval.var (records := nestedRows) (env := env) nestedSlot)
  exact TargetEvaluation.unique nestedRows _ (nestedStage.free_full nestedSeed).functional _ licensed
    (DemandTerm.Eval.call (records := nestedRows) (op := nestedOldOp) _ nestedOuterFree (fun slot => by
      rcases slot with absent | marker
      · exact absent.elim
      · cases marker
        exact (nested_inner_output.trans outerInput.symm) ▸ inner))

/-- The accepted recursive guard selects the original outer row in the
    free model after evaluating the retained argument through the inner one. -/
theorem written_nested_upper_is_original_row :
    nestedCarrier.restrict (nestedInstalled.observedOutput earlierSuccessors nestedBetaAddress PUnit.unit)
      (CubeSub.close true) = nestedRows.output nestedOuterFree := by
  apply nested_checked_upper (nestedStage.written.identity nestedIdentity) nested_subject nested_degree nested_upper_code
  exact (nestedStage.original_endpoint nestedRows (nestedStage.free_is_source_model nestedSeed) nestedIdentity true
    (nested_subject.symm ▸ nestedFreeBeta)).2

theorem written_nested_upper_is_nine :
    nestedCarrier.restrict (nestedInstalled.observedOutput earlierSuccessors nestedBetaAddress PUnit.unit)
      (CubeSub.close true) = nestedUnit.apply (9 : Nat) :=
  written_nested_upper_is_original_row.trans nested_outer_output

end NestedInheritedMethod

section GeneratedInheritedJArgument

open ConstructorIdentityIntegration

private theorem named_nat_value {Γ : Context.{0}} {degree : Nat}
    (value : (Russell.decodeFibrant (naturalCode Γ)).family.total.At degree) :
    HEq ((SignatureInferredResultRealization.projection PresheafNat.natKan Γ).apply value) value.2 :=
  (SignatureInferredResultRealization.ambient PresheafNat.naturals PresheafNat.natKan).family.realizedMap_value
    (MemberInput.terminalMap Γ) (MemberInput.local_agrees _) value

private def motiveProjection {Γ : Context.{0}} {code : Map Γ russellUniverse.{0}}
    (agrees : code = naturalCode Γ) : Map (Russell.decodeFibrant code).family.total PresheafNat.naturals :=
  cast (congrArg (fun type => Map (Russell.decodeFibrant type).family.total PresheafNat.naturals) agrees.symm)
    (SignatureInferredResultRealization.projection PresheafNat.natKan Γ)

private theorem motive_value {Γ : Context.{0}} {code : Map Γ russellUniverse.{0}}
    (agrees : code = naturalCode Γ) {degree : Nat} (value : (Russell.decodeFibrant code).family.total.At degree) :
    HEq ((motiveProjection agrees).apply value) value.2 := by
  subst code
  exact named_nat_value value

private theorem section_transport_value {Γ : Context.{0}} {first next : Fibrant.{1,0} Γ}
    (same : first = next) (member : SectionAt first) {degree : Nat} (point : Γ.At degree) :
    HEq (((cast (congrArg SectionAt same) member : SectionAt next).term.name.apply point).2)
      (member.term.name.apply point).2 := by
  cases same
  rfl

private theorem member_transport_value {Γ : Context.{0}} {first next : Map Γ russellUniverse.{0}}
    (same : first = next) (member : MemberAt first) {degree : Nat} (point : Γ.At degree) :
    HEq (((same ▸ member : MemberAt next).term.name.apply point).2)
      (member.term.name.apply point).2 := by
  cases same
  rfl

private theorem decoded_map_value {Γ Δ : Context.{0}} (change : Map Δ Γ) (code : Map Γ russellUniverse.{0})
    {degree : Nat} (value : (Russell.decodeFibrant (change.thenMap code)).family.total.At degree) :
    HEq (((SignatureLexical.decodedMap change code).value.apply value).2) value.2 := by
  unfold SignatureLexical.decodedMap
  exact Displayed.realizedMap_value _ _ _ value

private abbrev bareBeta := successorBeta (.localVar 1) 7 rfl

private def selectedJ : CompanionWithOutput bareBeta :=
  Classical.choice (CompanionWithOutput.available bareBeta (fun _ => rfl) (fun _ => rfl))

private abbrev actualJ : Occurrence inheritedRegistry :=
  .j (.localVar 0) (.localVar 2) (.localVar 1) (.localVar 0) (.refl (.localVar 0))

private abbrev selectedJRead :
    ReadingWithOutput inheritedEnv inheritedExternal inheritedFull inheritedSupplier inheritedAdapter inheritedOutput
      inheritedLocals actualJ :=
  selectedJ.reading

private abbrev selectedInputs := selectedJ.checked.inputs
private abbrev selectedKernel := selectedJ.checked.kernel
private abbrev selectedCode := selectedInputs.motiveJudgement.atArguments selectedKernel.arguments.identity

private abbrev selectedMember : MemberAt selectedCode :=
  cast (congrArg SectionAt (Expr.result_type selectedInputs.motiveJudgement selectedKernel.arguments)) selectedKernel.sectionAt

private theorem local_refl_code :
    inheritedBinder.refl.thenMap inheritedMotiveName.name = naturalCode context :=
  inherited_method_type

private theorem selected_code :
    selectedCode = naturalCode context := by
  have argument := congrArg (fun points => selectedInputs.motiveJudgement.atArguments points.identity) selectedJ.canonical
  have read := congrArg (fun checked => checked.binder.refl.thenMap checked.motiveJudgement.code) selectedJ.sameInputs
  exact argument.trans (read.trans
    ((congrArg inheritedBinder.refl.thenMap (Classical.choose_spec (successor_motive_exists 7)).2).trans local_refl_code))

private theorem selected_motive :
    selectedJRead.motive.code = naturalCode selectedJRead.binder.scope := by
  have helper (inputs : InputsWithOutput inheritedRegistry inheritedEnv inheritedExternal inheritedFull inheritedSupplier
      inheritedAdapter inheritedOutput context inheritedLocals (.localVar 0) (.localVar 2) (.localVar 1))
      (agrees : inputs = bareBeta.inputs) :
      inputs.motiveJudgement.code = naturalCode inputs.binder.scope := by
    subst inputs
    exact (Classical.choose_spec (successor_motive_exists 7)).2.trans
      (SignatureInferredResultRealization.code_reindex PresheafNat.natKan inheritedBinder.forget)
  exact helper selectedInputs selectedJ.sameInputs

private theorem bare_motive :
    bareBeta.inputs.motiveJudgement.code = naturalCode bareBeta.inputs.binder.scope :=
  (Classical.choose_spec (successor_motive_exists 7)).2.trans
    (SignatureInferredResultRealization.code_reindex PresheafNat.natKan inheritedBinder.forget)

private theorem selected_result_at (parameter : context.At 0) :
    let member : MemberAt (naturalCode context) := selected_code ▸ selectedMember
    (SignatureInferredResultRealization.projection PresheafNat.natKan context).apply (member.term.name.apply parameter) =
      selectedJRead.evaluate (motiveProjection selected_motive) parameter := by
  let member : MemberAt (naturalCode context) := selected_code ▸ selectedMember
  have observed := named_nat_value (member.term.name.apply parameter)
  have converted := member_transport_value selected_code selectedMember parameter
  have sectionCast :=  section_transport_value (Expr.result_type selectedInputs.motiveJudgement selectedKernel.arguments)
    selectedKernel.sectionAt parameter
  have projected : HEq (selectedKernel.sectionAt.term.name.apply parameter).2
      (selectedKernel.expression.compile.code.execute.apply parameter).2 := by
    have exactChart := selectedKernel.section_projects parameter
    rw [← exactChart]
    rfl
  have decoded := motive_value selected_motive (selectedKernel.expression.compile.code.execute.apply parameter)
  exact eq_of_heq (observed.trans (converted.trans (sectionCast.trans (projected.trans decoded.symm))))

private theorem bare_method_at (parameter : context.At 0) :
    (motiveProjection bare_motive).apply (bareBeta.inputs.motiveJudgement.method.apply parameter) = (7 : Nat) := by
  let original := SignatureInferredResultRealization.name PresheafNat.natKan
    ((nativeParameter context).thenMap (nameMap (context := PresheafNat.naturals) (d := 0) (7 : Nat)))
  obtain ⟨code, supplied, converted, source, nativeRead, projected⟩ :=
    SignatureOutputRetainedMethod.prepared_method_reads nativeIdentity inheritedMotiveName (nativeNat context 7)
      bareBeta.inputs.preparedRead
  change Synthesized.member (naturalCode context) original = .member code supplied at source
  have captured := Synthesized.member.inj source
  obtain ⟨rfl, name⟩ := captured
  have exactMember : original = supplied := eq_of_heq name
  subst supplied
  obtain ⟨checked, rfl⟩ := (nativeIdentity.member_eq_some original converted).mp nativeRead
  have read := motive_value bare_motive (bareBeta.inputs.motiveJudgement.method.apply parameter)
  have weakened : HEq (bareBeta.inputs.motiveJudgement.method.apply parameter).2
      (((nativeIdentity.sound checked ▸ original :
        MemberAt (inheritedBinder.refl.thenMap bareBeta.inputs.motiveJudgement.code)).term.name.apply parameter).2) := by
    rw [← projected]
    exact decoded_map_value inheritedBinder.refl _ _
  have keeps := member_transport_value (nativeIdentity.sound checked) original parameter
  have observed := named_nat_value (original.term.name.apply parameter)
  have literalReads :
      (SignatureInferredResultRealization.projection PresheafNat.natKan context).apply (original.term.name.apply parameter) =
        (7 : Nat) := by
    have names := SignatureInferredResultRealization.named_result_reads PresheafNat.natKan (nativeParameter context) (7 : Nat)
    exact congrArg (fun read : Map context PresheafNat.naturals => read.apply parameter) names
  exact (eq_of_heq (read.trans (weakened.trans (keeps.trans observed.symm)))).trans literalReads

private theorem companion_projection_exact :
    selectedJ.companionInterpretation (motiveProjection bare_motive) = motiveProjection selected_motive := by
  let transport
      (input : InputsWithOutput inheritedRegistry inheritedEnv inheritedExternal inheritedFull inheritedSupplier
        inheritedAdapter inheritedOutput context inheritedLocals (.localVar 0) (.localVar 2) (.localVar 1))
      (same : input = bareBeta.inputs)
      (known : input.motiveJudgement.code = naturalCode input.binder.scope) :
      cast (congrArg (fun accepted : InputsWithOutput inheritedRegistry inheritedEnv inheritedExternal inheritedFull
        inheritedSupplier inheritedAdapter inheritedOutput context inheritedLocals (.localVar 0) (.localVar 2) (.localVar 1) =>
          Map accepted.motiveJudgement.family.family.total PresheafNat.naturals) same.symm)
        (motiveProjection bare_motive) = motiveProjection known := by
    subst input
    rfl
  exact transport selectedInputs selectedJ.sameInputs selected_motive

private theorem selected_j_at_seven (parameter : context.At 0) :
    selectedJRead.evaluate (motiveProjection selected_motive) parameter = (7 : Nat) := by
  have faces := selectedJ.evaluated_faces (motiveProjection bare_motive) parameter
  exact (congrArg (fun meaning => selectedJRead.evaluate meaning parameter) companion_projection_exact.symm).trans
    (faces.1.symm.trans (faces.2.trans (bare_method_at parameter)))

theorem native_selected_j_reads_seven :
    (inheritedEnv.host context).read (i := ()) (d := 0) selectedJ.checked.kernel.output = some (7 : Nat) := by
  classical
  let present : Nonempty (context.At 0) := ⟨betaSite.parameter.2⟩
  change ordinaryNativeRead context (d := 0) selectedJ.checked.kernel.output = _
  unfold ordinaryNativeRead
  rw [dite_eq_left present]
  let point := Classical.choice present
  apply (nativeNatChart.read_exact nativeIdentity point selectedJ.checked.kernel.output 7).mpr
  exact ⟨selected_code, (selected_result_at point).trans (selected_j_at_seven point)⟩

private abbrev calledOperands (op : Resolved inheritedRegistry 2 []) (_ : Slot op.val) : Raw inheritedRegistry :=
  actualJ.raw

private abbrev actualCalledMethod : Raw inheritedRegistry := .call 2 [] calledOperands

private theorem native_j_erases :
    selectedJRead.lexicalValue.eraseCore = some selectedKernel.output :=
  congrArg Value.eraseCore selectedJ.checked.exactOutput.symm

/-- Read the actual J child at its original slot before the inherited
    successor chooses a row. -/
theorem native_call_with_j_reads :
    inheritedRead context inheritedLocals actualCalledMethod = some (.core (nativeNat context 8)) := by
  apply checked_successor_from_observation 7 calledOperands
  intro slot
  let observe := (inheritedEnv.host context).read (i := ()) (d := 0)
  have childRead := congrArg (fun read => (read.bind Value.eraseCore).bind observe) selectedJRead.lexical_exact
  have erases := congrArg (fun read => read.bind observe) native_j_erases
  exact childRead.trans (erases.trans native_selected_j_reads_seven)

private abbrev inheritedJFixture : WrittenSuccessor := ⟨actualCalledMethod, 8, native_call_with_j_reads⟩

private abbrev calledMethodPosition : Position inheritedJFixture.root actualCalledMethod :=
  .descend inheritedJFixture.place.position .betaMethod

private abbrev relativeCallArgument : Position actualCalledMethod actualJ.raw :=
  .descend .here (.callArgument resolvedSuccessor rfl (Sum.inr PUnit.unit))

private abbrev actualJPosition : Position inheritedJFixture.root actualJ.raw :=
  .descend calledMethodPosition (.callArgument resolvedSuccessor rfl (Sum.inr PUnit.unit))

theorem inherited_j_argument_native_location :
    SignatureOutputDeclarationScope.locateComputation inheritedRegistry inheritedEnv inheritedExternal inheritedFull
      inheritedSupplier inheritedOutput nativeScope inheritedJFixture.place.declaration actualJPosition =
        some ⟨nativeScope, selectedJRead⟩ := by
  unfold SignatureOutputDeclarationScope.locateComputation
  change (some nativeScope).bind _ = _
  let stamp (read : ReadingWithOutput inheritedEnv inheritedExternal inheritedFull inheritedSupplier
      inheritedAdapter inheritedOutput inheritedLocals actualJ) :
      ScopedReading (external := inheritedExternal) (full := inheritedFull) (supplier := inheritedSupplier)
        (output := inheritedOutput) actualJ := ⟨nativeScope, read⟩
  exact congrArg (Option.map stamp)
    (readWithOutput_replay inheritedEnv inheritedExternal inheritedFull inheritedSupplier inheritedAdapter inheritedOutput
      inheritedLocals selectedJRead)

private def callLocations : Bool → SignatureOutputDeclarationAppend.Location inheritedState (registry := inheritedRegistry) inheritedJFixture.written
  | false => inheritedJFixture.place
  | true => ⟨inheritedJFixture.root, inheritedJFixture.place.declaration, actualJ, actualJPosition⟩

private abbrev CallLocation (index : Bool) :=
  Located inheritedState (environment := inheritedEnv) (external := inheritedExternal)
    (full := inheritedFull) (supplier := inheritedSupplier) (output := inheritedOutput) nativeScope callLocations index

private def exactCallPlace : (index : Bool) → CallLocation index
  | false => ⟨inheritedJFixture.located, inheritedJFixture.location_replays⟩
  | true => ⟨⟨nativeScope, selectedJRead⟩, inherited_j_argument_native_location⟩
private def ordinaryJChart : SignatureInferredResultSorts.Candidate sortNames natDiagram selectedJRead.binder.scope :=
  ⟨(), (), rfl, naturalCode _, SignatureInferredResultRealization.projection PresheafNat.natKan _⟩

private def childRequest : Request sortNames natDiagram Nat nativeScope selectedJRead :=
  ⟨⟨0, PUnit.unit⟩, Labels.numeric, classify, retain, sortEq, [ordinaryJChart]⟩

private theorem child_result_found : ∃ result, childRequest.readSort = some result := by
  have accepted := (SignatureInferredResultSorts.resolve_iff nativeIdentity selectedJRead.motive.code
    sortEq childRequest.catalog).mpr ?_
  · exact ⟨_, (Option.some_get accepted).symm⟩
  · exact ⟨ordinaryJChart, List.mem_singleton_self _, selected_motive, fun other found _ =>
      congrArg SignatureInferredResultSorts.Candidate.sort (List.mem_singleton.mp found)⟩

private def childChecked : childRequest.Checked :=
  ⟨inheritedJFixture.trace, SignatureInferredParameters.infer_replay Labels.numeric sortNames nativeScope classify retain
      inheritedJFixture.trace, Classical.choose child_result_found, Classical.choose_spec child_result_found⟩

private def callRequests (index : Bool) (located : CallLocation index) :
    Request sortNames natDiagram Nat located.val.1 located.val.2 := by
  have same := Located.unique inheritedState nativeScope callLocations (exactCallPlace index) located
  subst located
  cases index
  · exact inheritedJFixture.request
  · exact childRequest

private theorem callProvides (index : Bool) (located : CallLocation index) :
    (callRequests index located).ProvidesInputs := by
  have exactScope := Located.unique inheritedState nativeScope callLocations (exactCallPlace index) located
  subst located
  cases index
  · change inheritedJFixture.request.ProvidesInputs
    exact inheritedJFixture.provides
  · change inheritedJFixture.request.ProvidesInputs
    exact inheritedJFixture.provides

private def callProfiles : Profiles inheritedState nativeScope callLocations callRequests
  | false => ⟨exactCallPlace false, inheritedJFixture.checked⟩
  | true => ⟨exactCallPlace true, childChecked⟩

private theorem call_profile_reads :
    SignatureOutputDeclarationAppend.Exact.inferAll inheritedState nativeScope callLocations callRequests = some callProfiles :=
  SignatureOutputDeclarationAppend.Exact.inferAll_of_profiles _ _ _ _ callProfiles

private abbrev callSites :=
  SignatureOutputDeclarationAppend.Exact.sites inheritedState nativeScope callLocations callRequests callProfiles

private abbrev callParentIndex : BetaSites callSites := ⟨false, True.intro⟩

private theorem only_call_parent (point : BetaSites callSites) : point = callParentIndex := by
  apply Subtype.ext
  rcases point with ⟨index, isBeta⟩
  cases index
  · rfl
  · exact False.elim isBeta

private abbrev callExpanded := withCompanions callSites
private abbrev callFresh := Allocated.checked (Token := Unit) callExpanded
private abbrev callHeader := Allocated.appendedHeader (Token := Unit) callExpanded earlier.compiled.headers
private abbrev callPairs := generatedPair callSites

private abbrev callScopes (i : Bool) := (callProfiles i).1.val.1
private abbrev callReadings (i : Bool) := (callProfiles i).1.val.2
private abbrev calledRequests (i : Bool) := callRequests i (callProfiles i).1
private abbrev callChecks (i : Bool) := (callProfiles i).2

private abbrev callSpelling (point : BetaSites callSites) :=
  SignatureOutputGuardAssembly.spellings (Token := Unit) callScopes callReadings calledRequests callChecks point

private abbrev callNames (point : BetaSites callSites) :=
  SignatureAppendedComputationGuards.variables earlier callExpanded (callPairs point) (callSpelling point)

open SignatureIntrinsicBoundaries (Local)
open SignatureSymbolicClosures (Closure)
open SignatureNestedInheritedOperands (localEntry localTable_lookup)

private abbrev oldCallStack :=
  SignatureOutputClosureMethods.entriesAt (state := nativeScope) (inference := inheritedJFixture.request) printing
    callSites callParentIndex (callSpelling callParentIndex) inheritedJFixture.reading inheritedJFixture.checked rfl
    inheritedJFixture.provides none

private abbrev callStack := SignatureClosureWidening.stack callFresh oldCallStack

private abbrev callLocal : Local earlier.compiled.headers (callNames callParentIndex) :=
  localEntry (state := nativeScope) (request := inheritedJFixture.request) printing inheritedJFixture.checked
    callSites callParentIndex rfl (callSpelling callParentIndex) (Sum.inr PUnit.unit)

private theorem old_call_local :
    oldCallStack[1]? = some (some (.direct callLocal.2.2)) :=
  SignatureSymbolicClosures.captureStack_retained (fun _ => none) 1
    (localTable_lookup (state := nativeScope) (request := inheritedJFixture.request) printing inheritedJFixture.checked
      callSites callParentIndex rfl (callSpelling callParentIndex) 1 (Sum.inr PUnit.unit) rfl)

private theorem widened_call_local :
    callStack[1]? = some (some (.direct (SignatureNestedInheritedOperands.widen callFresh callLocal.2.2))) :=
  SignatureClosureWidening.stack_contains callFresh oldCallStack old_call_local

open SignatureLocatedMethodReader (CallAt)

private def callChildPacket :
    CallAt inheritedState printing nativeScope callLocations callRequests callProfiles callParentIndex
      (callSpelling callParentIndex) callStack true actualJ relativeCallArgument where
  routed := rfl
  arguments slot := by
    rcases slot with absent | marker
    · exact absent.elim
    · cases marker
      refine ⟨SignatureNestedInheritedOperands.widen callFresh callLocal.2.2, ?_⟩
      change (List.map (fun stored => stored.bind Closure.readback) callStack)[1]? = _
      exact List.getElem?_map.trans
        (congrArg (Option.map fun stored => stored.bind Closure.readback) widened_call_local)

private theorem call_j_packet_reads :
    SignatureLocatedMethodReader.readCall inheritedState printing nativeScope callLocations callRequests
      callProfiles callParentIndex (callSpelling callParentIndex) actualJ relativeCallArgument callStack =
        some ⟨true, callChildPacket⟩ := by
  apply SignatureLocatedMethodReader.readCall_replay_unique _ _ _ _ _ _ _ _ callChildPacket
  intro index found
  cases index
  · have mismatch := congrArg SignatureOutputDeclarationAppend.Location.source (found.symm.trans callChildPacket.routed)
    cases mismatch
  · rfl

private abbrev callChildSymbol :=
  callChildPacket.symbolic inheritedState printing nativeScope callLocations callRequests callProfiles callParentIndex
    (callSpelling callParentIndex) callStack true actualJ relativeCallArgument

private abbrev callChildLocal : Local callHeader (callNames callParentIndex) := ⟨(), 0, callChildSymbol⟩

private abbrev callResolve :=
  SignatureLocatedMethodReader.resolve inheritedState printing nativeScope callLocations callRequests
    callProfiles callParentIndex (callSpelling callParentIndex)

private theorem call_j_resolves :
    callResolve actualJ relativeCallArgument callStack = some callChildLocal := by
  let picked (found : SignatureLocatedMethodReader.LocatedCall inheritedState printing nativeScope callLocations callRequests
      callProfiles callParentIndex (callSpelling callParentIndex) actualJ relativeCallArgument callStack) :
      Local callHeader (callNames callParentIndex) :=
    ⟨_, _, found.2.symbolic inheritedState printing nativeScope callLocations callRequests callProfiles callParentIndex
      (callSpelling callParentIndex) callStack found.1 actualJ relativeCallArgument⟩
  exact congrArg (Option.map picked) call_j_packet_reads

private abbrev callBase :
    SignatureLocatedClosureDispatch.BaseReader callHeader (callNames callParentIndex) inheritedRegistry actualCalledMethod :=
  SignatureLocatedMethodReader.unchanged inheritedState printing nativeScope callLocations callRequests
    callProfiles callParentIndex (callSpelling callParentIndex)

private abbrev actualCallReader :=
  SignatureLocatedMethodReader.calls inheritedState printing nativeScope callLocations callRequests callProfiles

private abbrev previousHeads := SignatureLexicalBoundaryLowering.HeadNames.numeric earlier.compiled.headers printing.oldRoot printing.token

open SignatureLocatedClosureDispatch (LocatedCall CallReference taggedReference)

private def oldRootCall : LocatedCall actualCallReader (.here : Position actualCalledMethod actualCalledMethod) :=
  ⟨resolvedSuccessor, rfl, taggedReference earlier.compiled.headers callFresh previousHeads resolvedSuccessor, rfl⟩

private def childArguments :
    CallReference.Operands (joined := callHeader) (names := callNames callParentIndex) (selected := resolvedSuccessor) :=
  fun slot => by
    rcases slot with absent | marker
    · exact absent.elim
    · cases marker
      exact callChildSymbol

private abbrev calledSymbol : Symbolic callHeader (callNames callParentIndex) () 0 :=
  oldRootCall.reference.symbolic childArguments

private def actualCallWitness :
    SignatureLocatedMethodReader.Supported inheritedState printing nativeScope callLocations callRequests callProfiles
      callParentIndex (callSpelling callParentIndex) oldCallStack := by
  refine ⟨.direct calledSymbol, .call oldRootCall
    (closures := fun slot => Closure.direct (childArguments slot)) childArguments ?_ (fun slot => rfl), calledSymbol, rfl⟩
  intro slot
  rcases slot with absent | marker
  · exact absent.elim
  · cases marker
    exact .based call_j_resolves

private abbrev locatedCallRead :=
  SignatureLocatedMethodReader.read inheritedState printing nativeScope callLocations callRequests
    callProfiles callParentIndex (callSpelling callParentIndex) oldCallStack

private theorem actualLocatedReads : locatedCallRead.isSome :=
  (SignatureLocatedClosureDispatch.compile_iff _ _ _ _ _ _ _ _ _ _ (calls := actualCallReader)).mpr ⟨actualCallWitness⟩

private def actualLocatedMethod := locatedCallRead.get actualLocatedReads

private abbrev previousRules := SignatureNestedInheritedOperands.structural printing (callNames callParentIndex)

private theorem old_j_no_code {stack : List (Option (Local earlier.compiled.headers (callNames callParentIndex)))}
    {i d} {body : Symbolic earlier.compiled.headers (callNames callParentIndex) i d}
    (has : SignatureIntrinsicBoundaries.Compiles earlier.compiled.headers (callNames callParentIndex)
      inheritedRegistry previousHeads previousRules stack actualJ.raw body) : False := by
  cases has with
  | extension _ impossible => exact impossible

private theorem old_call_no_code {stack : List (Option (Local earlier.compiled.headers (callNames callParentIndex)))}
    {i d} {body : Symbolic earlier.compiled.headers (callNames callParentIndex) i d}
    (has : SignatureIntrinsicBoundaries.Compiles earlier.compiled.headers (callNames callParentIndex)
      inheritedRegistry previousHeads previousRules stack actualCalledMethod body) : False := by
  cases has with
  | call selected _ _ operands => exact old_j_no_code (operands (Sum.inr PUnit.unit))
  | extension _ impossible => exact impossible

private theorem old_j_no_closure {stack : List (Option (Closure earlier.compiled.headers (callNames callParentIndex)))}
    {closed : Closure earlier.compiled.headers (callNames callParentIndex)}
    (has : SignatureSymbolicClosures.Dispatches earlier.compiled.headers (callNames callParentIndex)
      inheritedRegistry previousHeads previousRules stack actualJ.raw closed) : False := by
  cases has with
  | ordinary ordinary => exact old_j_no_code ordinary

private theorem old_call_no_closure {stack : List (Option (Closure earlier.compiled.headers (callNames callParentIndex)))}
    {closed : Closure earlier.compiled.headers (callNames callParentIndex)}
    (has : SignatureSymbolicClosures.Dispatches earlier.compiled.headers (callNames callParentIndex)
      inheritedRegistry previousHeads previousRules stack actualCalledMethod closed) : False := by
  cases has with
  | call selected _ _ operands _ => exact old_j_no_closure (operands (Sum.inr PUnit.unit))
  | ordinary ordinary => exact old_call_no_code ordinary

private theorem call_j_no_unchanged : callBase relativeCallArgument callStack = none := by
  classical
  unfold callBase SignatureLocatedMethodReader.unchanged
  apply dite_eq_right
  rintro ⟨stack, _, found⟩
  exact old_j_no_closure ((SignatureSymbolicClosures.normalize earlier.compiled.headers
    (callNames callParentIndex) inheritedRegistry previousHeads previousRules stack actualJ.raw).get found).derives

private theorem call_root_no_unchanged :
    callBase (Position.here : Position actualCalledMethod actualCalledMethod) callStack = none := by
  classical
  unfold callBase SignatureLocatedMethodReader.unchanged
  apply dite_eq_right
  rintro ⟨stack, _, found⟩
  exact old_call_no_closure ((SignatureSymbolicClosures.normalize earlier.compiled.headers
    (callNames callParentIndex) inheritedRegistry previousHeads previousRules stack actualCalledMethod).get found).derives

private abbrev CallDispatch {node : Raw inheritedRegistry} (place : Position actualCalledMethod node)
    (closed : Closure callHeader (callNames callParentIndex)) :=
  SignatureLocatedClosureDispatch.Dispatches callHeader (callNames callParentIndex) inheritedRegistry actualCalledMethod
    callBase callResolve place callStack closed (calls := actualCallReader)

private theorem generated_j_exact {node : Raw inheritedRegistry} {place : Position actualCalledMethod node}
    {closed : Closure callHeader (callNames callParentIndex)}
    (actual : CallDispatch place closed) (shape : node = actualJ.raw) (position : HEq place relativeCallArgument) :
    closed = .direct callChildSymbol := by
  cases actual with
  | unchanged _ found =>
    cases shape
    obtain rfl := eq_of_heq position
    have invalid := call_j_no_unchanged.symm.trans found
    cases invalid
  | @based _ _ occurrence _ _ found =>
    cases occurrence with
    | j center motive method endpoint proof =>
      change Raw.j center motive method endpoint proof = _ at shape
      injection shape with sameCenter sameMotive sameMethod sameEnd sameProof
      subst center
      subst motive
      subst method
      subst endpoint
      subst proof
      obtain rfl := eq_of_heq position
      cases Option.some.inj (found.symm.trans call_j_resolves)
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

private theorem generated_inherited_call_exact {node : Raw inheritedRegistry} {place : Position actualCalledMethod node}
    {closed : Closure callHeader (callNames callParentIndex)}
    (actual : CallDispatch place closed) (shape : node = actualCalledMethod)
    (position : HEq place (Position.here : Position actualCalledMethod actualCalledMethod)) :
    closed = .direct calledSymbol := by
  cases actual with
  | unchanged _ found =>
    cases shape
    obtain rfl := eq_of_heq position
    have invalid := call_root_no_unchanged.symm.trans found
    cases invalid
  | @based _ _ occurrence _ _ _ =>
    cases occurrence <;> cases shape
  | call inherited arguments children reads =>
    obtain ⟨rfl, rfl, rfl⟩ := Raw.call.inj shape
    obtain rfl := eq_of_heq position
    rcases inherited with ⟨selected, resolved, reference, named⟩
    have same := Option.some.inj (resolved.symm.trans (show inheritedRegistry.check 2 [] = some resolvedSuccessor from rfl))
    subst selected
    have exactly : reference = oldRootCall.reference := Option.some.inj named.symm
    subst reference
    have args : arguments = childArguments := by
      funext slot
      rcases slot with absent | marker
      · exact absent.elim
      · cases marker
        have result := generated_j_exact (children (Sum.inr PUnit.unit)) rfl HEq.rfl
        have compared := (congrArg Closure.readback result).symm.trans (reads (Sum.inr PUnit.unit))
        exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (Option.some.inj compared)).2)).2 |>.symm
    cases args
    rfl
  | localVar => cases shape
  | letE => cases shape
  | letUnrepresented => cases shape
  | positiveApply => cases shape
  | externalApply => cases shape
  | externalLargeApply => cases shape
  | finiteCall => cases shape
  | refl => cases shape

theorem located_old_call_uses_j : actualLocatedMethod.body = calledSymbol := by
  have exactClosure := generated_inherited_call_exact actualLocatedMethod.derives rfl HEq.rfl
  have readback := Option.some.inj (actualLocatedMethod.readback.symm.trans (congrArg Closure.readback exactClosure))
  exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj readback).2)).2

private abbrev sourceCall :=
  originalCall (state := nativeScope) printing calledOperands inheritedJFixture.beta

theorem inherited_call_keeps_original_branch : sourceCall.selected = resolvedSuccessor :=
  Option.some.inj (sourceCall.resolved.symm.trans rfl)

theorem inherited_call_reads_actual_j_operand :
    inheritedState.rows.input (sourceCall.certificate.row inheritedFull).val (Sum.inr PUnit.unit) = (7 : Nat) := by
  let slot : Slot sourceCall.selected.val := Sum.inr PUnit.unit
  obtain ⟨core, found, operand⟩ := sourceCall.certificate.typed slot
  have original := (congrArg (fun output => output.bind Value.eraseCore) selectedJRead.lexical_exact).trans native_j_erases
  change (inheritedRead context inheritedLocals actualJ.raw).bind Value.eraseCore = some core at found
  have same := Option.some.inj (found.symm.trans original)
  subst core
  have read := (inheritedEnv.host context).read_exact _ _ |>.mpr operand
  have seven := Option.some.inj (read.symm.trans native_selected_j_reads_seven)
  exact ((sourceCall.certificate.row inheritedFull).property slot).trans seven

open SignatureOutputGeneratedGuardDriver (MethodReader)

private def callRepresentations (profiles : Profiles inheritedState nativeScope callLocations callRequests)
    (point : BetaSites (SignatureOutputDeclarationAppend.Exact.sites inheritedState nativeScope callLocations callRequests profiles)) :
    Option (SignatureOutputRepresentedMethodDriver.CapturesFor inheritedState nativeScope callLocations callRequests
      callProvides printing rfl profiles point) :=
  none

private abbrev legacyCallReader :=
  SignatureOutputGeneratedGuardDriver.inheritedMethodReader inheritedState nativeScope callLocations callRequests callProfiles printing rfl

private abbrev nestedCallReader :=
  SignatureOutputGeneratedGuardDriver.nestedMethodReader inheritedState nativeScope callLocations callRequests callProfiles printing rfl

private abbrev directBasedReader :=
  SignatureOutputGeneratedGuardDriver.basedMethodReader inheritedState nativeScope callLocations callRequests callProfiles printing rfl

private abbrev oldRepresentedReader :=
  SignatureOutputRepresentedMethodDriver.methodReader inheritedState nativeScope callLocations callRequests callProvides printing rfl
    callProfiles (callRepresentations callProfiles)

private abbrev locatedCallReader :=
  SignatureOutputLocatedMethodDriver.locatedReader inheritedState nativeScope callLocations callRequests callProvides printing rfl
    callProfiles (callRepresentations callProfiles)

private abbrev completedCallReader :=
  SignatureOutputLocatedMethodDriver.methodReader inheritedState nativeScope callLocations callRequests callProvides printing rfl
    callProfiles (callRepresentations callProfiles)

private theorem legacy_call_declines : legacyCallReader.read callParentIndex = none := by
  let read := SignatureOutputInheritedMethodReader.readCall (state := nativeScope) (request := inheritedJFixture.request)
    printing callSites (Policy.inherited printing callSites) calledOperands inheritedJFixture.beta
    inheritedJFixture.checked callParentIndex
  have declined : read = none := by
    cases found : read with
    | none => rfl
    | some retained =>
      have slot := retained.prepared.locals (Sum.inr PUnit.unit)
      have impossible : actualJ.raw = .localVar slot.index := slot.written
      cases impossible
  let lift (found : Option _) : Option (legacyCallReader.Read callParentIndex) :=
    found.map SignatureOutputInheritedMethodReader.Read.inherited
  exact congrArg lift declined

private theorem nested_call_declines : nestedCallReader.read callParentIndex = none := by
  let read := SignatureNestedInheritedMethodReader.readCall (state := nativeScope) (request := inheritedJFixture.request)
    printing callSites callParentIndex (callSpelling callParentIndex) calledOperands inheritedJFixture.beta inheritedJFixture.checked rfl
  have declined : read = none := by
    cases found : read with
    | none => rfl
    | some retained => exact (old_call_no_code retained.oldBody_derives).elim
  let lift (found : Option _) : Option (nestedCallReader.Read callParentIndex) :=
    found.map SignatureNestedInheritedMethodReader.Read.inherited
  exact congrArg lift declined

private theorem direct_based_declines : directBasedReader.read callParentIndex = none := by
  cases found : directBasedReader.read callParentIndex with
  | none => rfl
  | some selected =>
    have impossible := selected.2.routed
    change none = some (callLocations selected.1) at impossible
    cases impossible

private theorem preceding_call_declines : oldRepresentedReader.read callParentIndex = none := by
  have noLocal : (SignatureOutputGeneratedGuardDriver.localMethodReader inheritedState nativeScope callLocations
      callRequests callProfiles).read callParentIndex = none := rfl
  have noFunctional :
      (SignatureOutputRepresentedMethodDriver.closureMethodReader inheritedState nativeScope callLocations callRequests
        callProvides printing rfl callProfiles (callRepresentations callProfiles)).read callParentIndex = none := rfl
  simp [oldRepresentedReader, SignatureOutputRepresentedMethodDriver.methodReader, SignatureOutputGeneratedGuardDriver.basedReaders,
    SignatureOutputGeneratedGuardDriver.inheritedReaders, SignatureOutputGeneratedGuardDriver.localOrInheritedReader,
    MethodReader.orElse, noLocal, legacy_call_declines, nested_call_declines, direct_based_declines, noFunctional]

private def selectedCallMethod (point : BetaSites callSites) : completedCallReader.Read point :=
  (only_call_parent point).symm ▸ .inr actualLocatedMethod

private theorem selected_call_method_replays (point : BetaSites callSites) :
    completedCallReader.read point = some (selectedCallMethod point) := by
  have realParent := only_call_parent point
  subst point
  let permitted (point : BetaSites callSites) := NoFiniteCall (callPairs point).method
  exact MethodReader.orElse_replay_next (oldRepresentedReader.onlyWhen permitted) locatedCallReader callParentIndex actualLocatedMethod
    (oldRepresentedReader.onlyWhen_none_of_none permitted callParentIndex preceding_call_declines)
    (Option.some_get actualLocatedReads).symm

private def callReifyFamily (profiles : Profiles inheritedState nativeScope callLocations callRequests) :
    SignatureOutputGeneratedGuardDriver.Reification inheritedState nativeScope callLocations callRequests profiles :=
  fun _ _ _ _ _ _ field => field = .free

private abbrev callReify := callReifyFamily callProfiles

private def callPlans :
    Plans earlier callScopes callReadings calledRequests callChecks callReify :=
  fun index => by
    cases index <;> exact .retained ⟨.free, rfl, fun _ same => same⟩ (.omitted .done)

private theorem callMethodsRead :
    readMethods inheritedState nativeScope callLocations callRequests callProfiles completedCallReader = some selectedCallMethod := by
  let read := readMethods inheritedState nativeScope callLocations callRequests callProfiles completedCallReader
  have present : read.isSome := (SignatureOutputGeneratedGuardDriver.readMethods_iff _ _ _ _ _ _).mpr
    fun point => Option.isSome_of_eq_some (selected_call_method_replays point)
  let packet := read.get present
  have seen : read = some packet := (Option.some_get present).symm
  exact seen.trans (congrArg some (funext fun point =>
    Option.some.inj ((SignatureOutputGeneratedGuardDriver.readMethods_exact _ _ _ _ _ _ seen point).symm.trans
      (selected_call_method_replays point))))

private def callPrepared :
    PreparedWithMethod inheritedState nativeScope callLocations callRequests callProfiles completedCallReader callReify :=
  ⟨callPlans, SignatureOutputGuardAssembly.inferPlans_replay _ _ _ _ _ _ callPlans, selectedCallMethod, callMethodsRead⟩

private def callNamed : NamedPlans earlier callScopes callReadings calledRequests callChecks callReify callPlans :=
  fun address => by
    cases address with
    | inl index =>
      cases index <;> exact ⟨.extend .empty (fun _ => none), .extend .empty (fun _ => .absent)⟩
    | inr parent =>
      have exactPoint := only_call_parent parent
      subst parent
      exact ⟨.extend .empty (fun _ => none), .extend .empty (fun _ => .absent)⟩

private abbrev locatedCallSymbols := fun point : BetaSites callSites => completedCallReader.symbolic point (selectedCallMethod point)

private abbrev callOldOp := Table.oldTyped oldTable (Allocated.table (Token := Unit) callExpanded) sortNames earlier.compiled.headers
  callFresh oldOp

private abbrev callChildOp := Allocated.appendedOp (Token := Unit) callExpanded earlier.compiled.headers (.inl true)
private abbrev callParentOp := Allocated.appendedOp (Token := Unit) callExpanded earlier.compiled.headers (.inl false)
private abbrev callParentSlot : (callHeader.signature.head callParentOp).inputs.scope.Variable := Sum.inr PUnit.unit

private def actualChildArguments (slot : (callHeader.signature.head callChildOp).inputs.scope.Variable) :
    Signature.Code callHeader.signature (callHeader.signature.head callParentOp).inputs.scope
      ((callHeader.signature.head callChildOp).inputs.scope.sort slot)
      ((callHeader.signature.head callChildOp).inputs.scope.cube slot) := by
  rcases slot with absent | marker
  · exact absent.elim
  · cases marker
    exact .var callParentSlot

private def actualOldArguments (slot : (callHeader.signature.head callOldOp).inputs.scope.Variable) :
    Signature.Code callHeader.signature (callHeader.signature.head callParentOp).inputs.scope
      ((callHeader.signature.head callOldOp).inputs.scope.sort slot)
      ((callHeader.signature.head callOldOp).inputs.scope.cube slot) := by
  rcases slot with absent | marker
  · exact absent.elim
  · cases marker
    exact .apply callChildOp actualChildArguments

theorem compiled_inherited_call_keeps_child :
    (locatedCallSymbols callParentIndex).code = .apply callOldOp actualOldArguments := by
  change actualLocatedMethod.body.code = _
  rw [located_old_call_uses_j]
  change Signature.Code.apply callOldOp (fun slot => (childArguments slot).code) = _
  apply congrArg (Signature.Code.apply callOldOp)
  funext slot
  rcases slot with absent | marker
  · exact absent.elim
  · cases marker
    change Signature.Code.apply callChildOp (fun slot => (callChildPacket.arguments slot).body.code) = _
    apply congrArg (Signature.Code.apply callChildOp)
    funext slot
    rcases slot with absent | marker
    · exact absent.elim
    · cases marker
      rfl

private abbrev callExpandedPlans :=
  SignatureOutputGuardAssembly.expandedPlans earlier callScopes callReadings calledRequests callChecks callReify callPlans

private abbrev callRawDomains := SignatureAppendedDomainAssembly.rawDomains earlier callExpanded callExpandedPlans

private abbrev callDomainRead :=
  SignatureOutputGuardAssembly.domainsRead earlier callScopes callReadings calledRequests callChecks
    callReify callPlans locatedCallSymbols callNamed

private abbrev callAppendRead :=
  SignatureOutputGuardAssembly.freshRead earlier callScopes callReadings calledRequests callChecks
    callReify callPlans locatedCallSymbols callNamed

private abbrev callJoinedScope :=
  SignatureOutputGuardAssembly.joinedScope earlier callScopes callReadings calledRequests callChecks
    callReify callPlans locatedCallSymbols callNamed

private theorem guardless_child_call : (callJoinedScope.domains.context callChildOp).Guard → False := by
  intro guard
  have localContext := SignatureAppendedComputationGuards.fresh_context earlier callExpanded callPairs callSpelling
    locatedCallSymbols callRawDomains callDomainRead (Allocated.op callExpanded (.inl true))
  have resolved := localContext ▸ guard
  change (Signature.Context.extend (sig := callHeader.signature) .empty (fun _ : PUnit => none)).Guard at resolved
  rcases resolved with missing | missing
  · exact missing.elim
  · cases missing.property

private theorem guardless_old_call : (callJoinedScope.domains.context callOldOp).Guard → False := by
  intro guard
  have localContext := original_domains_exact earlier callFresh callPrepared.additions callAppendRead oldOp
  have resolved := localContext ▸ guard
  change (Signature.Context.extend (sig := callHeader.signature) .empty (fun _ : PUnit => none)).Guard at resolved
  rcases resolved with missing | missing
  · exact missing.elim
  · cases missing.property

private theorem callOriginalPrefixes : callPrepared.OriginalPrefixes callNamed := by
  intro index
  cases index <;> exact ⟨⟨none, .absent⟩, (by intro contradiction; cases contradiction), rfl⟩

private theorem written_call_upper_licensed : callPrepared.UpperLicenses callNamed := by
  intro point
  have exactPoint := only_call_parent point
  subst point
  change (locatedCallSymbols callParentIndex).code.Licensed callJoinedScope.domains chain _
  rw [compiled_inherited_call_keeps_child]
  refine .apply callOldOp actualOldArguments ?_ (fun guard => (guardless_old_call guard).elim)
  intro slot
  rcases slot with absent | marker
  · exact absent.elim
  · cases marker
    refine .apply callChildOp actualChildArguments ?_ (fun guard => (guardless_child_call guard).elim)
    intro slot
    rcases slot with absent | marker
    · exact absent.elim
    · cases marker
      exact .var callParentSlot

private theorem written_call_licenses :
    SignatureOutputGuardAssembly.Licenses earlier callScopes callReadings calledRequests callChecks callReify
      callPlans locatedCallSymbols callNamed :=
  ⟨SignatureOutputGuardAssembly.prefixes_of_original earlier callScopes callReadings calledRequests callChecks
    callReify callPlans locatedCallSymbols callNamed callOriginalPrefixes, written_call_upper_licensed⟩

private abbrev callEvidence :=
  SignatureOutputGuardAssembly.admission earlier callScopes callReadings calledRequests callChecks
    callReify callPlans locatedCallSymbols callNamed written_call_licenses

private abbrev callRuntime := SignatureOutputGeneratedGuardDriver.expandedRuntime inheritedState nativeScope callLocations callRequests
  callProfiles callProvides

private def parentCallCompanion : CompanionWithOutput inheritedJFixture.beta :=
  Classical.choice (CompanionWithOutput.available inheritedJFixture.beta (fun _ => rfl) (fun _ => rfl))

private def callInstalled : SignatureOutputComputationAppend.Installed callRuntime callPrepared.additions :=
  ⟨callEvidence, fun address => by
    cases address with
    | inl index =>
      cases index
      · exact inheritedJFixture.reading
      · exact selectedJRead
    | inr parent =>
      have exactPoint := only_call_parent parent
      subst parent
      exact parentCallCompanion.reading⟩

private def nativeCallAssembly :
    SignatureOutputLocatedMethodDriver.Accepted inheritedState nativeScope callLocations callRequests callProvides printing rfl
      callReifyFamily callRepresentations :=
  ⟨_, (Option.some_get inheritedJFixture.declares).symm, callProfiles, call_profile_reads, callPrepared, callInstalled⟩

/-- The public located compiler checks the written beta with a real
    inherited call, obtaining the generated child from its argument position. -/
theorem written_inherited_j_argument_compiles :
    SignatureOutputLocatedMethodDriver.compileWithLocatedMethods inheritedState nativeScope callLocations callRequests callProvides
      printing rfl callReifyFamily callRepresentations = some nativeCallAssembly :=
  SignatureOutputLocatedMethodDriver.compileWithLocatedMethods_replay _ _ _ _ _ _ _ _ _ nativeCallAssembly

private abbrev callParentAddr : CompanionAddresses callSites := .inl false
private abbrev callChildAddr : CompanionAddresses callSites := .inl true
private abbrev callCompanionAddr : CompanionAddresses callSites := .inr callParentIndex

private abbrev callCompiled := callInstalled.step.next.compiled
private abbrev callSeed := callInstalled.seed earlierSuccessors
private abbrev actualCallRows := callInstalled.freeRows earlierSuccessors
private abbrev callCarrier := (callCompiled.Free callSeed).carrier ()
private abbrev callUnit := (callInstalled.unit earlierSuccessors).component ()
private abbrev callBetaRow := callInstalled.generatedRow earlierSuccessors callParentAddr PUnit.unit
private abbrev callChildRow := callInstalled.generatedRow earlierSuccessors callChildAddr PUnit.unit

private theorem call_parent_meaning :
    callRuntime.interpretation callParentAddr inheritedJFixture.reading = inheritedJFixture.checked.interpretation := by
  rfl

private theorem call_companion_meaning :
    callRuntime.interpretation callCompanionAddr parentCallCompanion.reading =
      parentCallCompanion.companionInterpretation inheritedJFixture.checked.interpretation := by
  rfl

/-- The lower face remains the generated reflexive companion of the
    outer computation, using its actual written J method. -/
theorem inherited_call_lower_is_companion :
    callCarrier.restrict (callInstalled.observedOutput earlierSuccessors callParentAddr PUnit.unit) (CubeSub.close false) =
      callInstalled.observedOutput earlierSuccessors callCompanionAddr PUnit.unit := by
  have faces := callInstalled.observedOutput_beta_faces earlierSuccessors callParentAddr PUnit.unit inheritedJFixture.beta rfl parentCallCompanion
  have replay := callInstalled.observedOutput_exact earlierSuccessors callCompanionAddr PUnit.unit
  change callInstalled.observedOutput earlierSuccessors callCompanionAddr PUnit.unit =
    callUnit.apply (parentCallCompanion.reading.evaluate (callRuntime.interpretation callCompanionAddr parentCallCompanion.reading)
      PUnit.unit) at replay
  have lower := replay.trans (congrArg (fun meaning => callUnit.apply (parentCallCompanion.reading.evaluate meaning PUnit.unit))
    call_companion_meaning)
  have first := faces.1
  change callCarrier.restrict (callInstalled.observedOutput earlierSuccessors callParentAddr PUnit.unit) (CubeSub.close false) =
    callUnit.apply (parentCallCompanion.reading.evaluate (parentCallCompanion.companionInterpretation
      (callRuntime.interpretation callParentAddr inheritedJFixture.reading)) PUnit.unit) at first
  exact (first.trans (congrArg (fun meaning => callUnit.apply
    (parentCallCompanion.reading.evaluate (parentCallCompanion.companionInterpretation meaning) PUnit.unit))
    call_parent_meaning)).trans lower.symm

private abbrev callSignedPath : callCompiled.scope.direct.Cell :=
  SignatureAppendedComputationGuards.freshName earlier callExpanded callPairs callSpelling locatedCallSymbols
    callRawDomains callDomainRead callParentIndex

private theorem call_signed_subject : callCompiled.written.cell callSignedPath = callParentOp :=
  SignatureAppendedComputationGuards.fresh_subject earlier callExpanded callPairs callSpelling locatedCallSymbols
    callRawDomains callDomainRead callParentIndex

private theorem call_signed_degree : callCompiled.written.dimension callSignedPath = 0 :=
  SignatureAppendedComputationGuards.fresh_dimension earlier callExpanded callPairs callSpelling locatedCallSymbols
    callRawDomains callDomainRead callParentIndex

private theorem call_signed_upper : HEq ((callCompiled.written.identity callSignedPath).endpoint true) (locatedCallSymbols callParentIndex).code := by
  have compare :
      ∀ {first next : (d : Nat) × DeclarativeRaw.Named.Cell Nat callHeader.names d},
        first = next → ∀ (start : first.2.Checked) (finish : next.2.Checked),
          HEq start finish → HEq (start.ends true).code (finish.ends true).code := by
    rintro _ _ rfl start finish same
    obtain rfl := eq_of_heq same
    rfl
  exact compare
    (SignatureAppendedComputationGuards.fresh_named_cell earlier callExpanded callPairs callSpelling locatedCallSymbols
      callRawDomains callDomainRead callParentIndex)
    (callCompiled.scope.cells callSignedPath)
    (SignatureAppendedComputationGuards.checkedCell earlier callExpanded (callPairs callParentIndex) (callSpelling callParentIndex)
      (locatedCallSymbols callParentIndex))
    (SignatureAppendedComputationGuards.fresh_cell_exact earlier callExpanded callPairs callSpelling locatedCallSymbols
      callRawDomains callDomainRead callParentIndex)

private theorem called_native_operation :
    sourceCall.selected.val = oldOp :=
  (congrArg (fun selected : Resolved inheritedRegistry 2 [] => selected.val) inherited_call_keeps_original_branch).trans rfl

private def calledNativeRow : earlierSuccessors.Row oldOp :=
  cast (congrArg (fun operation => earlierSuccessors.Row operation) called_native_operation)
    (sourceCall.certificate.row inheritedFull).val

private theorem called_row_reads_seven :
    earlierSuccessors.input calledNativeRow (Sum.inr PUnit.unit) = (7 : Nat) :=
  (old_row_input_retag called_native_operation (sourceCall.certificate.row inheritedFull).val).trans
    inherited_call_reads_actual_j_operand

private def interpretedOldSeed : callSeed.Row callOldOp :=
  (callInstalled.batch.original (callInstalled.step.seedRows earlierSuccessors)).row calledNativeRow

private def interpretedOldRow : actualCallRows.Row callOldOp :=
  (callCompiled.unitRows callSeed).row interpretedOldSeed

private theorem child_chart_exact : childChecked.interpretation = motiveProjection selected_motive := by
  have helper (actual : SignatureInferredResultSorts.Match nativeIdentity selectedJRead.motive.code sortNames natDiagram)
      (matchesChart : actual.candidate = ordinaryJChart) :
      actual.interpret = motiveProjection selected_motive := by
    rcases actual with ⟨candidate, accepted⟩
    change candidate = ordinaryJChart at matchesChart
    subst candidate
    rfl
  exact helper childChecked.result (List.mem_singleton.mp childChecked.sort_exact.1)

private theorem child_runtime_meaning :
    callRuntime.interpretation callChildAddr selectedJRead = childChecked.interpretation := by
  rfl

/-- The row installed for the actual selected J still computes its
    original Nat observation in the extended free model. -/
theorem inherited_j_argument_free_output :
    callInstalled.observedOutput earlierSuccessors callChildAddr PUnit.unit = callUnit.apply (7 : Nat) := by
  have replay := callInstalled.observedOutput_exact earlierSuccessors callChildAddr PUnit.unit
  change callInstalled.observedOutput earlierSuccessors callChildAddr PUnit.unit =
    callUnit.apply (selectedJRead.evaluate (callRuntime.interpretation callChildAddr selectedJRead) PUnit.unit) at replay
  exact replay.trans (congrArg callUnit.apply
    ((congrArg (fun sense => selectedJRead.evaluate sense PUnit.unit)
      (child_runtime_meaning.trans child_chart_exact)).trans (selected_j_at_seven PUnit.unit)))

private abbrev callChildSlot : (callHeader.signature.head callChildOp).inputs.scope.Variable := Sum.inr PUnit.unit

private theorem child_tuple_seven :
    childChecked.operandTuple (callProvides true (exactCallPlace true)) (Sum.inr PUnit.unit) = (7 : Nat) :=
  written_input_is_seven inheritedJFixture

set_option maxHeartbeats 1100000 in
private theorem checked_inherited_j_upper {op : callHeader.signature.Operation} {dimension : Nat}
    (path : Signature.IdentityConstructor callHeader.signature op dimension)
    (subject : op = callParentOp) (degree : dimension = 0)
    (cap : HEq (path.endpoint true) (locatedCallSymbols callParentIndex).code)
    (licensed : let actual : actualCallRows.Row op := subject.symm ▸ callBetaRow
      DemandTerm.Eval actualCallRows (fun slot => actualCallRows.input actual slot) ((path.endpoint true).lower chain)
        (((callCompiled.Free callSeed).carrier _).restrict (actualCallRows.output actual) (path.face true))) :
    callCarrier.restrict (callInstalled.observedOutput earlierSuccessors callParentAddr PUnit.unit)
      (CubeSub.close true) = actualCallRows.output interpretedOldRow := by
  subst op
  subst dimension
  let values := fun slot => actualCallRows.input callBetaRow slot
  change DemandTerm.Eval actualCallRows values ((path.endpoint true).lower chain)
    (callCarrier.restrict (callInstalled.observedOutput earlierSuccessors callParentAddr PUnit.unit)
      (CubeSub.close true)) at licensed
  rw (config := { transparency := .default }) [eq_of_heq cap, compiled_inherited_call_keeps_child] at licensed
  have childInput : actualCallRows.input callChildRow callChildSlot = callUnit.apply (7 : Nat) :=
    ((callInstalled.generated_exact earlierSuccessors callChildAddr PUnit.unit).1 callChildSlot).trans
      (congrArg callUnit.apply child_tuple_seven)
  have parentInput : values callParentSlot = callUnit.apply (7 : Nat) :=
    ((callInstalled.generated_exact earlierSuccessors callParentAddr PUnit.unit).1 callParentSlot).trans
      (congrArg callUnit.apply (written_input_is_seven inheritedJFixture))
  have oldInput : actualCallRows.input interpretedOldRow (Sum.inr PUnit.unit) = callUnit.apply (7 : Nat) :=
    ((callCompiled.unitRows callSeed).input (op := callOldOp) interpretedOldSeed (Sum.inr PUnit.unit)).trans
      (congrArg callUnit.apply called_row_reads_seven)
  have child :
      DemandTerm.Eval actualCallRows values ((Signature.Code.apply callChildOp actualChildArguments).lower chain)
        (actualCallRows.output callChildRow) :=
    DemandTerm.Eval.call (records := actualCallRows) (op := callChildOp) _ callChildRow (fun slot => by
      rcases slot with absent | marker
      · exact absent.elim
      · cases marker
        exact (parentInput.trans childInput.symm) ▸ DemandTerm.Eval.var (records := actualCallRows) (env := values) callParentSlot)
  exact TargetEvaluation.unique actualCallRows values (callCompiled.free_full callSeed).functional _ licensed
    (DemandTerm.Eval.call (records := actualCallRows) (op := callOldOp) _ interpretedOldRow (fun slot => by
      rcases slot with absent | marker
      · exact absent.elim
      · cases marker
        exact (inherited_j_argument_free_output.trans oldInput.symm) ▸ child))

/-- The upper guard uses the generated J row as the old call's input.
    It returns the row originally selected by the native successor. -/
theorem inherited_call_upper_is_original_row :
    callCarrier.restrict (callInstalled.observedOutput earlierSuccessors callParentAddr PUnit.unit)
      (CubeSub.close true) = actualCallRows.output interpretedOldRow := by
  apply checked_inherited_j_upper (callCompiled.written.identity callSignedPath)
    call_signed_subject call_signed_degree call_signed_upper
  exact (callCompiled.original_endpoint actualCallRows (callCompiled.free_is_source_model callSeed) callSignedPath true
    (call_signed_subject.symm ▸ callBetaRow)).2

theorem inherited_call_upper_is_eight :
    callCarrier.restrict (callInstalled.observedOutput earlierSuccessors callParentAddr PUnit.unit)
      (CubeSub.close true) = callUnit.apply (8 : Nat) :=
  inherited_call_upper_is_original_row.trans
    (((callCompiled.unitRows callSeed).output (op := callOldOp) interpretedOldSeed).trans
      (congrArg (fun input : Nat => callUnit.apply (Nat.succ input)) called_row_reads_seven))

theorem inherited_j_call_old_tag :
    callHeader.names.lookup (Sum.inl (2 : Nat), []) = some callOldOp :=
  rfl

section GeneratedFiniteJArgument

open ConstructorOperands (Kernel)

private abbrev finiteOperands (_ : Fin 1) : Raw inheritedRegistry := actualJ.raw
private abbrev finiteMethod : Raw inheritedRegistry := .finiteCall 2 [] 1 finiteOperands
private abbrev finiteTerms (_ : Fin 1) : Synthesized context := selectedKernel.output

private abbrev finiteRaw : Kernel.Call (Synthesized context) := ⟨2, [], 1, finiteTerms⟩

private abbrev nativeFiniteKernel :=
  SignatureFiniteIndexedResults.constructorKernel ordinaryInheritedEnv registeredFiniteLayouts context

private abbrev finiteChecked :=
  Kernel.Checked inheritedRegistry inheritedDomain inheritedState.rows nativeFiniteKernel finiteRaw

private abbrev readFinite := Kernel.check inheritedRegistry inheritedDomain inheritedState.rows nativeFiniteKernel inheritedFull finiteRaw

private theorem finite_available : readFinite.isSome := by
  have ready : Kernel.Admitted inheritedRegistry inheritedDomain inheritedState.rows nativeFiniteKernel finiteRaw := by
    refine ⟨oldOp, resolvedSuccessor.property, rfl, inheritedOldRow, ?_, ?_⟩
    · intro index
      exact native_selected_j_reads_seven
    · exact ((inheritedDomain.context oldOp).valid_iff_checks inheritedState.rows inheritedFull.functional inheritedOldRow).mpr
        (inheritedFull.reverse inheritedOldRow)
  obtain ⟨actual, reads⟩ := (Kernel.check_succeeds inheritedRegistry inheritedDomain inheritedState.rows
    nativeFiniteKernel inheritedFull finiteRaw).mpr ready
  exact Option.isSome_of_eq_some reads

private def nativeFinite := readFinite.get finite_available

private theorem native_finite_check :
    readFinite = some nativeFinite :=
  (Option.some_get finite_available).symm

theorem written_finite_argument_array :
    ConstructorOperands.Finite.tables 1
      (fun index => (inheritedRead context inheritedLocals (finiteOperands index)).bind Value.eraseCore) =
        some finiteTerms := by
  refine (ConstructorOperands.Finite.tables_eq_some _ _ _).mpr fun index => ?_
  exact (congrArg (fun result => result.bind Value.eraseCore) selectedJRead.lexical_exact).trans native_j_erases

theorem finite_preserves_original_constructor : nativeFinite.operation = oldOp := by
  rcases nativeFinite.operation with ⟨⟨⟩, ⟨⟩⟩
  rfl

theorem finite_checks_actual_j_row :
    inheritedState.rows.input nativeFinite.row (Sum.inr PUnit.unit) = (7 : Nat) := by
  let atIndex : Fin (nativeFiniteKernel.positions nativeFinite.operation).size :=
    ⟨0, by change 0 < 1; decide⟩
  have observed := nativeFinite.operandsRead atIndex
  change (inheritedEnv.host context).read (i := ()) (d := 0) selectedKernel.output =
    some (nativeFinite.inputs (Sum.inr PUnit.unit)) at observed
  exact (nativeFinite.rowInputs (Sum.inr PUnit.unit)).trans
    (Option.some.inj (observed.symm.trans native_selected_j_reads_seven))

/-- The actual finite callback consumes the checked array, selects its
    original constructor row, and emits the ordinary native result. -/
theorem native_finite_j_method_reads :
    inheritedRead context inheritedLocals finiteMethod = some (.core (nativeNat context 8)) := by
  apply (SignatureFiniteIndexedResults.finite_call_eq_some_iff inheritedRegistry ordinaryInheritedEnv inheritedFull
    registeredFiniteLayouts ordinaryIndices inheritedExternal inheritedSupplier inheritedLocals 2 [] 1 finiteOperands _).mpr
  refine ⟨finiteTerms, (ConstructorOperands.Finite.tables_eq_some _ _ _).mp written_finite_argument_array,
    nativeFinite, native_finite_check, ?_⟩
  change (Value.core (nativeNat context 8)) =
    .core (nativeNat context (Nat.succ (inheritedState.rows.input nativeFinite.row (Sum.inr PUnit.unit))))
  rw [finite_checks_actual_j_row]

private abbrev finiteFixture : WrittenSuccessor := ⟨finiteMethod, 8, native_finite_j_method_reads⟩
private abbrev finiteMethodPosition : Position finiteFixture.root finiteMethod :=
  .descend finiteFixture.place.position .betaMethod
private abbrev finiteRelative : Position finiteMethod actualJ.raw :=
  .descend .here (.finiteArgument 0)
private abbrev finiteArgumentPosition : Position finiteFixture.root actualJ.raw :=
  .descend finiteMethodPosition (.finiteArgument 0)

theorem finite_j_argument_locates :
    SignatureOutputDeclarationScope.locateComputation inheritedRegistry inheritedEnv inheritedExternal inheritedFull
      inheritedSupplier inheritedOutput nativeScope finiteFixture.place.declaration finiteArgumentPosition =
        some ⟨nativeScope, selectedJRead⟩ := by
  unfold SignatureOutputDeclarationScope.locateComputation
  change (some nativeScope).bind _ = _
  let stamp (read : ReadingWithOutput inheritedEnv inheritedExternal inheritedFull inheritedSupplier
      inheritedAdapter inheritedOutput inheritedLocals actualJ) :
      ScopedReading (external := inheritedExternal) (full := inheritedFull) (supplier := inheritedSupplier)
        (output := inheritedOutput) actualJ := ⟨nativeScope, read⟩
  exact congrArg (Option.map stamp)
    (readWithOutput_replay inheritedEnv inheritedExternal inheritedFull inheritedSupplier inheritedAdapter inheritedOutput
      inheritedLocals selectedJRead)

private def finiteLocations : Bool → SignatureOutputDeclarationAppend.Location inheritedState (registry := inheritedRegistry) finiteFixture.written
  | false => finiteFixture.place
  | true => ⟨finiteFixture.root, finiteFixture.place.declaration, actualJ, finiteArgumentPosition⟩

private abbrev FiniteLocation (index : Bool) :=
  Located inheritedState (environment := inheritedEnv) (external := inheritedExternal)
    (full := inheritedFull) (supplier := inheritedSupplier) (output := inheritedOutput) nativeScope finiteLocations index

private def exactFinitePlace : (index : Bool) → FiniteLocation index
  | false => ⟨finiteFixture.located, finiteFixture.location_replays⟩
  | true => ⟨⟨nativeScope, selectedJRead⟩, finite_j_argument_locates⟩

private def finiteRequests (index : Bool) (located : FiniteLocation index) :
    Request sortNames natDiagram Nat located.val.1 located.val.2 := by
  have same := Located.unique inheritedState nativeScope finiteLocations (exactFinitePlace index) located
  subst located
  cases index
  · exact finiteFixture.request
  · exact childRequest

private theorem finiteProvides (index : Bool) (located : FiniteLocation index) :
    (finiteRequests index located).ProvidesInputs := by
  have exactScope := Located.unique inheritedState nativeScope finiteLocations (exactFinitePlace index) located
  subst located
  cases index
  · change finiteFixture.request.ProvidesInputs
    exact finiteFixture.provides
  · change finiteFixture.request.ProvidesInputs
    exact finiteFixture.provides

private def finiteProfiles : Profiles inheritedState nativeScope finiteLocations finiteRequests
  | false => ⟨exactFinitePlace false, finiteFixture.checked⟩
  | true => ⟨exactFinitePlace true, childChecked⟩

private theorem finite_profile_reads :
    SignatureOutputDeclarationAppend.Exact.inferAll inheritedState nativeScope finiteLocations finiteRequests = some finiteProfiles :=
  SignatureOutputDeclarationAppend.Exact.inferAll_of_profiles _ _ _ _ finiteProfiles

private abbrev finiteSites :=
  SignatureOutputDeclarationAppend.Exact.sites inheritedState nativeScope finiteLocations finiteRequests finiteProfiles

private abbrev finiteParentIndex : BetaSites finiteSites := ⟨false, True.intro⟩

private theorem only_finite_parent (point : BetaSites finiteSites) : point = finiteParentIndex := by
  apply Subtype.ext
  rcases point with ⟨index, isBeta⟩
  cases index
  · rfl
  · exact False.elim isBeta

private abbrev finiteExpanded := withCompanions finiteSites
private abbrev finiteFresh := Allocated.checked (Token := Unit) finiteExpanded
private abbrev finiteHeader := Allocated.appendedHeader (Token := Unit) finiteExpanded earlier.compiled.headers
private abbrev finitePairs := generatedPair finiteSites

private abbrev finiteScopes (i : Bool) := (finiteProfiles i).1.val.1
private abbrev finiteReadings (i : Bool) := (finiteProfiles i).1.val.2
private abbrev finiteRequestFamily (i : Bool) := finiteRequests i (finiteProfiles i).1
private abbrev finiteChecks (i : Bool) := (finiteProfiles i).2

private abbrev finiteSpelling (point : BetaSites finiteSites) :=
  SignatureOutputGuardAssembly.spellings (Token := Unit) finiteScopes finiteReadings finiteRequestFamily finiteChecks point

private abbrev finiteNames (point : BetaSites finiteSites) :=
  SignatureAppendedComputationGuards.variables earlier finiteExpanded (finitePairs point) (finiteSpelling point)

private abbrev oldFiniteStack :=
  SignatureOutputClosureMethods.entriesAt (state := nativeScope) (inference := finiteFixture.request) printing
    finiteSites finiteParentIndex (finiteSpelling finiteParentIndex) finiteFixture.reading finiteFixture.checked rfl
    finiteFixture.provides none

private abbrev finiteStack := SignatureClosureWidening.stack finiteFresh oldFiniteStack

private abbrev finiteLocal : Local earlier.compiled.headers (finiteNames finiteParentIndex) :=
  localEntry (state := nativeScope) (request := finiteFixture.request) printing finiteFixture.checked
    finiteSites finiteParentIndex rfl (finiteSpelling finiteParentIndex) (Sum.inr PUnit.unit)

private theorem old_finite_local :
    oldFiniteStack[1]? = some (some (.direct finiteLocal.2.2)) :=
  SignatureSymbolicClosures.captureStack_retained (fun _ => none) 1
    (localTable_lookup (state := nativeScope) (request := finiteFixture.request) printing finiteFixture.checked
      finiteSites finiteParentIndex rfl (finiteSpelling finiteParentIndex) 1 (Sum.inr PUnit.unit) rfl)

private theorem widened_finite_local :
    finiteStack[1]? = some (some (.direct (SignatureNestedInheritedOperands.widen finiteFresh finiteLocal.2.2))) :=
  SignatureClosureWidening.stack_contains finiteFresh oldFiniteStack old_finite_local

private def finiteChildPacket :
    CallAt inheritedState printing nativeScope finiteLocations finiteRequests finiteProfiles finiteParentIndex
      (finiteSpelling finiteParentIndex) finiteStack true actualJ finiteRelative where
  routed := rfl
  arguments slot := by
    rcases slot with absent | marker
    · exact absent.elim
    · cases marker
      refine ⟨SignatureNestedInheritedOperands.widen finiteFresh finiteLocal.2.2, ?_⟩
      change (List.map (fun stored => stored.bind Closure.readback) finiteStack)[1]? = _
      exact List.getElem?_map.trans
        (congrArg (Option.map fun stored => stored.bind Closure.readback) widened_finite_local)

private theorem finite_j_packet_reads :
    SignatureLocatedMethodReader.readCall inheritedState printing nativeScope finiteLocations finiteRequests
      finiteProfiles finiteParentIndex (finiteSpelling finiteParentIndex) actualJ finiteRelative finiteStack =
        some ⟨true, finiteChildPacket⟩ := by
  apply SignatureLocatedMethodReader.readCall_replay_unique _ _ _ _ _ _ _ _ finiteChildPacket
  intro index found
  cases index
  · have mismatch := congrArg SignatureOutputDeclarationAppend.Location.source (found.symm.trans finiteChildPacket.routed)
    cases mismatch
  · rfl

private abbrev finiteChildSymbol :=
  finiteChildPacket.symbolic inheritedState printing nativeScope finiteLocations finiteRequests finiteProfiles finiteParentIndex
    (finiteSpelling finiteParentIndex) finiteStack true actualJ finiteRelative

private abbrev finiteChildLocal : Local finiteHeader (finiteNames finiteParentIndex) := ⟨(), 0, finiteChildSymbol⟩

private abbrev finiteResolve :=
  SignatureLocatedMethodReader.resolve inheritedState printing nativeScope finiteLocations finiteRequests
    finiteProfiles finiteParentIndex (finiteSpelling finiteParentIndex)

private theorem finite_j_resolves :
    finiteResolve actualJ finiteRelative finiteStack = some finiteChildLocal := by
  let picked (found : SignatureLocatedMethodReader.LocatedCall inheritedState printing nativeScope finiteLocations finiteRequests
      finiteProfiles finiteParentIndex (finiteSpelling finiteParentIndex) actualJ finiteRelative finiteStack) :
      Local finiteHeader (finiteNames finiteParentIndex) :=
    ⟨_, _, found.2.symbolic inheritedState printing nativeScope finiteLocations finiteRequests finiteProfiles finiteParentIndex
      (finiteSpelling finiteParentIndex) finiteStack found.1 actualJ finiteRelative⟩
  exact congrArg (Option.map picked) finite_j_packet_reads

open SignatureLocatedClosureDispatch (FiniteNumberingReader LocatedFiniteCall)

private abbrev numbers := FiniteNumberingReader.registered registeredFiniteLayouts inheritedRegistry

private abbrev finiteQuery :=
  SignatureLocatedMethodReader.calls inheritedState printing nativeScope finiteLocations finiteRequests finiteProfiles

private abbrev finiteBase :
    SignatureLocatedClosureDispatch.BaseReader finiteHeader (finiteNames finiteParentIndex) inheritedRegistry finiteMethod :=
  SignatureLocatedMethodReader.unchanged inheritedState printing nativeScope finiteLocations finiteRequests
    finiteProfiles finiteParentIndex (finiteSpelling finiteParentIndex)

private def writtenFiniteCall : LocatedFiniteCall finiteQuery numbers (.here : Position finiteMethod finiteMethod) :=
  ⟨resolvedSuccessor, rfl, taggedReference earlier.compiled.headers finiteFresh previousHeads resolvedSuccessor, rfl,
    ⟨unaryPositions, rfl⟩,
    FiniteNumberingReader.registered_replays registeredFiniteLayouts inheritedRegistry resolvedSuccessor rfl 1 rfl⟩

/-- The named finite call uses the same actual registration used by the
    native callback, and the retained slot has ordinal zero. -/
theorem written_finite_uses_registered_layout :
    LocatedFiniteCall.locate finiteQuery numbers (Position.here : Position finiteMethod finiteMethod) =
      some writtenFiniteCall :=
  LocatedFiniteCall.locate_replay _ _ _ writtenFiniteCall

private def finiteChildren :
    CallReference.Operands (joined := finiteHeader) (names := finiteNames finiteParentIndex) (selected := resolvedSuccessor) :=
  fun slot => by
    rcases slot with absent | marker
    · exact absent.elim
    · cases marker
      exact finiteChildSymbol

private abbrev finiteSymbol : Symbolic finiteHeader (finiteNames finiteParentIndex) () 0 :=
  writtenFiniteCall.reference.symbolic finiteChildren

private def finiteWitness :
    SignatureLocatedMethodReader.Supported inheritedState printing nativeScope finiteLocations finiteRequests finiteProfiles
      finiteParentIndex (finiteSpelling finiteParentIndex) oldFiniteStack (finite := numbers) := by
  refine ⟨.direct finiteSymbol, .finiteCall writtenFiniteCall
    (closures := fun slot => Closure.direct (finiteChildren slot)) finiteChildren ?_ (fun _ => rfl), finiteSymbol, rfl⟩
  intro slot
  rcases slot with absent | marker
  · exact absent.elim
  · cases marker
    exact .based finite_j_resolves

private abbrev finiteMethodRead :=
  SignatureLocatedMethodReader.read inheritedState printing nativeScope finiteLocations finiteRequests finiteProfiles
    finiteParentIndex (finiteSpelling finiteParentIndex) oldFiniteStack (finite := numbers)

private theorem located_finite_found : finiteMethodRead.isSome :=
  (SignatureLocatedClosureDispatch.compile_iff _ _ _ _ _ _ _ _ _ _ (calls := finiteQuery) (finite := numbers)).mpr ⟨finiteWitness⟩

private def locatedFiniteMethod := finiteMethodRead.get located_finite_found

private abbrev finitePreviousRules := SignatureNestedInheritedOperands.structural printing (finiteNames finiteParentIndex)

private theorem finite_old_j_no_code {stack : List (Option (Local earlier.compiled.headers (finiteNames finiteParentIndex)))}
    {i d} {body : Symbolic earlier.compiled.headers (finiteNames finiteParentIndex) i d}
    (has : SignatureIntrinsicBoundaries.Compiles earlier.compiled.headers (finiteNames finiteParentIndex)
      inheritedRegistry previousHeads finitePreviousRules stack actualJ.raw body) : False := by
  cases has with
  | extension _ impossible => exact impossible

private theorem finite_old_j_no_closure {stack : List (Option (Closure earlier.compiled.headers (finiteNames finiteParentIndex)))}
    {closed : Closure earlier.compiled.headers (finiteNames finiteParentIndex)}
    (has : SignatureSymbolicClosures.Dispatches earlier.compiled.headers (finiteNames finiteParentIndex)
      inheritedRegistry previousHeads finitePreviousRules stack actualJ.raw closed) : False := by
  cases has with
  | ordinary ordinary => exact finite_old_j_no_code ordinary

private theorem finite_j_no_unchanged : finiteBase finiteRelative finiteStack = none := by
  classical
  unfold finiteBase SignatureLocatedMethodReader.unchanged
  apply dite_eq_right
  rintro ⟨stack, _, found⟩
  exact finite_old_j_no_closure ((SignatureSymbolicClosures.normalize earlier.compiled.headers
    (finiteNames finiteParentIndex) inheritedRegistry previousHeads finitePreviousRules stack actualJ.raw).get found).derives

private abbrev FiniteDispatch {node : Raw inheritedRegistry} (place : Position finiteMethod node)
    (closed : Closure finiteHeader (finiteNames finiteParentIndex)) :=
  SignatureLocatedClosureDispatch.Dispatches finiteHeader (finiteNames finiteParentIndex) inheritedRegistry finiteMethod
    finiteBase finiteResolve place finiteStack closed (calls := finiteQuery) (finite := numbers)

private theorem generated_finite_j_exact {node : Raw inheritedRegistry} {place : Position finiteMethod node}
    {closed : Closure finiteHeader (finiteNames finiteParentIndex)}
    (actual : FiniteDispatch place closed) (shape : node = actualJ.raw) (position : HEq place finiteRelative) :
    closed = .direct finiteChildSymbol := by
  cases actual with
  | unchanged _ found =>
    cases shape
    obtain rfl := eq_of_heq position
    have invalid := finite_j_no_unchanged.symm.trans found
    cases invalid
  | @based _ _ occurrence _ _ found =>
    cases occurrence with
    | j center motive method endpoint proof =>
      change Raw.j center motive method endpoint proof = _ at shape
      injection shape with sameCenter sameMotive sameMethod sameEnd sameProof
      subst center
      subst motive
      subst method
      subst endpoint
      subst proof
      obtain rfl := eq_of_heq position
      cases Option.some.inj (found.symm.trans finite_j_resolves)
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

private theorem generated_finite_call_exact {node : Raw inheritedRegistry} {place : Position finiteMethod node}
    {closed : Closure finiteHeader (finiteNames finiteParentIndex)}
    (actual : FiniteDispatch place closed) (shape : node = finiteMethod)
    (position : HEq place (Position.here : Position finiteMethod finiteMethod)) :
    closed = .direct finiteSymbol := by
  cases actual with
  | unchanged clean _ =>
    cases shape
    exact False.elim clean.finiteCall
  | @based _ _ occurrence _ _ _ =>
    cases occurrence <;> cases shape
  | finiteCall inherited arguments children reads =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Raw.finiteCall.inj shape
    obtain rfl := eq_of_heq position
    rcases inherited with ⟨selected, resolved, reference, named, numbering, numbered⟩
    have same := Option.some.inj (resolved.symm.trans (show inheritedRegistry.check 2 [] = some resolvedSuccessor from rfl))
    subst selected
    have exactly : reference = writtenFiniteCall.reference := Option.some.inj named.symm
    subst reference
    have registered : numbering = writtenFiniteCall.numbering :=
      Option.some.inj (numbered.symm.trans writtenFiniteCall.numbered)
    cases registered
    have args : arguments = finiteChildren := by
      funext slot
      rcases slot with absent | marker
      · exact absent.elim
      · cases marker
        have result := generated_finite_j_exact (children (Sum.inr PUnit.unit)) rfl HEq.rfl
        have compared := (congrArg Closure.readback result).symm.trans (reads (Sum.inr PUnit.unit))
        exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (Option.some.inj compared)).2)).2 |>.symm
    cases args
    rfl
  | localVar => cases shape
  | letE => cases shape
  | letUnrepresented => cases shape
  | positiveApply => cases shape
  | externalApply => cases shape
  | externalLargeApply => cases shape
  | call => cases shape
  | refl => cases shape

theorem located_finite_call_uses_j : locatedFiniteMethod.body = finiteSymbol := by
  have exactClosure := generated_finite_call_exact locatedFiniteMethod.derives rfl HEq.rfl
  have readback := Option.some.inj (locatedFiniteMethod.readback.symm.trans (congrArg Closure.readback exactClosure))
  exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj readback).2)).2

private def finiteRepresentations (profiles : Profiles inheritedState nativeScope finiteLocations finiteRequests)
    (point : BetaSites (SignatureOutputDeclarationAppend.Exact.sites inheritedState nativeScope finiteLocations finiteRequests profiles)) :
    Option (SignatureOutputRepresentedMethodDriver.CapturesFor inheritedState nativeScope finiteLocations finiteRequests
      finiteProvides printing rfl profiles point) :=
  none

private abbrev oldFiniteRepresentedReader :=
  SignatureOutputRepresentedMethodDriver.methodReader inheritedState nativeScope finiteLocations finiteRequests finiteProvides printing rfl
    finiteProfiles (finiteRepresentations finiteProfiles)

private abbrev locatedFiniteReader :=
  SignatureOutputLocatedMethodDriver.locatedReader inheritedState nativeScope finiteLocations finiteRequests finiteProvides printing rfl
    finiteProfiles (finiteRepresentations finiteProfiles) (finite := numbers)

private abbrev completedFiniteReader :=
  SignatureOutputLocatedMethodDriver.methodReader inheritedState nativeScope finiteLocations finiteRequests finiteProvides printing rfl
    finiteProfiles (finiteRepresentations finiteProfiles) (finite := numbers)

private abbrev finiteGate :=
  oldFiniteRepresentedReader.onlyWhen (fun point : BetaSites finiteSites => NoFiniteCall (finitePairs point).method)

private theorem finiteGate_declines : finiteGate.read finiteParentIndex = none :=
  oldFiniteRepresentedReader.onlyWhen_blocked _ finiteParentIndex
    (fun clean => clean (HasFiniteCall.root 2 [] 1 finiteOperands))

private def selectedFiniteMethod (point : BetaSites finiteSites) : completedFiniteReader.Read point :=
  (only_finite_parent point).symm ▸ .inr locatedFiniteMethod

private theorem selected_finite_method_replays (point : BetaSites finiteSites) :
    completedFiniteReader.read point = some (selectedFiniteMethod point) := by
  have realParent := only_finite_parent point
  subst point
  exact MethodReader.orElse_replay_next finiteGate locatedFiniteReader finiteParentIndex locatedFiniteMethod
    finiteGate_declines (Option.some_get located_finite_found).symm

private def finiteReifyFamily (profiles : Profiles inheritedState nativeScope finiteLocations finiteRequests) :
    SignatureOutputGeneratedGuardDriver.Reification inheritedState nativeScope finiteLocations finiteRequests profiles :=
  fun _ _ _ _ _ _ field => field = .free

private abbrev finiteReify := finiteReifyFamily finiteProfiles

private def finitePlans :
    Plans earlier finiteScopes finiteReadings finiteRequestFamily finiteChecks finiteReify :=
  fun index => by
    cases index <;> exact .retained ⟨.free, rfl, fun _ same => same⟩ (.omitted .done)

private theorem finiteMethodsRead :
    readMethods inheritedState nativeScope finiteLocations finiteRequests finiteProfiles completedFiniteReader = some selectedFiniteMethod := by
  let read := readMethods inheritedState nativeScope finiteLocations finiteRequests finiteProfiles completedFiniteReader
  have present : read.isSome := (SignatureOutputGeneratedGuardDriver.readMethods_iff _ _ _ _ _ _).mpr
    fun point => Option.isSome_of_eq_some (selected_finite_method_replays point)
  let packet := read.get present
  have seen : read = some packet := (Option.some_get present).symm
  exact seen.trans (congrArg some (funext fun point =>
    Option.some.inj ((SignatureOutputGeneratedGuardDriver.readMethods_exact _ _ _ _ _ _ seen point).symm.trans
      (selected_finite_method_replays point))))

private def finitePrepared :
    PreparedWithMethod inheritedState nativeScope finiteLocations finiteRequests finiteProfiles completedFiniteReader finiteReify :=
  ⟨finitePlans, SignatureOutputGuardAssembly.inferPlans_replay _ _ _ _ _ _ finitePlans, selectedFiniteMethod, finiteMethodsRead⟩

private def finiteNamed : NamedPlans earlier finiteScopes finiteReadings finiteRequestFamily finiteChecks finiteReify finitePlans :=
  fun address => by
    cases address with
    | inl index =>
      cases index <;> exact ⟨.extend .empty (fun _ => none), .extend .empty (fun _ => .absent)⟩
    | inr parent =>
      have exactPoint := only_finite_parent parent
      subst parent
      exact ⟨.extend .empty (fun _ => none), .extend .empty (fun _ => .absent)⟩

private abbrev locatedFiniteSymbols := fun point : BetaSites finiteSites => completedFiniteReader.symbolic point (selectedFiniteMethod point)

private abbrev finiteOldOp := Table.oldTyped oldTable (Allocated.table (Token := Unit) finiteExpanded) sortNames earlier.compiled.headers
  finiteFresh oldOp

private abbrev finiteChildOp := Allocated.appendedOp (Token := Unit) finiteExpanded earlier.compiled.headers (.inl true)
private abbrev finiteParentOp := Allocated.appendedOp (Token := Unit) finiteExpanded earlier.compiled.headers (.inl false)
private abbrev finiteParentSlot : (finiteHeader.signature.head finiteParentOp).inputs.scope.Variable := Sum.inr PUnit.unit

private def finiteChildArguments (slot : (finiteHeader.signature.head finiteChildOp).inputs.scope.Variable) :
    Signature.Code finiteHeader.signature (finiteHeader.signature.head finiteParentOp).inputs.scope
      ((finiteHeader.signature.head finiteChildOp).inputs.scope.sort slot)
      ((finiteHeader.signature.head finiteChildOp).inputs.scope.cube slot) := by
  rcases slot with absent | marker
  · exact absent.elim
  · cases marker
    exact .var finiteParentSlot

private def finiteOldArguments (slot : (finiteHeader.signature.head finiteOldOp).inputs.scope.Variable) :
    Signature.Code finiteHeader.signature (finiteHeader.signature.head finiteParentOp).inputs.scope
      ((finiteHeader.signature.head finiteOldOp).inputs.scope.sort slot)
      ((finiteHeader.signature.head finiteOldOp).inputs.scope.cube slot) := by
  rcases slot with absent | marker
  · exact absent.elim
  · cases marker
    exact .apply finiteChildOp finiteChildArguments

theorem compiled_finite_call_keeps_child :
    (locatedFiniteSymbols finiteParentIndex).code = .apply finiteOldOp finiteOldArguments := by
  change locatedFiniteMethod.body.code = _
  rw [located_finite_call_uses_j]
  change Signature.Code.apply finiteOldOp (fun slot => (finiteChildren slot).code) = _
  apply congrArg (Signature.Code.apply finiteOldOp)
  funext slot
  rcases slot with absent | marker
  · exact absent.elim
  · cases marker
    change Signature.Code.apply finiteChildOp (fun slot => (finiteChildPacket.arguments slot).body.code) = _
    apply congrArg (Signature.Code.apply finiteChildOp)
    funext slot
    rcases slot with absent | marker
    · exact absent.elim
    · cases marker
      rfl

private abbrev finiteExpandedPlans :=
  SignatureOutputGuardAssembly.expandedPlans earlier finiteScopes finiteReadings finiteRequestFamily finiteChecks finiteReify finitePlans

private abbrev finiteRawDomains := SignatureAppendedDomainAssembly.rawDomains earlier finiteExpanded finiteExpandedPlans

private abbrev finiteDomainRead :=
  SignatureOutputGuardAssembly.domainsRead earlier finiteScopes finiteReadings finiteRequestFamily finiteChecks
    finiteReify finitePlans locatedFiniteSymbols finiteNamed

private abbrev finiteAppendRead :=
  SignatureOutputGuardAssembly.freshRead earlier finiteScopes finiteReadings finiteRequestFamily finiteChecks
    finiteReify finitePlans locatedFiniteSymbols finiteNamed

private abbrev finiteJoinedScope :=
  SignatureOutputGuardAssembly.joinedScope earlier finiteScopes finiteReadings finiteRequestFamily finiteChecks
    finiteReify finitePlans locatedFiniteSymbols finiteNamed

private theorem guardless_finite_child : (finiteJoinedScope.domains.context finiteChildOp).Guard → False := by
  intro guard
  have localContext := SignatureAppendedComputationGuards.fresh_context earlier finiteExpanded finitePairs finiteSpelling
    locatedFiniteSymbols finiteRawDomains finiteDomainRead (Allocated.op finiteExpanded (.inl true))
  have resolved := localContext ▸ guard
  change (Signature.Context.extend (sig := finiteHeader.signature) .empty (fun _ : PUnit => none)).Guard at resolved
  rcases resolved with missing | missing
  · exact missing.elim
  · cases missing.property

private theorem guardless_finite_old : (finiteJoinedScope.domains.context finiteOldOp).Guard → False := by
  intro guard
  have localContext := original_domains_exact earlier finiteFresh finitePrepared.additions finiteAppendRead oldOp
  have resolved := localContext ▸ guard
  change (Signature.Context.extend (sig := finiteHeader.signature) .empty (fun _ : PUnit => none)).Guard at resolved
  rcases resolved with missing | missing
  · exact missing.elim
  · cases missing.property

private theorem finiteOriginalPrefixes : finitePrepared.OriginalPrefixes finiteNamed := by
  intro index
  cases index <;> exact ⟨⟨none, .absent⟩, (by intro contradiction; cases contradiction), rfl⟩

private theorem written_finite_upper_licensed : finitePrepared.UpperLicenses finiteNamed := by
  intro point
  have exactPoint := only_finite_parent point
  subst point
  change (locatedFiniteSymbols finiteParentIndex).code.Licensed finiteJoinedScope.domains chain _
  rw [compiled_finite_call_keeps_child]
  refine .apply finiteOldOp finiteOldArguments ?_ (fun guard => (guardless_finite_old guard).elim)
  intro slot
  rcases slot with absent | marker
  · exact absent.elim
  · cases marker
    refine .apply finiteChildOp finiteChildArguments ?_ (fun guard => (guardless_finite_child guard).elim)
    intro slot
    rcases slot with absent | marker
    · exact absent.elim
    · cases marker
      exact .var finiteParentSlot

private theorem written_finite_licenses :
    SignatureOutputGuardAssembly.Licenses earlier finiteScopes finiteReadings finiteRequestFamily finiteChecks finiteReify
      finitePlans locatedFiniteSymbols finiteNamed :=
  ⟨SignatureOutputGuardAssembly.prefixes_of_original earlier finiteScopes finiteReadings finiteRequestFamily finiteChecks
    finiteReify finitePlans locatedFiniteSymbols finiteNamed finiteOriginalPrefixes, written_finite_upper_licensed⟩

private abbrev finiteEvidence :=
  SignatureOutputGuardAssembly.admission earlier finiteScopes finiteReadings finiteRequestFamily finiteChecks
    finiteReify finitePlans locatedFiniteSymbols finiteNamed written_finite_licenses

private abbrev finiteRuntime := SignatureOutputGeneratedGuardDriver.expandedRuntime inheritedState nativeScope finiteLocations finiteRequests
  finiteProfiles finiteProvides

private def parentFiniteCompanion : CompanionWithOutput finiteFixture.beta :=
  Classical.choice (CompanionWithOutput.available finiteFixture.beta (fun _ => rfl) (fun _ => rfl))

private def finiteInstalled : SignatureOutputComputationAppend.Installed finiteRuntime finitePrepared.additions :=
  ⟨finiteEvidence, fun address => by
    cases address with
    | inl index =>
      cases index
      · exact finiteFixture.reading
      · exact selectedJRead
    | inr parent =>
      have exactPoint := only_finite_parent parent
      subst parent
      exact parentFiniteCompanion.reading⟩

private def nativeFiniteAssembly :
    SignatureOutputLocatedMethodDriver.AcceptedWithNumbering inheritedState nativeScope finiteLocations finiteRequests finiteProvides printing rfl
      finiteReifyFamily finiteRepresentations numbers :=
  ⟨_, (Option.some_get finiteFixture.declares).symm, finiteProfiles, finite_profile_reads, finitePrepared, finiteInstalled⟩

/-- The numbered public compiler checks the actual finite callback,
    placing its selected J at the ordinal read by the native registration. -/
theorem written_finite_j_argument_compiles :
    SignatureOutputLocatedMethodDriver.compileWithLocatedMethods inheritedState nativeScope finiteLocations finiteRequests finiteProvides
      printing rfl finiteReifyFamily finiteRepresentations (finite := numbers) = some nativeFiniteAssembly :=
  SignatureOutputLocatedMethodDriver.compileWithLocatedMethods_replay_numbered _ _ _ _ _ _ _ _ _ numbers nativeFiniteAssembly

private abbrev unnumberedLocatedFiniteReader :=
  SignatureOutputLocatedMethodDriver.locatedReader inheritedState nativeScope finiteLocations finiteRequests finiteProvides
    printing rfl finiteProfiles (finiteRepresentations finiteProfiles)

private theorem without_numbering_misses_located :
    unnumberedLocatedFiniteReader.read finiteParentIndex = none := by
  cases found : unnumberedLocatedFiniteReader.read finiteParentIndex with
  | none => rfl
  | some supported =>
    obtain ⟨call⟩ := SignatureLocatedClosureDispatch.Dispatches.finite_requires_numbering _ _ _ _ _ _ supported.derives
    have rejected := call.numbered
    change none = some call.numbering at rejected
    cases rejected

private abbrev unnumberedFiniteReader :=
  SignatureOutputLocatedMethodDriver.methodReader inheritedState nativeScope finiteLocations finiteRequests finiteProvides
    printing rfl finiteProfiles (finiteRepresentations finiteProfiles)

theorem finite_method_without_numbering_is_rejected :
    unnumberedFiniteReader.read finiteParentIndex = none := by
  cases found : unnumberedFiniteReader.read finiteParentIndex with
  | none => rfl
  | some supported =>
    have routed := (MethodReader.orElse_iff finiteGate unnumberedLocatedFiniteReader finiteParentIndex).mp
      (Option.isSome_of_eq_some found)
    rcases routed with earlier | located
    · rw [finiteGate_declines] at earlier
      cases earlier
    · rw [without_numbering_misses_located] at located
      cases located

/-- The same declaration that compiles with the registered layout
    fails the public compiler when that numbering is unavailable. -/
theorem written_finite_j_argument_requires_numbering :
    SignatureOutputLocatedMethodDriver.compileWithLocatedMethods inheritedState nativeScope finiteLocations finiteRequests finiteProvides
      printing rfl finiteReifyFamily finiteRepresentations = none := by
  cases found : SignatureOutputLocatedMethodDriver.compileWithLocatedMethods inheritedState nativeScope finiteLocations
      finiteRequests finiteProvides printing rfl finiteReifyFamily finiteRepresentations with
  | none => rfl
  | some accepted =>
    rcases accepted with ⟨telescope, declared, actualProfiles, inferred, prepared, installed⟩
    have shares := Option.some.inj (inferred.symm.trans finite_profile_reads)
    subst actualProfiles
    have chosen := SignatureOutputGeneratedGuardDriver.readMethods_exact
      inheritedState nativeScope finiteLocations finiteRequests finiteProfiles unnumberedFiniteReader prepared.methodsRead finiteParentIndex
    rw (config := { transparency := .default }) [finite_method_without_numbering_is_rejected] at chosen
    cases chosen

private abbrev finiteParentAddr : CompanionAddresses finiteSites := .inl false
private abbrev finiteChildAddr : CompanionAddresses finiteSites := .inl true
private abbrev finiteCompanionAddr : CompanionAddresses finiteSites := .inr finiteParentIndex

private abbrev finiteCompiled := finiteInstalled.step.next.compiled
private abbrev finiteSeed := finiteInstalled.seed earlierSuccessors
private abbrev actualFiniteRows := finiteInstalled.freeRows earlierSuccessors
private abbrev finiteCarrier := (finiteCompiled.Free finiteSeed).carrier ()
private abbrev finiteUnit := (finiteInstalled.unit earlierSuccessors).component ()
private abbrev finiteBetaRow := finiteInstalled.generatedRow earlierSuccessors finiteParentAddr PUnit.unit
private abbrev finiteChildRow := finiteInstalled.generatedRow earlierSuccessors finiteChildAddr PUnit.unit

private theorem finite_parent_meaning :
    finiteRuntime.interpretation finiteParentAddr finiteFixture.reading = finiteFixture.checked.interpretation := by
  rfl

private theorem finite_companion_meaning :
    finiteRuntime.interpretation finiteCompanionAddr parentFiniteCompanion.reading =
      parentFiniteCompanion.companionInterpretation finiteFixture.checked.interpretation := by
  rfl

/-- The lower face remains the generated reflexive companion of the
    outer computation, using its actual written J method. -/
theorem finite_call_lower_is_companion :
    finiteCarrier.restrict (finiteInstalled.observedOutput earlierSuccessors finiteParentAddr PUnit.unit) (CubeSub.close false) =
      finiteInstalled.observedOutput earlierSuccessors finiteCompanionAddr PUnit.unit := by
  have faces := finiteInstalled.observedOutput_beta_faces earlierSuccessors finiteParentAddr PUnit.unit finiteFixture.beta rfl parentFiniteCompanion
  have replay := finiteInstalled.observedOutput_exact earlierSuccessors finiteCompanionAddr PUnit.unit
  change finiteInstalled.observedOutput earlierSuccessors finiteCompanionAddr PUnit.unit =
    finiteUnit.apply (parentFiniteCompanion.reading.evaluate (finiteRuntime.interpretation finiteCompanionAddr parentFiniteCompanion.reading)
      PUnit.unit) at replay
  have lower := replay.trans (congrArg (fun meaning => finiteUnit.apply (parentFiniteCompanion.reading.evaluate meaning PUnit.unit))
    finite_companion_meaning)
  have first := faces.1
  change finiteCarrier.restrict (finiteInstalled.observedOutput earlierSuccessors finiteParentAddr PUnit.unit) (CubeSub.close false) =
    finiteUnit.apply (parentFiniteCompanion.reading.evaluate (parentFiniteCompanion.companionInterpretation
      (finiteRuntime.interpretation finiteParentAddr finiteFixture.reading)) PUnit.unit) at first
  exact (first.trans (congrArg (fun meaning => finiteUnit.apply
    (parentFiniteCompanion.reading.evaluate (parentFiniteCompanion.companionInterpretation meaning) PUnit.unit))
    finite_parent_meaning)).trans lower.symm

private abbrev finiteSignedPath : finiteCompiled.scope.direct.Cell :=
  SignatureAppendedComputationGuards.freshName earlier finiteExpanded finitePairs finiteSpelling locatedFiniteSymbols
    finiteRawDomains finiteDomainRead finiteParentIndex

private theorem finite_signed_subject : finiteCompiled.written.cell finiteSignedPath = finiteParentOp :=
  SignatureAppendedComputationGuards.fresh_subject earlier finiteExpanded finitePairs finiteSpelling locatedFiniteSymbols
    finiteRawDomains finiteDomainRead finiteParentIndex

private theorem finite_signed_degree : finiteCompiled.written.dimension finiteSignedPath = 0 :=
  SignatureAppendedComputationGuards.fresh_dimension earlier finiteExpanded finitePairs finiteSpelling locatedFiniteSymbols
    finiteRawDomains finiteDomainRead finiteParentIndex

private theorem finite_signed_upper : HEq ((finiteCompiled.written.identity finiteSignedPath).endpoint true) (locatedFiniteSymbols finiteParentIndex).code := by
  have compare :
      ∀ {first next : (d : Nat) × DeclarativeRaw.Named.Cell Nat finiteHeader.names d},
        first = next → ∀ (start : first.2.Checked) (finish : next.2.Checked),
          HEq start finish → HEq (start.ends true).code (finish.ends true).code := by
    rintro _ _ rfl start finish same
    obtain rfl := eq_of_heq same
    rfl
  exact compare
    (SignatureAppendedComputationGuards.fresh_named_cell earlier finiteExpanded finitePairs finiteSpelling locatedFiniteSymbols
      finiteRawDomains finiteDomainRead finiteParentIndex)
    (finiteCompiled.scope.cells finiteSignedPath)
    (SignatureAppendedComputationGuards.checkedCell earlier finiteExpanded (finitePairs finiteParentIndex) (finiteSpelling finiteParentIndex)
      (locatedFiniteSymbols finiteParentIndex))
    (SignatureAppendedComputationGuards.fresh_cell_exact earlier finiteExpanded finitePairs finiteSpelling locatedFiniteSymbols
      finiteRawDomains finiteDomainRead finiteParentIndex)

private def finiteNativeRow : earlierSuccessors.Row oldOp :=
  cast (congrArg (fun operation => earlierSuccessors.Row operation) finite_preserves_original_constructor) nativeFinite.row

private theorem finite_row_reads_seven :
    earlierSuccessors.input finiteNativeRow (Sum.inr PUnit.unit) = (7 : Nat) :=
  (old_row_input_retag finite_preserves_original_constructor nativeFinite.row).trans finite_checks_actual_j_row

private def finiteOldSeed : finiteSeed.Row finiteOldOp :=
  (finiteInstalled.batch.original (finiteInstalled.step.seedRows earlierSuccessors)).row finiteNativeRow

private def finiteOldRow : actualFiniteRows.Row finiteOldOp :=
  (finiteCompiled.unitRows finiteSeed).row finiteOldSeed


private theorem finite_child_runtime_meaning :
    finiteRuntime.interpretation finiteChildAddr selectedJRead = childChecked.interpretation := by
  rfl

/-- The row installed for the actual selected J still computes its
    original Nat observation in the extended free model. -/
theorem finite_j_argument_free_output :
    finiteInstalled.observedOutput earlierSuccessors finiteChildAddr PUnit.unit = finiteUnit.apply (7 : Nat) := by
  have replay := finiteInstalled.observedOutput_exact earlierSuccessors finiteChildAddr PUnit.unit
  change finiteInstalled.observedOutput earlierSuccessors finiteChildAddr PUnit.unit =
    finiteUnit.apply (selectedJRead.evaluate (finiteRuntime.interpretation finiteChildAddr selectedJRead) PUnit.unit) at replay
  exact replay.trans (congrArg finiteUnit.apply
    ((congrArg (fun sense => selectedJRead.evaluate sense PUnit.unit)
      (finite_child_runtime_meaning.trans child_chart_exact)).trans (selected_j_at_seven PUnit.unit)))

private abbrev finiteChildSlot : (finiteHeader.signature.head finiteChildOp).inputs.scope.Variable := Sum.inr PUnit.unit

private theorem finite_child_tuple_seven :
    childChecked.operandTuple (finiteProvides true (exactFinitePlace true)) (Sum.inr PUnit.unit) = (7 : Nat) :=
  written_input_is_seven finiteFixture

set_option maxHeartbeats 1100000 in
private theorem checked_finite_j_upper {op : finiteHeader.signature.Operation} {dimension : Nat}
    (path : Signature.IdentityConstructor finiteHeader.signature op dimension)
    (subject : op = finiteParentOp) (degree : dimension = 0)
    (cap : HEq (path.endpoint true) (locatedFiniteSymbols finiteParentIndex).code)
    (licensed : let actual : actualFiniteRows.Row op := subject.symm ▸ finiteBetaRow
      DemandTerm.Eval actualFiniteRows (fun slot => actualFiniteRows.input actual slot) ((path.endpoint true).lower chain)
        (((finiteCompiled.Free finiteSeed).carrier _).restrict (actualFiniteRows.output actual) (path.face true))) :
    finiteCarrier.restrict (finiteInstalled.observedOutput earlierSuccessors finiteParentAddr PUnit.unit)
      (CubeSub.close true) = actualFiniteRows.output finiteOldRow := by
  subst op
  subst dimension
  let values := fun slot => actualFiniteRows.input finiteBetaRow slot
  change DemandTerm.Eval actualFiniteRows values ((path.endpoint true).lower chain)
    (finiteCarrier.restrict (finiteInstalled.observedOutput earlierSuccessors finiteParentAddr PUnit.unit)
      (CubeSub.close true)) at licensed
  rw (config := { transparency := .default }) [eq_of_heq cap, compiled_finite_call_keeps_child] at licensed
  have childInput : actualFiniteRows.input finiteChildRow finiteChildSlot = finiteUnit.apply (7 : Nat) :=
    ((finiteInstalled.generated_exact earlierSuccessors finiteChildAddr PUnit.unit).1 finiteChildSlot).trans
      (congrArg finiteUnit.apply finite_child_tuple_seven)
  have parentInput : values finiteParentSlot = finiteUnit.apply (7 : Nat) :=
    ((finiteInstalled.generated_exact earlierSuccessors finiteParentAddr PUnit.unit).1 finiteParentSlot).trans
      (congrArg finiteUnit.apply (written_input_is_seven finiteFixture))
  have oldInput : actualFiniteRows.input finiteOldRow (Sum.inr PUnit.unit) = finiteUnit.apply (7 : Nat) :=
    ((finiteCompiled.unitRows finiteSeed).input (op := finiteOldOp) finiteOldSeed (Sum.inr PUnit.unit)).trans
      (congrArg finiteUnit.apply finite_row_reads_seven)
  have child :
      DemandTerm.Eval actualFiniteRows values ((Signature.Code.apply finiteChildOp finiteChildArguments).lower chain)
        (actualFiniteRows.output finiteChildRow) :=
    DemandTerm.Eval.call (records := actualFiniteRows) (op := finiteChildOp) _ finiteChildRow (fun slot => by
      rcases slot with absent | marker
      · exact absent.elim
      · cases marker
        exact (parentInput.trans childInput.symm) ▸ DemandTerm.Eval.var (records := actualFiniteRows) (env := values) finiteParentSlot)
  exact TargetEvaluation.unique actualFiniteRows values (finiteCompiled.free_full finiteSeed).functional _ licensed
    (DemandTerm.Eval.call (records := actualFiniteRows) (op := finiteOldOp) _ finiteOldRow (fun slot => by
      rcases slot with absent | marker
      · exact absent.elim
      · cases marker
        exact (finite_j_argument_free_output.trans oldInput.symm) ▸ child))

/-- The upper guard uses the generated J row as the old call's input.
    It returns the row originally selected by the native successor. -/
theorem finite_call_upper_is_original_row :
    finiteCarrier.restrict (finiteInstalled.observedOutput earlierSuccessors finiteParentAddr PUnit.unit)
      (CubeSub.close true) = actualFiniteRows.output finiteOldRow := by
  apply checked_finite_j_upper (finiteCompiled.written.identity finiteSignedPath)
    finite_signed_subject finite_signed_degree finite_signed_upper
  exact (finiteCompiled.original_endpoint actualFiniteRows (finiteCompiled.free_is_source_model finiteSeed) finiteSignedPath true
    (finite_signed_subject.symm ▸ finiteBetaRow)).2

theorem finite_call_upper_is_eight :
    finiteCarrier.restrict (finiteInstalled.observedOutput earlierSuccessors finiteParentAddr PUnit.unit)
      (CubeSub.close true) = finiteUnit.apply (8 : Nat) :=
  finite_call_upper_is_original_row.trans
    (((finiteCompiled.unitRows finiteSeed).output (op := finiteOldOp) finiteOldSeed).trans
      (congrArg (fun input : Nat => finiteUnit.apply (Nat.succ input)) finite_row_reads_seven))

theorem finite_j_call_old_tag :
    finiteHeader.names.lookup (Sum.inl (2 : Nat), []) = some finiteOldOp :=
  rfl

end GeneratedFiniteJArgument

end GeneratedInheritedJArgument

namespace LetBoundJ

open SignatureComputationScopes (State followWithOutput stepWithOutput)
open SignatureLocatedClosureDispatch
open SignatureOutputDeclarationScope (locateComputation)

private abbrev newValue := nativeNat context 8
private abbrev boundScope : State.{0} Value := ⟨context, .core newValue :: inheritedLocals⟩
private abbrev childBetaSource : Occurrence inheritedRegistry := .jBeta (.localVar 1) (.localVar 3) (.localVar 0)
private abbrev childJSource : Occurrence inheritedRegistry :=
  .j (.localVar 1) (.localVar 3) (.localVar 0) (.localVar 1) (.refl (.localVar 1))

private def childBeta :
    CheckedBetaWithOutput inheritedRegistry inheritedEnv inheritedExternal inheritedFull inheritedSupplier
      inheritedAdapter inheritedOutput boundScope.locals (.localVar 1) (.localVar 3) (.localVar 0)
      (.core (Binding.beta (successorMotive 8).1 (successorMotive 8).2.1 (successorMotive 8).2.2)) :=
  ⟨⟨inheritedCenter, rfl, inheritedBinder, rfl, inheritedMotiveName, rfl, newValue, rfl,
    (successorMotive 8).1, (successorMotive 8).2.1, (successorMotive 8).2.2,
    (Classical.choose_spec (successor_motive_exists 8)).1⟩, rfl⟩

private def childCompanion : CompanionWithOutput childBeta :=
  Classical.choice (CompanionWithOutput.available childBeta (fun _ => rfl) (fun _ => rfl))

private abbrev childRead :
    ReadingWithOutput inheritedEnv inheritedExternal inheritedFull inheritedSupplier inheritedAdapter inheritedOutput
      boundScope.locals childJSource :=
  childCompanion.reading

private abbrev childKernel := childCompanion.checked.kernel
private abbrev childInputs := childCompanion.checked.inputs
private abbrev childCode := childInputs.motiveJudgement.atArguments childKernel.arguments.identity
private abbrev childMember : MemberAt childCode :=
  cast (congrArg SectionAt (Expr.result_type childInputs.motiveJudgement childKernel.arguments)) childKernel.sectionAt

private theorem child_at_code : childCode = naturalCode context := by
  have arg := congrArg (fun parameters => childInputs.motiveJudgement.atArguments parameters.identity) childCompanion.canonical
  have selected := congrArg (fun prepared => prepared.binder.refl.thenMap prepared.motiveJudgement.code) childCompanion.sameInputs
  exact arg.trans (selected.trans
    ((congrArg inheritedBinder.refl.thenMap (Classical.choose_spec (successor_motive_exists 8)).2).trans inherited_method_type))

private abbrev method : Raw inheritedRegistry := .letE inheritedCall childJSource.raw
private abbrev relative : Position method childJSource.raw := .descend .here .letBody

theorem exact_new_binding_path :
    followWithOutput inheritedRegistry inheritedEnv inheritedExternal inheritedFull inheritedSupplier
      inheritedAdapter inheritedOutput nativeScope relative = some boundScope := by
  change (stepWithOutput inheritedRegistry inheritedEnv inheritedExternal inheritedFull inheritedSupplier
    inheritedAdapter inheritedOutput nativeScope (.letBody (value := inheritedCall) (body := childJSource.raw))) = _
  simp only [stepWithOutput, native_inherited_call_reads, Option.map_some]
  rfl

theorem exact_native_let_method :
    inheritedRead context inheritedLocals method = some childRead.lexicalValue := by
  change (inheritedRead context inheritedLocals inheritedCall).bind
    (fun value => inheritedRead context (value :: inheritedLocals) childJSource.raw) = _
  rw [native_inherited_call_reads, Option.bind_some]
  exact childRead.lexical_exact

private theorem child_erases : childRead.lexicalValue.eraseCore = some childKernel.output :=
  congrArg Value.eraseCore childCompanion.checked.exactOutput.symm

private theorem parentMotive_exists :
    ∃ data, Binding.motive nativeIdentity inheritedBinder inheritedMotiveName childKernel.output = some data ∧
      data.1.code = inheritedMotiveName.name := by
  let expected := inheritedBinder.refl.thenMap inheritedMotiveName.name
  have agrees : childCode = expected := child_at_code.trans inherited_method_type.symm
  let converted : MemberAt expected := agrees ▸ childMember
  have convertedAt : nativeIdentity.member (expected := expected) childMember = some converted :=
    (nativeIdentity.member_eq_some childMember converted).mpr ⟨agrees, rfl⟩
  unfold Binding.motive
  change ∃ data, (nativeIdentity.member (expected := expected) childMember).bind _ = some data ∧ _
  rw [convertedAt]
  exact ⟨_, rfl, rfl⟩

private def parentMotive := Classical.choose parentMotive_exists
private abbrev parentSource : Occurrence inheritedRegistry := .jBeta (.localVar 0) (.localVar 2) method

private def parentBeta :
    CheckedBetaWithOutput inheritedRegistry inheritedEnv inheritedExternal inheritedFull inheritedSupplier
      inheritedAdapter inheritedOutput nativeScope.locals (.localVar 0) (.localVar 2) method
      (.core (Binding.beta parentMotive.1 parentMotive.2.1 parentMotive.2.2)) :=
  ⟨⟨inheritedCenter, rfl, inheritedBinder, rfl, inheritedMotiveName, rfl, childKernel.output, by
      change (inheritedRead context inheritedLocals method).bind Value.eraseCore = _
      rw [exact_native_let_method]
      exact child_erases,
    parentMotive.1, parentMotive.2.1, parentMotive.2.2, (Classical.choose_spec parentMotive_exists).1⟩, rfl⟩

private abbrev parentRead :
    ReadingWithOutput inheritedEnv inheritedExternal inheritedFull inheritedSupplier inheritedAdapter inheritedOutput
      inheritedLocals parentSource :=
  .computation parentBeta

theorem native_both_computations_check :
    inheritedRead context inheritedLocals parentSource.raw = some parentRead.lexicalValue ∧
    inheritedRead context boundScope.locals childJSource.raw = some childRead.lexicalValue :=
  ⟨parentRead.lexical_exact, childRead.lexical_exact⟩

private def childFamily : SignatureInferredResultSorts.Candidate sortNames natDiagram childRead.binder.scope :=
  ⟨(), (), rfl, naturalCode _, SignatureInferredResultRealization.projection PresheafNat.natKan _⟩

private theorem child_family_exact : childRead.motive.code = childFamily.code := by
  have transport (inputs : InputsWithOutput inheritedRegistry inheritedEnv inheritedExternal inheritedFull inheritedSupplier
      inheritedAdapter inheritedOutput context boundScope.locals (.localVar 1) (.localVar 3) (.localVar 0))
      (same : inputs = childBeta.inputs) :
      inputs.motiveJudgement.code = naturalCode inputs.binder.scope := by
    subst inputs
    exact (Classical.choose_spec (successor_motive_exists 8)).2.trans
      (SignatureInferredResultRealization.code_reindex PresheafNat.natKan inheritedBinder.forget)
  exact transport childInputs childCompanion.sameInputs

private def classNew :
    Classifies (J := sorts) (SortLabel := Unit) (VarLabel := Nat) context :=
  fun _ _ _ index core shape grade =>
    index = 0 ∧ core = newValue ∧ shape = .literal () 0 ∧ grade = ((), 0)

private def childRequest : Request sortNames natDiagram Nat boundScope childRead :=
  ⟨⟨0, PUnit.unit⟩, Labels.numeric, classNew, fun index _ => decide (index = 0), sortEq, [childFamily]⟩

private def newSlot :
    Unique sortNames classNew (PrefixState.empty (J := sorts) (VarLabel := Nat)) 0 newValue :=
  ⟨⟨.literal () 0, ((), 0), .literal rfl, rfl, rfl, rfl, rfl⟩,
    fun ⟨_, _, _, _, _, rfl, rfl⟩ => rfl⟩

private def childTrace : childRequest.Trace :=
  .omitted (.core (nativeNat context 7)) rfl (nativeNat context 7) rfl rfl
    (.omitted (.core inheritedCenter) rfl inheritedCenter rfl rfl
      (.retained (.core newValue) rfl newValue rfl rfl newSlot .done))

private theorem child_accepts : childRequest.readSort.isSome :=
  (SignatureInferredResultSorts.resolve_iff nativeIdentity childRead.motive.code
    sortEq childRequest.catalog).mpr
    ⟨childFamily, List.mem_singleton_self _, child_family_exact, fun _other found _ =>
      congrArg SignatureInferredResultSorts.Candidate.sort (List.mem_singleton.mp found)⟩

private def childChecked : childRequest.Checked :=
  ⟨childTrace, SignatureInferredParameters.infer_replay Labels.numeric sortNames boundScope classNew childRequest.retain
    childTrace, childRequest.readSort.get child_accepts, (Option.some_get child_accepts).symm⟩

private theorem childProvided : childRequest.ProvidesInputs := by
  intro _ _ _ _ index core shape profile selected
  change index = 0 ∧ core = newValue ∧ shape = .literal () 0 ∧ profile = ((), 0) at selected
  obtain ⟨rfl, rfl, rfl, rfl⟩ := selected
  exact ⟨(8 : Nat), native_read_literal 8⟩

private abbrev rawSlot : childChecked.trace.final.Scope := Sum.inr PUnit.unit
private abbrev childSlot := childChecked.trace.typedSlot rawSlot

theorem exact_new_child_origin :
    childChecked.trace.final.origin (childChecked.trace.rawSlot childSlot) = 0 :=
  congrArg childChecked.trace.final.origin (childChecked.trace.raw_typed rawSlot)

theorem new_child_operand_eight :
    childChecked.operandTuple childProvided childSlot = (8 : Nat) := by
  let origin := childChecked.inputOrigin childSlot
  have named := (congrArg (fun index => boundScope.locals[index]?) exact_new_child_origin).symm.trans origin.found
  have exactValue : origin.value = .core newValue := (Option.some.inj named).symm
  have erased := origin.read
  rw [exactValue] at erased
  have exactCore : origin.core = newValue := (Option.some.inj erased).symm
  have exactRead := (childChecked.operand_exact childProvided childSlot).2.2
  change ordinaryNativeRead context (d := 0) origin.core = some (childChecked.operandTuple childProvided childSlot) at exactRead
  rw [exactCore] at exactRead
  exact Option.some.inj (exactRead.symm.trans (native_read_literal 8))

private abbrev letRoot : Raw inheritedRegistry := .letE parentSource.raw (.localVar 1)
private abbrev letWritten : List (SignatureLargeFormations.Raw (Raw inheritedRegistry)) := [.decode letRoot]
private def letDeclaration : SignatureGeneratedDeclarationProgram.DeclarationAddress letWritten letRoot := .first .decode
private abbrev letParentPosition : Position letRoot parentSource.raw := .descend .here .letValue

private abbrev letParentLocation : SignatureOutputDeclarationAppend.Location inheritedState (registry := inheritedRegistry) letWritten :=
  ⟨letRoot, letDeclaration, parentSource, letParentPosition⟩

private abbrev letChildLocation : SignatureOutputDeclarationAppend.Location inheritedState (registry := inheritedRegistry) letWritten :=
  SignatureLocatedBasedMethod.descendantLocation inheritedState letParentLocation childJSource rfl relative

private theorem let_parent_declares :
    (SignatureCompleteSignature.elaborate inheritedTypeHost context inheritedLocals letWritten).isSome := by
  have bound : inheritedRead context inheritedLocals letRoot =
      some (.core (.code (Term.named (naturalCode context)))) :=
    congrArg (fun result => result.bind (fun value : Value context => some ((value :: inheritedLocals)[1])))
      parentRead.lexical_exact
  have code : inheritedTypeHost.code context inheritedLocals letRoot = some (Term.named (naturalCode context)) := by
    change (inheritedRead context inheritedLocals letRoot).bind _ = _
    rw [bound]
    rfl
  apply Option.isSome_of_eq_some
  apply (SignatureCompleteSignature.elaborate_iff inheritedTypeHost).mpr
  exact .extend ⟨_, .decode code, rfl⟩ (.empty _ _)

private theorem let_parent_locates :
    locateComputation inheritedRegistry inheritedEnv inheritedExternal inheritedFull inheritedSupplier inheritedOutput
      nativeScope letDeclaration letParentPosition = some ⟨nativeScope, parentRead⟩ := by
  unfold locateComputation
  change (some nativeScope).bind _ = _
  let stamp (actual : ReadingWithOutput inheritedEnv inheritedExternal inheritedFull inheritedSupplier inheritedAdapter
      inheritedOutput inheritedLocals parentSource) :
      SignatureOutputInferredSites.ScopedReading (external := inheritedExternal) (full := inheritedFull)
        (supplier := inheritedSupplier) (output := inheritedOutput) parentSource :=
    ⟨nativeScope, actual⟩
  exact congrArg (Option.map stamp)
    (readWithOutput_replay inheritedEnv inheritedExternal inheritedFull inheritedSupplier inheritedAdapter inheritedOutput
      inheritedLocals parentRead)

theorem let_locates_checked_child :
    locateComputation inheritedRegistry inheritedEnv inheritedExternal inheritedFull inheritedSupplier inheritedOutput
      nativeScope letChildLocation.declaration letChildLocation.position = some ⟨boundScope, childRead⟩ := by
  have expansion := SignatureLocatedBasedMethod.descendant_replay inheritedState inheritedEnv inheritedExternal inheritedFull
    inheritedSupplier inheritedOutput nativeScope letParentLocation childJSource rfl relative
    ⟨nativeScope, parentRead⟩ let_parent_locates
  let stamp (read : ReadingWithOutput inheritedEnv inheritedExternal inheritedFull inheritedSupplier inheritedAdapter
      inheritedOutput boundScope.locals childJSource) :
      SignatureOutputInferredSites.ScopedReading (external := inheritedExternal) (full := inheritedFull)
        (supplier := inheritedSupplier) (output := inheritedOutput) childJSource := ⟨boundScope, read⟩
  exact expansion.trans (Option.bind_eq_some_iff.mpr ⟨boundScope, exact_new_binding_path,
    congrArg (Option.map stamp)
      (readWithOutput_replay inheritedEnv inheritedExternal inheritedFull inheritedSupplier inheritedAdapter inheritedOutput
        boundScope.locals childRead)⟩)

private def letLocations : Bool → SignatureOutputDeclarationAppend.Location inheritedState (registry := inheritedRegistry) letWritten
  | false => letParentLocation
  | true => letChildLocation

private abbrev LetLocation (index : Bool) :=
  Located inheritedState (environment := inheritedEnv) (external := inheritedExternal)
    (full := inheritedFull) (supplier := inheritedSupplier) (output := inheritedOutput) nativeScope letLocations index

private def letLocated : (index : Bool) → LetLocation index
  | false => ⟨⟨nativeScope, parentRead⟩, let_parent_locates⟩
  | true => ⟨⟨boundScope, childRead⟩, let_locates_checked_child⟩

private def parentFamily : SignatureInferredResultSorts.Candidate sortNames natDiagram parentRead.binder.scope :=
  ⟨(), (), rfl, naturalCode _, SignatureInferredResultRealization.projection PresheafNat.natKan _⟩

private def parentRequest : Request sortNames natDiagram Nat nativeScope parentRead :=
  ⟨⟨0, PUnit.unit⟩, Labels.numeric, classify, retain, sortEq, [parentFamily]⟩

private theorem parent_accepts : parentRequest.readSort.isSome :=
  (SignatureInferredResultSorts.resolve_iff nativeIdentity parentRead.motive.code sortEq parentRequest.catalog).mpr
    ⟨parentFamily, List.mem_singleton_self _,
      (Classical.choose_spec parentMotive_exists).2.trans
        (SignatureInferredResultRealization.code_reindex PresheafNat.natKan inheritedBinder.forget),
      fun _other found _ => congrArg SignatureInferredResultSorts.Candidate.sort (List.mem_singleton.mp found)⟩

private abbrev letEarlierReading : WrittenSuccessor := ⟨inheritedCall, 8, native_inherited_call_reads⟩

private def letPrinting : SignatureOutputInheritedMethodReader.Printing earlier := ⟨id, printToken⟩

private def parentChecked : parentRequest.Checked :=
  ⟨letEarlierReading.trace, SignatureInferredParameters.infer_replay Labels.numeric sortNames nativeScope classify retain
    letEarlierReading.trace, parentRequest.readSort.get parent_accepts, (Option.some_get parent_accepts).symm⟩

private def letRequests (index : Bool) (located : LetLocation index) :
    Request sortNames natDiagram Nat located.val.1 located.val.2 := by
  have same := Located.unique inheritedState nativeScope letLocations (letLocated index) located
  subst located
  cases index
  · exact parentRequest
  · exact childRequest

private theorem letProvides (index : Bool) (located : LetLocation index) :
    (letRequests index located).ProvidesInputs := by
  have same := Located.unique inheritedState nativeScope letLocations (letLocated index) located
  subst located
  cases index
  · change letEarlierReading.request.ProvidesInputs
    exact letEarlierReading.provides
  · change childRequest.ProvidesInputs
    exact childProvided

private def letProfiles : Profiles inheritedState nativeScope letLocations letRequests
  | false => ⟨letLocated false, parentChecked⟩
  | true => ⟨letLocated true, childChecked⟩

private theorem let_profiles_read :
    SignatureOutputDeclarationAppend.Exact.inferAll inheritedState nativeScope letLocations letRequests = some letProfiles :=
  SignatureOutputDeclarationAppend.Exact.inferAll_of_profiles _ _ _ _ letProfiles

open SignatureInferredComputationAssembly (BetaSites generatedPair)
open SignatureIntrinsicBoundaries (Symbolic Local)
open SignatureSymbolicClosures (Closure)
open SignatureNestedInheritedOperands (localEntry localTable_lookup)
open SignatureLocatedMethodReader (CallAt)

private abbrev letSites :=
  SignatureOutputDeclarationAppend.Exact.sites inheritedState nativeScope letLocations letRequests letProfiles
private abbrev letIndex : BetaSites letSites := ⟨false, True.intro⟩

private theorem only_let_parent (point : BetaSites letSites) : point = letIndex := by
  apply Subtype.ext
  rcases point with ⟨index, isBeta⟩
  cases index
  · rfl
  · exact False.elim isBeta

private abbrev letExpanded := withCompanions letSites
private abbrev letFresh := Allocated.checked (Token := Unit) letExpanded
private abbrev letHeader := Allocated.appendedHeader (Token := Unit) letExpanded earlier.compiled.headers
private abbrev letPairs := generatedPair letSites

private abbrev letScopes (index : Bool) := (letProfiles index).1.val.1
private abbrev letReadings (index : Bool) := (letProfiles index).1.val.2
private abbrev letRequestsAt (index : Bool) := letRequests index (letProfiles index).1
private abbrev letChecks (index : Bool) := (letProfiles index).2

private abbrev letSpelling (point : BetaSites letSites) :=
  SignatureOutputGuardAssembly.spellings (Token := Unit) letScopes letReadings letRequestsAt letChecks point

private abbrev letNames (point : BetaSites letSites) :=
  SignatureAppendedComputationGuards.variables earlier letExpanded (letPairs point) (letSpelling point)

private abbrev letOldStack :=
  SignatureOutputClosureMethods.entriesAt (state := nativeScope) (inference := parentRequest) letPrinting letSites letIndex
    (letSpelling letIndex) parentRead parentChecked rfl (letProvides false (letLocated false)) none

private abbrev letStack := SignatureClosureWidening.stack letFresh letOldStack

private abbrev parentLocal : Local earlier.compiled.headers (letNames letIndex) :=
  localEntry (state := nativeScope) (request := parentRequest) letPrinting parentChecked
    letSites letIndex rfl (letSpelling letIndex) (Sum.inr PUnit.unit)

private theorem before_widened_capture :
    letOldStack[1]? = some (some (.direct parentLocal.2.2)) :=
  SignatureSymbolicClosures.captureStack_retained (fun _ => none) 1
    (localTable_lookup (state := nativeScope) (request := parentRequest) letPrinting parentChecked
      letSites letIndex rfl (letSpelling letIndex) 1 (Sum.inr PUnit.unit) rfl)

private theorem widened_parent_capture :
    letStack[1]? = some (some (.direct (SignatureNestedInheritedOperands.widen letFresh parentLocal.2.2))) :=
  SignatureClosureWidening.stack_contains letFresh letOldStack before_widened_capture

private abbrev letCalls :=
  SignatureLocatedMethodReader.calls inheritedState letPrinting nativeScope letLocations letRequests letProfiles

private abbrev letHeadNames := SignatureLexicalBoundaryLowering.HeadNames.numeric earlier.compiled.headers
  letPrinting.oldRoot letPrinting.token

private def bindingCall : LocatedCall letCalls (.descend .here .letValue : Position method inheritedCall) :=
  ⟨resolvedSuccessor, rfl, taggedReference earlier.compiled.headers letFresh letHeadNames resolvedSuccessor, rfl⟩

private def bindingArguments :
    CallReference.Operands (joined := letHeader) (names := letNames letIndex) (selected := resolvedSuccessor) :=
  fun slot => by
    rcases slot with absent | marker
    · exact absent.elim
    · cases marker
      exact SignatureNestedInheritedOperands.widen letFresh parentLocal.2.2

private abbrev boundSymbol : Symbolic letHeader (letNames letIndex) () 0 :=
  bindingCall.reference.symbolic bindingArguments

private abbrev boundStack := some (Closure.direct boundSymbol) :: letStack

private def boundChildPacket :
    CallAt inheritedState letPrinting nativeScope letLocations letRequests letProfiles letIndex
      (letSpelling letIndex) boundStack true childJSource relative where
  routed := rfl
  arguments slot := by
    rcases slot with absent | marker
    · exact absent.elim
    · cases marker
      exact ⟨boundSymbol, rfl⟩

private theorem bound_child_packet_reads :
    SignatureLocatedMethodReader.readCall inheritedState letPrinting nativeScope letLocations letRequests
      letProfiles letIndex (letSpelling letIndex) childJSource relative boundStack = some ⟨true, boundChildPacket⟩ := by
  apply SignatureLocatedMethodReader.readCall_replay_unique _ _ _ _ _ _ _ _ boundChildPacket
  intro index exactAt
  cases index
  · have impossible := congrArg SignatureOutputDeclarationAppend.Location.source (exactAt.symm.trans boundChildPacket.routed)
    cases impossible
  · rfl

private abbrev boundChildSymbol :=
  boundChildPacket.symbolic inheritedState letPrinting nativeScope letLocations letRequests letProfiles letIndex
    (letSpelling letIndex) boundStack true childJSource relative

private abbrev boundChildLocal : Local letHeader (letNames letIndex) := ⟨(), 0, boundChildSymbol⟩

private abbrev letResolve := SignatureLocatedMethodReader.resolve inheritedState letPrinting nativeScope letLocations letRequests
  letProfiles letIndex (letSpelling letIndex)

private theorem bound_child_resolves :
    letResolve childJSource relative boundStack = some boundChildLocal := by
  let pack (found : SignatureLocatedMethodReader.LocatedCall inheritedState letPrinting nativeScope letLocations letRequests
      letProfiles letIndex (letSpelling letIndex) childJSource relative boundStack) : Local letHeader (letNames letIndex) :=
    ⟨_, _, found.2.symbolic inheritedState letPrinting nativeScope letLocations letRequests letProfiles letIndex
      (letSpelling letIndex) boundStack found.1 childJSource relative⟩
  exact congrArg (Option.map pack) bound_child_packet_reads

private def letWitness :
    SignatureLocatedMethodReader.Supported inheritedState letPrinting nativeScope letLocations letRequests
      letProfiles letIndex (letSpelling letIndex) letOldStack := by
  refine ⟨.direct boundChildSymbol, .letE ?_ (.based bound_child_resolves), boundChildSymbol, rfl⟩
  refine .call bindingCall (closures := fun slot => .direct (bindingArguments slot)) bindingArguments
    ?_ (fun _ => rfl)
  intro slot
  rcases slot with absent | marker
  · exact absent.elim
  · cases marker
    exact .localVar widened_parent_capture

private abbrev locatedLetRead :=
  SignatureLocatedMethodReader.read inheritedState letPrinting nativeScope letLocations letRequests
    letProfiles letIndex (letSpelling letIndex) letOldStack

private theorem located_let_found : locatedLetRead.isSome :=
  (SignatureLocatedClosureDispatch.compile_iff _ _ _ _ _ _ _ _ _ _ (calls := letCalls)).mpr ⟨letWitness⟩

private def locatedLetMethod := locatedLetRead.get located_let_found

private abbrev widenedParent := SignatureNestedInheritedOperands.widen letFresh parentLocal.2.2

private abbrev letOldRules := SignatureNestedInheritedOperands.structural letPrinting (letNames letIndex)

private theorem widened_old_capture {oldStack : List (Option (Closure earlier.compiled.headers (letNames letIndex)))}
    (same : SignatureClosureWidening.stack letFresh oldStack = letStack)
    {found : Closure earlier.compiled.headers (letNames letIndex)}
    (lookup : oldStack[1]? = some (some found)) :
    SignatureClosureWidening.closure letFresh found = .direct widenedParent := by
  have widened := SignatureClosureWidening.stack_contains letFresh oldStack lookup
  rw [same] at widened
  exact Option.some.inj (Option.some.inj (widened.symm.trans widened_parent_capture))

private theorem old_slot_readback_code {oldStack : List (Option (Closure earlier.compiled.headers (letNames letIndex)))}
    (same : SignatureClosureWidening.stack letFresh oldStack = letStack)
    {read : Symbolic earlier.compiled.headers (letNames letIndex) () 0}
    (found : (SignatureSymbolicClosures.visible earlier.compiled.headers (letNames letIndex) oldStack)[1]? =
      some (some ⟨(), 0, read⟩)) :
    (SignatureNestedInheritedOperands.widen letFresh read).code = widenedParent.code := by
  unfold SignatureSymbolicClosures.visible at found
  rw [List.getElem?_map] at found
  cases actual : oldStack[1]? with
  | none => rw [actual] at found; cases found
  | some stored =>
    cases stored with
    | none => rw [actual] at found; cases found
    | some closure =>
      have widened := widened_old_capture same actual
      rw [actual] at found
      have ordinary := Option.some.inj found
      obtain ⟨result, readback, agree⟩ := SignatureClosureWidening.readback_code letFresh ordinary
      rw [widened] at readback
      have equal := Option.some.inj readback
      have resultExact : widenedParent = result := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj equal).2)).2
      exact agree.symm.trans (congrArg Symbolic.code resultExact.symm)

private theorem old_slot_dispatch {oldStack : List (Option (Closure earlier.compiled.headers (letNames letIndex)))}
    (same : SignatureClosureWidening.stack letFresh oldStack = letStack)
    {closed : Closure earlier.compiled.headers (letNames letIndex)} {result : Symbolic earlier.compiled.headers (letNames letIndex) () 0}
    (has : SignatureSymbolicClosures.Dispatches earlier.compiled.headers (letNames letIndex) inheritedRegistry
      letHeadNames letOldRules oldStack (.localVar 1) closed)
    (settled : closed.readback = some ⟨(), 0, result⟩) :
    (SignatureNestedInheritedOperands.widen letFresh result).code = widenedParent.code := by
  cases has with
  | localVar lookup =>
    have widened := widened_old_capture same lookup
    obtain ⟨selected, readback, code⟩ := SignatureClosureWidening.readback_code letFresh settled
    rw [widened] at readback
    have equal := Option.some.inj readback
    have exactTerm : widenedParent = selected := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj equal).2)).2
    exact code.symm.trans (congrArg Symbolic.code exactTerm.symm)
  | ordinary parsed =>
    have value := Option.some.inj settled
    cases value
    cases parsed with
    | localVar found => exact old_slot_readback_code same found
    | extension _ impossible => exact impossible.elim

private abbrev letOldOp := Table.oldTyped oldTable (Allocated.table (Token := Unit) letExpanded) sortNames earlier.compiled.headers
  letFresh oldOp

private theorem widen_bound_call (operands : ∀ slot : Slot resolvedSuccessor.val,
    Symbolic earlier.compiled.headers (letNames letIndex) ((earlier.signature.head oldOp).inputs.scope.sort slot)
      ((earlier.signature.head oldOp).inputs.scope.cube slot))
    (operand : (SignatureNestedInheritedOperands.widen letFresh (operands (Sum.inr PUnit.unit))).code = widenedParent.code) :
    (SignatureNestedInheritedOperands.widen letFresh (Symbolic.call letHeadNames resolvedSuccessor operands)).code =
      boundSymbol.code := by
  change Signature.Code.apply letOldOp (fun slot => (SignatureNestedInheritedOperands.widen letFresh (operands slot)).code) =
    Signature.Code.apply letOldOp (fun slot => (bindingArguments slot).code)
  apply congrArg (Signature.Code.apply letOldOp)
  funext slot
  rcases slot with absent | marker
  · exact absent.elim
  · cases marker
    exact operand

private theorem legacy_binding_code {oldStack : List (Option (Closure earlier.compiled.headers (letNames letIndex)))}
    (same : SignatureClosureWidening.stack letFresh oldStack = letStack)
    {closed : Closure earlier.compiled.headers (letNames letIndex)}
    (has : SignatureSymbolicClosures.Dispatches earlier.compiled.headers (letNames letIndex) inheritedRegistry
      letHeadNames letOldRules oldStack inheritedCall closed) :
    ∃ body : Symbolic letHeader (letNames letIndex) () 0,
      SignatureClosureWidening.closure letFresh closed = .direct body ∧ body.code = boundSymbol.code := by
  cases has with
  | call selected resolved operands formal looked =>
    have exactBranch := Option.some.inj (resolved.symm.trans (show inheritedRegistry.check 2 [] = some resolvedSuccessor from rfl))
    subst selected
    exact ⟨_, rfl, widen_bound_call operands
      (old_slot_dispatch same (formal (Sum.inr PUnit.unit)) (looked (Sum.inr PUnit.unit)))⟩
  | ordinary parsed =>
    cases parsed with
    | call selected resolved operands formal =>
      have exactBranch := Option.some.inj (resolved.symm.trans (show inheritedRegistry.check 2 [] = some resolvedSuccessor from rfl))
      subst selected
      have slot : (SignatureNestedInheritedOperands.widen letFresh (operands (Sum.inr PUnit.unit))).code = widenedParent.code := by
        cases formal (Sum.inr PUnit.unit) with
        | localVar found => exact old_slot_readback_code same found
        | extension _ impossible => exact impossible.elim
      exact ⟨_, rfl, widen_bound_call operands slot⟩
    | extension _ impossible => exact impossible.elim

private theorem let_old_j_no_code {stack : List (Option (Local earlier.compiled.headers (letNames letIndex)))}
    {i d} {body : Symbolic earlier.compiled.headers (letNames letIndex) i d}
    (proof : SignatureIntrinsicBoundaries.Compiles earlier.compiled.headers (letNames letIndex)
      inheritedRegistry letHeadNames letOldRules stack childJSource.raw body) : False := by
  cases proof with
  | extension _ impossible => exact impossible

private theorem let_old_method_no_code {stack : List (Option (Local earlier.compiled.headers (letNames letIndex)))}
    {i d} {body : Symbolic earlier.compiled.headers (letNames letIndex) i d}
    (proof : SignatureIntrinsicBoundaries.Compiles earlier.compiled.headers (letNames letIndex)
      inheritedRegistry letHeadNames letOldRules stack method body) : False := by
  cases proof with
  | letE _ parsed => exact let_old_j_no_code parsed
  | letUnrepresented parsed => exact let_old_j_no_code parsed
  | extension _ impossible => exact impossible

private theorem let_old_j_no_closure {stack : List (Option (Closure earlier.compiled.headers (letNames letIndex)))}
    {closed : Closure earlier.compiled.headers (letNames letIndex)}
    (proof : SignatureSymbolicClosures.Dispatches earlier.compiled.headers (letNames letIndex) inheritedRegistry
      letHeadNames letOldRules stack childJSource.raw closed) : False := by
  cases proof with
  | ordinary parsed => exact let_old_j_no_code parsed

private theorem let_old_method_no_closure {stack : List (Option (Closure earlier.compiled.headers (letNames letIndex)))}
    {closed : Closure earlier.compiled.headers (letNames letIndex)}
    (proof : SignatureSymbolicClosures.Dispatches earlier.compiled.headers (letNames letIndex) inheritedRegistry
      letHeadNames letOldRules stack method closed) : False := by
  cases proof with
  | letE _ parsed => exact let_old_j_no_closure parsed
  | letUnrepresented parsed => exact let_old_j_no_closure parsed
  | ordinary parsed => exact let_old_method_no_code parsed

private abbrev letBase :
    SignatureLocatedClosureDispatch.BaseReader letHeader (letNames letIndex) inheritedRegistry method :=
  SignatureLocatedMethodReader.unchanged inheritedState letPrinting nativeScope letLocations letRequests
    letProfiles letIndex (letSpelling letIndex)

private abbrev LetDispatch {node : Raw inheritedRegistry} (position : Position method node)
    (stack : List (Option (Closure letHeader (letNames letIndex))))
    (chosen : Closure letHeader (letNames letIndex)) :=
  SignatureLocatedClosureDispatch.Dispatches letHeader (letNames letIndex) inheritedRegistry method
    letBase letResolve position stack chosen (calls := letCalls)

private theorem method_old_base_misses (stack : List (Option (Closure letHeader (letNames letIndex)))) :
    letBase (.here : Position method method) stack = none := by
  classical
  unfold letBase SignatureLocatedMethodReader.unchanged
  apply dite_eq_right
  rintro ⟨oldStack, _, found⟩
  exact let_old_method_no_closure ((SignatureSymbolicClosures.normalize earlier.compiled.headers
    (letNames letIndex) inheritedRegistry letHeadNames letOldRules oldStack method).get found).derives

private theorem child_old_base_misses (stack : List (Option (Closure letHeader (letNames letIndex)))) :
    letBase relative stack = none := by
  classical
  unfold letBase SignatureLocatedMethodReader.unchanged
  apply dite_eq_right
  rintro ⟨oldStack, _, found⟩
  exact let_old_j_no_closure ((SignatureSymbolicClosures.normalize earlier.compiled.headers
    (letNames letIndex) inheritedRegistry letHeadNames letOldRules oldStack childJSource.raw).get found).derives

private theorem base_binding_exact {actual : Closure letHeader (letNames letIndex)}
    {position : Position method inheritedCall} (found : letBase position letStack = some actual) :
    ∃ body : Symbolic letHeader (letNames letIndex) () 0, actual = .direct body ∧ body.code = boundSymbol.code := by
  classical
  unfold letBase SignatureLocatedMethodReader.unchanged SignatureLocatedMethodReader.unchangedNode at found
  split at found
  · rename_i ready
    have selected := Option.some.inj found
    subst actual
    exact legacy_binding_code (Classical.choose_spec ready).1
      ((SignatureSymbolicClosures.normalize earlier.compiled.headers (letNames letIndex) inheritedRegistry
        letHeadNames letOldRules (Classical.choose ready) inheritedCall).get (Classical.choose_spec ready).2).derives
  · cases found

private theorem slot_result_at {actual : Closure letHeader (letNames letIndex)}
    {result : Symbolic letHeader (letNames letIndex) () 0}
    (agrees : actual = .direct widenedParent) (found : actual.readback = some ⟨(), 0, result⟩) :
    result.code = widenedParent.code := by
  subst actual
  have same := Option.some.inj found
  exact congrArg Symbolic.code (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj same).2)).2).symm

private theorem base_argument_exact {actual : Closure letHeader (letNames letIndex)}
    {result : Symbolic letHeader (letNames letIndex) () 0}
    {position : Position method (.localVar 1)} (found : letBase position letStack = some actual)
    (settled : actual.readback = some ⟨(), 0, result⟩) :
    result.code = widenedParent.code := by
  classical
  unfold letBase SignatureLocatedMethodReader.unchanged SignatureLocatedMethodReader.unchangedNode at found
  split at found
  · rename_i ready
    have read := Option.some.inj found
    subst actual
    have adapt
        (oldStack : List (Option (Closure earlier.compiled.headers (letNames letIndex))))
        (same : SignatureClosureWidening.stack letFresh oldStack = letStack)
        {closed : Closure earlier.compiled.headers (letNames letIndex)}
        (checked : SignatureSymbolicClosures.Dispatches earlier.compiled.headers (letNames letIndex) inheritedRegistry
          letHeadNames letOldRules oldStack (.localVar 1) closed)
        (readback : (SignatureClosureWidening.closure letFresh closed).readback = some ⟨(), 0, result⟩) :
        result.code = widenedParent.code := by
      cases checked with
      | localVar lookup => exact slot_result_at (widened_old_capture same lookup) readback
      | ordinary parsed =>
        have value := Option.some.inj readback
        cases value
        cases parsed with
        | localVar observed => exact old_slot_readback_code same observed
        | extension _ impossible => exact impossible.elim
    exact adapt (Classical.choose ready) (Classical.choose_spec ready).1
      ((SignatureSymbolicClosures.normalize earlier.compiled.headers (letNames letIndex) inheritedRegistry
        letHeadNames letOldRules (Classical.choose ready) (.localVar 1)).get (Classical.choose_spec ready).2).derives settled
  · cases found

private theorem located_bound_argument {node : Raw inheritedRegistry} {position : Position method node}
    {actual : Closure letHeader (letNames letIndex)} {result : Symbolic letHeader (letNames letIndex) () 0}
    (selected : LetDispatch position letStack actual) (shape : node = .localVar 1)
    (settled : actual.readback = some ⟨(), 0, result⟩) :
    result.code = widenedParent.code := by
  cases selected with
  | localVar found =>
    injection shape with argumentIndex
    subst argumentIndex
    exact slot_result_at (Option.some.inj (Option.some.inj (found.symm.trans widened_parent_capture))) settled
  | unchanged _ found =>
    cases shape
    exact base_argument_exact found settled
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

private theorem located_binding_exact {node : Raw inheritedRegistry} {position : Position method node}
    {actual : Closure letHeader (letNames letIndex)}
    (selected : LetDispatch position letStack actual) (shape : node = inheritedCall) :
    ∃ body : Symbolic letHeader (letNames letIndex) () 0, actual = .direct body ∧ body.code = boundSymbol.code := by
  cases selected with
  | unchanged _ found =>
    cases shape
    exact base_binding_exact found
  | call called operands children read =>
    obtain ⟨rfl, rfl, rfl⟩ := Raw.call.inj shape
    rcases called with ⟨selected, resolved, reference, named⟩
    have exactBranch := Option.some.inj (resolved.symm.trans
      (show inheritedRegistry.check 2 [] = some resolvedSuccessor from rfl))
    subst selected
    have retagged : reference = bindingCall.reference := Option.some.inj named.symm
    subst reference
    refine ⟨_, rfl, ?_⟩
    change Signature.Code.apply letOldOp (fun slot => (operands slot).code) =
      Signature.Code.apply letOldOp (fun slot => (bindingArguments slot).code)
    apply congrArg (Signature.Code.apply letOldOp)
    funext slot
    rcases slot with absent | once
    · exact absent.elim
    · cases once
      exact located_bound_argument (children (Sum.inr PUnit.unit)) rfl (read (Sum.inr PUnit.unit))
  | @based _ _ occurrence _ _ _ =>
    cases occurrence <;> cases shape
  | localVar => cases shape
  | letE => cases shape
  | letUnrepresented => cases shape
  | positiveApply => cases shape
  | externalApply => cases shape
  | externalLargeApply => cases shape
  | finiteCall => cases shape
  | refl => cases shape

private abbrev LetArguments (stack : List (Option (Closure letHeader (letNames letIndex)))) :=
  CallAt inheritedState letPrinting nativeScope letLocations letRequests letProfiles letIndex
    (letSpelling letIndex) stack true childJSource relative

private abbrev chooseChildSymbol (stack : List (Option (Closure letHeader (letNames letIndex)))) (read : LetArguments stack) :=
  read.symbolic inheritedState letPrinting nativeScope letLocations letRequests letProfiles letIndex
    (letSpelling letIndex) stack true childJSource relative

private theorem packet_at_child {stack : List (Option (Closure letHeader (letNames letIndex)))}
    {selected : Local letHeader (letNames letIndex)} (found : letResolve childJSource relative stack = some selected) :
    ∃ packet : LetArguments stack, selected = ⟨(), 0, chooseChildSymbol stack packet⟩ := by
  obtain ⟨⟨index, packet⟩, _, same⟩ := Option.map_eq_some_iff.mp found
  cases index
  · have wrong := congrArg SignatureOutputDeclarationAppend.Location.source (packet.routed.symm.trans boundChildPacket.routed)
    cases wrong
  · exact ⟨packet, same.symm⟩

private theorem located_actual_child {node : Raw inheritedRegistry} {place : Position method node}
    {stack : List (Option (Closure letHeader (letNames letIndex)))} {actual : Closure letHeader (letNames letIndex)}
    (selected : LetDispatch place stack actual) (shape : node = childJSource.raw) (atPath : HEq place relative) :
    ∃ packet : LetArguments stack, actual = .direct (chooseChildSymbol stack packet) := by
  cases selected with
  | unchanged _ found =>
    cases shape
    obtain rfl := eq_of_heq atPath
    have impossible := (child_old_base_misses stack).symm.trans found
    cases impossible
  | @based _ _ occurrence _ _ found =>
    cases occurrence with
    | j center motive method endpoint proof =>
      change Raw.j center motive method endpoint proof = _ at shape
      injection shape with sameCenter sameMotive sameMethod sameEndpoint sameProof
      subst center
      subst motive
      subst method
      subst endpoint
      subst proof
      obtain rfl := eq_of_heq atPath
      obtain ⟨packet, rfl⟩ := packet_at_child found
      exact ⟨packet, rfl⟩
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

private abbrev letChildOp := Allocated.appendedOp (Token := Unit) letExpanded earlier.compiled.headers (.inl true)

private theorem child_uses_bound (bound : Symbolic letHeader (letNames letIndex) () 0) (same : bound.code = boundSymbol.code)
    (packet : LetArguments (some (.direct bound) :: letStack)) :
    (chooseChildSymbol _ packet).code = boundChildSymbol.code := by
  change Signature.Code.apply letChildOp (fun slot => (packet.arguments slot).body.code) =
    Signature.Code.apply letChildOp (fun slot => (boundChildPacket.arguments slot).body.code)
  apply congrArg (Signature.Code.apply letChildOp)
  funext slot
  rcases slot with absent | marker
  · exact absent.elim
  · cases marker
    let operand := packet.arguments (Sum.inr PUnit.unit)
    have stored := operand.found
    change some (some (⟨(), 0, bound⟩ : Local letHeader (letNames letIndex))) = some (some ⟨(), 0, operand.body⟩) at stored
    have matching := Option.some.inj (Option.some.inj stored)
    have body : bound = operand.body := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj matching).2)).2
    exact (congrArg Symbolic.code body.symm).trans same

private theorem missing_let_binding (packet : LetArguments (none :: letStack)) : False := by
  let witness := packet.arguments (Sum.inr PUnit.unit)
  have located := witness.found
  change some (none : Option (Local letHeader (letNames letIndex))) = some (some ⟨(), 0, witness.body⟩) at located
  cases Option.some.inj located

private theorem real_let_method {node : Raw inheritedRegistry} {place : Position method node}
    {actual : Closure letHeader (letNames letIndex)}
    (selected : LetDispatch place letStack actual) (shape : node = method) (atPath : HEq place (Position.here : Position method method)) :
    ∃ result : Symbolic letHeader (letNames letIndex) () 0, actual = .direct result ∧ result.code = boundChildSymbol.code := by
  cases selected with
  | unchanged _ found =>
    cases shape
    obtain rfl := eq_of_heq atPath
    have impossible := (method_old_base_misses letStack).symm.trans found
    cases impossible
  | letE bound result =>
    obtain ⟨rfl, rfl⟩ := Raw.letE.inj shape
    obtain rfl := eq_of_heq atPath
    obtain ⟨body, opened, same⟩ := located_binding_exact bound rfl
    cases opened
    obtain ⟨child, found⟩ := located_actual_child result rfl HEq.rfl
    exact ⟨_, found, child_uses_bound body same child⟩
  | letUnrepresented result =>
    obtain ⟨rfl, rfl⟩ := Raw.letE.inj shape
    obtain rfl := eq_of_heq atPath
    obtain ⟨child, _⟩ := located_actual_child result rfl HEq.rfl
    exact (missing_let_binding child).elim
  | @based _ _ occurrence _ _ _ =>
    cases occurrence <;> cases shape
  | localVar => cases shape
  | positiveApply => cases shape
  | externalApply => cases shape
  | externalLargeApply => cases shape
  | call => cases shape
  | finiteCall => cases shape
  | refl => cases shape

theorem located_let_uses_actual_binding :
    locatedLetMethod.body.code = boundChildSymbol.code := by
  obtain ⟨chosen, symbol, same⟩ := real_let_method locatedLetMethod.derives rfl HEq.rfl
  have exactRead := Option.some.inj (locatedLetMethod.readback.symm.trans (congrArg Closure.readback symbol))
  have selected : locatedLetMethod.body = chosen :=
    eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj exactRead).2)).2
  exact (congrArg Symbolic.code selected).trans same

open SignatureOutputGeneratedGuardDriver (MethodReader PreparedWithMethod readMethods)

private def letRepresentations (profiles : Profiles inheritedState nativeScope letLocations letRequests)
    (point : BetaSites (SignatureOutputDeclarationAppend.Exact.sites inheritedState nativeScope letLocations letRequests profiles)) :
    Option (SignatureOutputRepresentedMethodDriver.CapturesFor inheritedState nativeScope letLocations letRequests
      letProvides letPrinting rfl profiles point) :=
  none

private abbrev legacyLetReader :=
  SignatureOutputGeneratedGuardDriver.inheritedMethodReader inheritedState nativeScope letLocations letRequests letProfiles letPrinting rfl

private abbrev nestedLetReader :=
  SignatureOutputGeneratedGuardDriver.nestedMethodReader inheritedState nativeScope letLocations letRequests letProfiles letPrinting rfl

private abbrev letBasedReader :=
  SignatureOutputGeneratedGuardDriver.basedMethodReader inheritedState nativeScope letLocations letRequests letProfiles letPrinting rfl

private abbrev oldRepresentedLet :=
  SignatureOutputRepresentedMethodDriver.methodReader inheritedState nativeScope letLocations letRequests letProvides letPrinting rfl
    letProfiles (letRepresentations letProfiles)

private abbrev locatedLetReader :=
  SignatureOutputLocatedMethodDriver.locatedReader inheritedState nativeScope letLocations letRequests letProvides letPrinting rfl
    letProfiles (letRepresentations letProfiles)

private abbrev completedLetReader :=
  SignatureOutputLocatedMethodDriver.methodReader inheritedState nativeScope letLocations letRequests letProvides letPrinting rfl
    letProfiles (letRepresentations letProfiles)

private theorem legacy_let_declines : legacyLetReader.read letIndex = none := rfl

private theorem nested_let_declines : nestedLetReader.read letIndex = none := by
  cases found : nestedLetReader.read letIndex with
  | none => rfl
  | some retained =>
    cases retained with
    | structural checked => exact (let_old_method_no_code checked.certificate.derives).elim

private theorem direct_let_declines : letBasedReader.read letIndex = none := by
  cases found : letBasedReader.read letIndex with
  | none => rfl
  | some selected =>
    have impossible := selected.2.routed
    change none = some (letLocations selected.1) at impossible
    cases impossible

private theorem preceding_let_declines : oldRepresentedLet.read letIndex = none := by
  have noLocal : (SignatureOutputGeneratedGuardDriver.localMethodReader inheritedState nativeScope letLocations
      letRequests letProfiles).read letIndex = none := rfl
  have noFunctional :
      (SignatureOutputRepresentedMethodDriver.closureMethodReader inheritedState nativeScope letLocations letRequests
        letProvides letPrinting rfl letProfiles (letRepresentations letProfiles)).read letIndex = none := rfl
  simp [oldRepresentedLet, SignatureOutputRepresentedMethodDriver.methodReader, SignatureOutputGeneratedGuardDriver.basedReaders,
    SignatureOutputGeneratedGuardDriver.inheritedReaders, SignatureOutputGeneratedGuardDriver.localOrInheritedReader,
    MethodReader.orElse, noLocal, legacy_let_declines, nested_let_declines, direct_let_declines, noFunctional]

private def selectedLetMethod (point : BetaSites letSites) : completedLetReader.Read point :=
  (only_let_parent point).symm ▸ .inr locatedLetMethod

private theorem selected_let_method_replays (point : BetaSites letSites) :
    completedLetReader.read point = some (selectedLetMethod point) := by
  have realParent := only_let_parent point
  subst point
  let permitted (point : BetaSites letSites) := NoFiniteCall (letPairs point).method
  exact MethodReader.orElse_replay_next (oldRepresentedLet.onlyWhen permitted) locatedLetReader letIndex locatedLetMethod
    (oldRepresentedLet.onlyWhen_none_of_none permitted letIndex preceding_let_declines)
    (Option.some_get located_let_found).symm

open SignatureOutputGuardAssembly (Plans NamedPlans)

private def letReifyFamily (profiles : Profiles inheritedState nativeScope letLocations letRequests) :
    SignatureOutputGeneratedGuardDriver.Reification inheritedState nativeScope letLocations letRequests profiles :=
  fun _ _ _ _ _ _ field => field = .free

private abbrev letReify := letReifyFamily letProfiles

private def letPlans :
    Plans earlier letScopes letReadings letRequestsAt letChecks letReify :=
  fun index => by
    cases index
    · exact .retained ⟨.free, rfl, fun _ same => same⟩ (.omitted .done)
    · exact .omitted (.omitted (.retained ⟨.free, rfl, fun _ same => same⟩ .done))

private theorem letMethodsRead :
    readMethods inheritedState nativeScope letLocations letRequests letProfiles completedLetReader = some selectedLetMethod := by
  let read := readMethods inheritedState nativeScope letLocations letRequests letProfiles completedLetReader
  have present : read.isSome := (SignatureOutputGeneratedGuardDriver.readMethods_iff _ _ _ _ _ _).mpr
    fun point => Option.isSome_of_eq_some (selected_let_method_replays point)
  let packet := read.get present
  have seen : read = some packet := (Option.some_get present).symm
  exact seen.trans (congrArg some (funext fun point =>
    Option.some.inj ((SignatureOutputGeneratedGuardDriver.readMethods_exact _ _ _ _ _ _ seen point).symm.trans
      (selected_let_method_replays point))))

private def letPrepared :
    PreparedWithMethod inheritedState nativeScope letLocations letRequests letProfiles completedLetReader letReify :=
  ⟨letPlans, SignatureOutputGuardAssembly.inferPlans_replay _ _ _ _ _ _ letPlans, selectedLetMethod, letMethodsRead⟩

private def letNamed : NamedPlans earlier letScopes letReadings letRequestsAt letChecks letReify letPlans :=
  fun address => by
    cases address with
    | inl index =>
      cases index <;> exact ⟨.extend .empty (fun _ => none), .extend .empty (fun _ => .absent)⟩
    | inr parent =>
      have exactPoint := only_let_parent parent
      subst parent
      exact ⟨.extend .empty (fun _ => none), .extend .empty (fun _ => .absent)⟩

private abbrev locatedLetSymbols := fun point : BetaSites letSites => completedLetReader.symbolic point (selectedLetMethod point)

private abbrev letParentOp := Allocated.appendedOp (Token := Unit) letExpanded earlier.compiled.headers (.inl false)
private abbrev letParentSlot : (letHeader.signature.head letParentOp).inputs.scope.Variable := Sum.inr PUnit.unit

private def letOldArguments (slot : (letHeader.signature.head letOldOp).inputs.scope.Variable) :
    Signature.Code letHeader.signature (letHeader.signature.head letParentOp).inputs.scope
      ((letHeader.signature.head letOldOp).inputs.scope.sort slot)
      ((letHeader.signature.head letOldOp).inputs.scope.cube slot) := by
  rcases slot with absent | marker
  · exact absent.elim
  · cases marker
    exact .var letParentSlot

private def letChildArguments (slot : (letHeader.signature.head letChildOp).inputs.scope.Variable) :
    Signature.Code letHeader.signature (letHeader.signature.head letParentOp).inputs.scope
      ((letHeader.signature.head letChildOp).inputs.scope.sort slot)
      ((letHeader.signature.head letChildOp).inputs.scope.cube slot) := by
  rcases slot with absent | marker
  · exact absent.elim
  · cases marker
    exact .apply letOldOp letOldArguments

/-- The compiled method calls the generated J with the actual
    retained value expression from the old successor binding. -/
theorem compiled_let_guard_keeps_binding :
    (locatedLetSymbols letIndex).code = .apply letChildOp letChildArguments := by
  change locatedLetMethod.body.code = _
  rw [located_let_uses_actual_binding]
  change Signature.Code.apply letChildOp (fun slot => (boundChildPacket.arguments slot).body.code) = _
  apply congrArg (Signature.Code.apply letChildOp)
  funext slot
  rcases slot with absent | marker
  · exact absent.elim
  · cases marker
    change Signature.Code.apply letOldOp (fun slot => (bindingArguments slot).code) = _
    apply congrArg (Signature.Code.apply letOldOp)
    funext slot
    rcases slot with absent | marker
    · exact absent.elim
    · cases marker
      rfl

private abbrev letExpandedPlans :=
  SignatureOutputGuardAssembly.expandedPlans earlier letScopes letReadings letRequestsAt letChecks letReify letPlans

private abbrev letRawDomains := SignatureAppendedDomainAssembly.rawDomains earlier letExpanded letExpandedPlans

private abbrev letDomainRead :=
  SignatureOutputGuardAssembly.domainsRead earlier letScopes letReadings letRequestsAt letChecks
    letReify letPlans locatedLetSymbols letNamed

private abbrev letAppendRead :=
  SignatureOutputGuardAssembly.freshRead earlier letScopes letReadings letRequestsAt letChecks
    letReify letPlans locatedLetSymbols letNamed

private abbrev letJoinedScope :=
  SignatureOutputGuardAssembly.joinedScope earlier letScopes letReadings letRequestsAt letChecks
    letReify letPlans locatedLetSymbols letNamed

private theorem guardless_let_child : (letJoinedScope.domains.context letChildOp).Guard → False := by
  intro guard
  have localContext := SignatureAppendedComputationGuards.fresh_context earlier letExpanded letPairs letSpelling
    locatedLetSymbols letRawDomains letDomainRead (Allocated.op letExpanded (.inl true))
  have resolved := localContext ▸ guard
  change (Signature.Context.extend (sig := letHeader.signature) .empty (fun _ : PUnit => none)).Guard at resolved
  rcases resolved with missing | missing
  · exact missing.elim
  · cases missing.property

private theorem guardless_let_old : (letJoinedScope.domains.context letOldOp).Guard → False := by
  intro guard
  have localContext := original_domains_exact earlier letFresh letPrepared.additions letAppendRead oldOp
  have resolved := localContext ▸ guard
  change (Signature.Context.extend (sig := letHeader.signature) .empty (fun _ : PUnit => none)).Guard at resolved
  rcases resolved with missing | missing
  · exact missing.elim
  · cases missing.property

private theorem letOriginalPrefixes : letPrepared.OriginalPrefixes letNamed := by
  intro index
  cases index <;> exact ⟨⟨none, .absent⟩, (by intro contradiction; cases contradiction), rfl⟩

private theorem written_let_upper_licensed : letPrepared.UpperLicenses letNamed := by
  intro point
  have exactPoint := only_let_parent point
  subst point
  change (locatedLetSymbols letIndex).code.Licensed letJoinedScope.domains chain _
  rw [compiled_let_guard_keeps_binding]
  refine .apply letChildOp letChildArguments ?_ (fun guard => (guardless_let_child guard).elim)
  intro slot
  rcases slot with absent | marker
  · exact absent.elim
  · cases marker
    refine .apply letOldOp letOldArguments ?_ (fun guard => (guardless_let_old guard).elim)
    intro slot
    rcases slot with absent | marker
    · exact absent.elim
    · cases marker
      exact .var letParentSlot

private theorem written_let_licenses :
    SignatureOutputGuardAssembly.Licenses earlier letScopes letReadings letRequestsAt letChecks letReify
      letPlans locatedLetSymbols letNamed :=
  ⟨SignatureOutputGuardAssembly.prefixes_of_original earlier letScopes letReadings letRequestsAt letChecks
    letReify letPlans locatedLetSymbols letNamed letOriginalPrefixes, written_let_upper_licensed⟩

private abbrev letEvidence :=
  SignatureOutputGuardAssembly.admission earlier letScopes letReadings letRequestsAt letChecks
    letReify letPlans locatedLetSymbols letNamed written_let_licenses

private abbrev letRuntime := SignatureOutputGeneratedGuardDriver.expandedRuntime inheritedState nativeScope letLocations letRequests
  letProfiles letProvides

private def parentLetCompanion : CompanionWithOutput parentBeta :=
  Classical.choice (CompanionWithOutput.available parentBeta (fun _ => rfl) (fun _ => rfl))

private def letInstalled : SignatureOutputComputationAppend.Installed letRuntime letPrepared.additions :=
  ⟨letEvidence, fun address => by
    cases address with
    | inl index =>
      cases index
      · exact parentRead
      · exact childRead
    | inr parent =>
      have exactPoint := only_let_parent parent
      subst parent
      exact parentLetCompanion.reading⟩

private def nativeLetAssembly :
    SignatureOutputLocatedMethodDriver.Accepted inheritedState nativeScope letLocations letRequests letProvides letPrinting rfl
      letReifyFamily letRepresentations :=
  ⟨_, (Option.some_get let_parent_declares).symm, letProfiles, let_profiles_read, letPrepared, letInstalled⟩

/-- Compile the real beta declaration and locate the inner J in
    its extended let scope, with the generated guard checked independently. -/
theorem written_let_j_compiles :
    SignatureOutputLocatedMethodDriver.compileWithLocatedMethods inheritedState nativeScope letLocations letRequests letProvides
      letPrinting rfl letReifyFamily letRepresentations = some nativeLetAssembly :=
  SignatureOutputLocatedMethodDriver.compileWithLocatedMethods_replay _ _ _ _ _ _ _ _ _ nativeLetAssembly

private abbrev letParentAddr : CompanionAddresses letSites := .inl false
private abbrev letChildAddr : CompanionAddresses letSites := .inl true
private abbrev letCompanionAddr : CompanionAddresses letSites := .inr letIndex

private abbrev letCompiled := letInstalled.step.next.compiled
private abbrev letSeed := letInstalled.seed earlierSuccessors
private abbrev actualLetRows := letInstalled.freeRows earlierSuccessors
private abbrev letCarrier := (letCompiled.Free letSeed).carrier ()
private abbrev letUnit := (letInstalled.unit earlierSuccessors).component ()
private abbrev letBetaRow := letInstalled.generatedRow earlierSuccessors letParentAddr PUnit.unit
private abbrev letChildRow := letInstalled.generatedRow earlierSuccessors letChildAddr PUnit.unit

private theorem let_parent_meaning :
    letRuntime.interpretation letParentAddr parentRead = parentChecked.interpretation := by
  rfl

private theorem let_companion_meaning :
    letRuntime.interpretation letCompanionAddr parentLetCompanion.reading =
      parentLetCompanion.companionInterpretation parentChecked.interpretation := by
  rfl

/-- The lower face remains the generated reflexive companion of the
    outer computation, using its actual written J method. -/
theorem let_lower_is_companion :
    letCarrier.restrict (letInstalled.observedOutput earlierSuccessors letParentAddr PUnit.unit) (CubeSub.close false) =
      letInstalled.observedOutput earlierSuccessors letCompanionAddr PUnit.unit := by
  have faces := letInstalled.observedOutput_beta_faces earlierSuccessors letParentAddr PUnit.unit parentBeta rfl parentLetCompanion
  have replay := letInstalled.observedOutput_exact earlierSuccessors letCompanionAddr PUnit.unit
  change letInstalled.observedOutput earlierSuccessors letCompanionAddr PUnit.unit =
    letUnit.apply (parentLetCompanion.reading.evaluate (letRuntime.interpretation letCompanionAddr parentLetCompanion.reading)
      PUnit.unit) at replay
  have lower := replay.trans (congrArg (fun meaning => letUnit.apply (parentLetCompanion.reading.evaluate meaning PUnit.unit))
    let_companion_meaning)
  have first := faces.1
  change letCarrier.restrict (letInstalled.observedOutput earlierSuccessors letParentAddr PUnit.unit) (CubeSub.close false) =
    letUnit.apply (parentLetCompanion.reading.evaluate (parentLetCompanion.companionInterpretation
      (letRuntime.interpretation letParentAddr parentRead)) PUnit.unit) at first
  exact (first.trans (congrArg (fun meaning => letUnit.apply
    (parentLetCompanion.reading.evaluate (parentLetCompanion.companionInterpretation meaning) PUnit.unit))
    let_parent_meaning)).trans lower.symm

private abbrev letSignedPath : letCompiled.scope.direct.Cell :=
  SignatureAppendedComputationGuards.freshName earlier letExpanded letPairs letSpelling locatedLetSymbols
    letRawDomains letDomainRead letIndex

private theorem let_signed_subject : letCompiled.written.cell letSignedPath = letParentOp :=
  SignatureAppendedComputationGuards.fresh_subject earlier letExpanded letPairs letSpelling locatedLetSymbols
    letRawDomains letDomainRead letIndex

private theorem let_signed_degree : letCompiled.written.dimension letSignedPath = 0 :=
  SignatureAppendedComputationGuards.fresh_dimension earlier letExpanded letPairs letSpelling locatedLetSymbols
    letRawDomains letDomainRead letIndex

private theorem let_signed_upper : HEq ((letCompiled.written.identity letSignedPath).endpoint true) (locatedLetSymbols letIndex).code := by
  have compare :
      ∀ {first next : (d : Nat) × DeclarativeRaw.Named.Cell Nat letHeader.names d},
        first = next → ∀ (start : first.2.Checked) (finish : next.2.Checked),
          HEq start finish → HEq (start.ends true).code (finish.ends true).code := by
    rintro _ _ rfl start finish same
    obtain rfl := eq_of_heq same
    rfl
  exact compare
    (SignatureAppendedComputationGuards.fresh_named_cell earlier letExpanded letPairs letSpelling locatedLetSymbols
      letRawDomains letDomainRead letIndex)
    (letCompiled.scope.cells letSignedPath)
    (SignatureAppendedComputationGuards.checkedCell earlier letExpanded (letPairs letIndex) (letSpelling letIndex)
      (locatedLetSymbols letIndex))
    (SignatureAppendedComputationGuards.fresh_cell_exact earlier letExpanded letPairs letSpelling locatedLetSymbols
      letRawDomains letDomainRead letIndex)

private abbrev letNativeBound :=
  SignatureOutputInheritedMethodReader.originalCall (state := nativeScope) letPrinting inheritedOperands letEarlierReading.beta

private theorem old_binding_operation :
    letNativeBound.selected.val = oldOp := by
  have same : letNativeBound.selected = resolvedSuccessor :=
    Option.some.inj (letNativeBound.resolved.symm.trans rfl)
  exact (congrArg (fun selected : Resolved inheritedRegistry 2 [] => selected.val) same).trans rfl

private theorem native_binding_input :
    inheritedState.rows.input (letNativeBound.certificate.row inheritedFull).val (Sum.inr PUnit.unit) = (7 : Nat) := by
  let slot : Slot letNativeBound.selected.val := Sum.inr PUnit.unit
  obtain ⟨core, found, operand⟩ := letNativeBound.certificate.typed slot
  change some (nativeNat context 7) = some core at found
  obtain rfl := Option.some.inj found
  have observed := (inheritedEnv.host context).read_exact _ _ |>.mpr operand
  exact ((letNativeBound.certificate.row inheritedFull).property slot).trans
    (Option.some.inj (observed.symm.trans (native_read_literal 7)))

private def boundNativeRow : earlierSuccessors.Row oldOp :=
  cast (congrArg (fun operation => earlierSuccessors.Row operation) old_binding_operation)
    (letNativeBound.certificate.row inheritedFull).val

private theorem bound_native_row_is_seven :
    earlierSuccessors.input boundNativeRow (Sum.inr PUnit.unit) = (7 : Nat) := by
  have alignment {operation : earlier.signature.Operation} (same : operation = oldOp) (row : earlierSuccessors.Row operation) :
      earlierSuccessors.input (cast (congrArg (fun selected => earlierSuccessors.Row selected) same) row)
        (Sum.inr PUnit.unit) = earlierSuccessors.input row (Sum.inr PUnit.unit) := by
    subst operation
    rfl
  exact (alignment old_binding_operation (letNativeBound.certificate.row inheritedFull).val).trans native_binding_input

private def bindingSeedRow : letSeed.Row letOldOp :=
  (letInstalled.batch.original (letInstalled.step.seedRows earlierSuccessors)).row boundNativeRow

private def storedBindingRow : actualLetRows.Row letOldOp :=
  (letCompiled.unitRows letSeed).row bindingSeedRow

private theorem binding_output_is_eight : actualLetRows.output storedBindingRow = letUnit.apply (8 : Nat) :=
  ((letCompiled.unitRows letSeed).output (op := letOldOp) bindingSeedRow).trans
    (congrArg (fun value : Nat => letUnit.apply (Nat.succ value)) bound_native_row_is_seven)

private theorem parent_let_tuple_seven :
    parentChecked.operandTuple (letProvides false (letLocated false)) (Sum.inr PUnit.unit) = (7 : Nat) := by
  let slot : parentChecked.site.parameters.inputs.scope.Variable := Sum.inr PUnit.unit
  let seen := parentChecked.inputOrigin slot
  have lexical : inheritedLocals[1]? = some seen.value := seen.found
  have actual : seen.value = .core (nativeNat context 7) := (Option.some.inj lexical).symm
  have erased := seen.read
  rw [actual] at erased
  have core : seen.core = nativeNat context 7 := (Option.some.inj erased).symm
  have native := (parentChecked.operand_exact (letProvides false (letLocated false)) slot).2.2
  change ordinaryNativeRead context (d := 0) seen.core = _ at native
  rw [core] at native
  exact Option.some.inj (native.symm.trans (native_read_literal 7))

private abbrev letChildSlot : (letHeader.signature.head letChildOp).inputs.scope.Variable := Sum.inr PUnit.unit

/-- The independent child row actually retains the new let-bound
    operand, evaluated at its checked Nat chart. -/
theorem free_child_retains_new_eight :
    actualLetRows.input letChildRow letChildSlot = letUnit.apply (8 : Nat) :=
  ((letInstalled.generated_exact earlierSuccessors letChildAddr PUnit.unit).1 letChildSlot).trans
    (congrArg letUnit.apply new_child_operand_eight)

set_option maxHeartbeats 1100000 in
private theorem check_let_upper {op : letHeader.signature.Operation} {dimension : Nat}
    (path : Signature.IdentityConstructor letHeader.signature op dimension)
    (subject : op = letParentOp) (degree : dimension = 0)
    (cap : HEq (path.endpoint true) (locatedLetSymbols letIndex).code)
    (licensed : let actual : actualLetRows.Row op := subject.symm ▸ letBetaRow
      DemandTerm.Eval actualLetRows (fun slot => actualLetRows.input actual slot) ((path.endpoint true).lower chain)
        (((letCompiled.Free letSeed).carrier _).restrict (actualLetRows.output actual) (path.face true))) :
    letCarrier.restrict (letInstalled.observedOutput earlierSuccessors letParentAddr PUnit.unit)
      (CubeSub.close true) = letInstalled.observedOutput earlierSuccessors letChildAddr PUnit.unit := by
  subst op
  subst dimension
  let env := fun slot => actualLetRows.input letBetaRow slot
  change DemandTerm.Eval actualLetRows env ((path.endpoint true).lower chain)
    (letCarrier.restrict (letInstalled.observedOutput earlierSuccessors letParentAddr PUnit.unit)
      (CubeSub.close true)) at licensed
  rw (config := { transparency := .default }) [eq_of_heq cap, compiled_let_guard_keeps_binding] at licensed
  have parent : env letParentSlot = letUnit.apply (7 : Nat) :=
    ((letInstalled.generated_exact earlierSuccessors letParentAddr PUnit.unit).1 letParentSlot).trans
      (congrArg letUnit.apply parent_let_tuple_seven)
  have old : actualLetRows.input storedBindingRow (Sum.inr PUnit.unit) = letUnit.apply (7 : Nat) :=
    ((letCompiled.unitRows letSeed).input (op := letOldOp) bindingSeedRow (Sum.inr PUnit.unit)).trans
      (congrArg letUnit.apply bound_native_row_is_seven)
  have binding : DemandTerm.Eval actualLetRows env ((Signature.Code.apply letOldOp letOldArguments).lower chain)
      (actualLetRows.output storedBindingRow) :=
    DemandTerm.Eval.call (records := actualLetRows) (op := letOldOp) _ storedBindingRow (fun slot => by
      rcases slot with absent | marker
      · exact absent.elim
      · cases marker
        exact (parent.trans old.symm) ▸ DemandTerm.Eval.var (records := actualLetRows) (env := env) letParentSlot)
  exact TargetEvaluation.unique actualLetRows env (letCompiled.free_full letSeed).functional _ licensed
    (DemandTerm.Eval.call (records := actualLetRows) (op := letChildOp) _ letChildRow (fun slot => by
      rcases slot with absent | marker
      · exact absent.elim
      · cases marker
        exact (binding_output_is_eight.trans free_child_retains_new_eight.symm) ▸ binding))

/-- The upper face is the independently installed J in the extended
    let scope, whose retained input is supplied by the actual old row. -/
theorem let_upper_is_selected_child :
    letCarrier.restrict (letInstalled.observedOutput earlierSuccessors letParentAddr PUnit.unit)
      (CubeSub.close true) = letInstalled.observedOutput earlierSuccessors letChildAddr PUnit.unit := by
  apply check_let_upper (letCompiled.written.identity letSignedPath) let_signed_subject let_signed_degree let_signed_upper
  exact (letCompiled.original_endpoint actualLetRows (letCompiled.free_is_source_model letSeed) letSignedPath true
    (let_signed_subject.symm ▸ letBetaRow)).2

end LetBoundJ

end GeneratedInheritedMethod

end
end ConfiguredAppend

end NatCubical.Glue.Sections.SignatureAppendedComputationExample
