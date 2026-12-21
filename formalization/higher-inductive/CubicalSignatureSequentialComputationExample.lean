import CubicalSignatureAppendedComputationExample

namespace NatCubical.Glue.Sections.SignatureSequentialComputationExample

open PrincipalMatching PrincipalMatching.DecodedConstructors
open ProfileCompiler ProfileCompiler.Independent
open AppendConstruction.AdaptiveSequential
open AppendConstruction (newTyped newDomain NewRead)
open SignatureGeneratedComputations
open SignatureGeneratedComputationGuards (Pairing NamesAtBeta BranchAlignment Embeds)
open SignatureGeneratedReflexiveCompanions
open SignatureInferredParameters (Labels PrefixState)
open SignatureIdentityCompiler
open SignatureIntrinsicBoundaries (Symbolic)
open SignatureLexicalBoundaryLowering (HeadNames)
open SignatureNestedInfinitary (Resolved)
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names Telescope)
open BoundSides (CubeSub)
open LedgerIteration

private abbrev sorts := UnboundedProfile.sorts
private abbrev chain := UnboundedProfile.chain
private noncomputable abbrev initialStep := SignatureAppendedComputationExample.step
private noncomputable abbrev before := initialStep.next

private def declaredSortsOf {names : Names Unit sorts.Obj} {sortEq : DecidableEq sorts.Obj}
    (_ : Stage (VarLabel := Nat) (Token := Unit) chain names sortEq) := names

private abbrev sortDecisionOf {names : Names Unit sorts.Obj} {sortEq : DecidableEq sorts.Obj}
    (_ : Stage (VarLabel := Nat) (Token := Unit) chain names sortEq) := sortEq

private noncomputable abbrev sortNames := declaredSortsOf before
private noncomputable abbrev sortEq := sortDecisionOf before

private abbrev Address := OrdinalRawCompiler.Position.{0} 2
private abbrev lowerAddress : Address := ULift.up 0
private abbrev betaAddress : Address := ULift.up 1

private noncomputable def priorBeta : before.signature.Operation := ⟨.inr betaAddress, PUnit.unit⟩
private noncomputable def priorFreshBeta : initialStep.headers.signature.Operation := ⟨betaAddress, PUnit.unit⟩

private def printOld (token : Nat) : before.Label :=
  if token = 2 then .inl (2 : Nat) else .inr (ULift.up ⟨token % 2, Nat.mod_lt _ (by decide)⟩)

private def printExternal (_ : Nat) : Unit := ()

private noncomputable def inheritedRegistry := before.compiled.headers.numericRegistry printOld printExternal

private def atPrior {signature : InterleavedSignature sorts} {registry : HeadResolution.Registry signature}
    (site : Site.{0,0} (VarLabel := Nat) sortNames registry) := site.context

private noncomputable abbrev context := atPrior (SignatureAppendedComputationExample.sites betaAddress)

private abbrev emptyPrefix : PrefixState sorts Nat := .empty
private abbrev parameterPrefix : PrefixState sorts Nat := emptyPrefix.extend Labels.numeric 1 ((), 0)

private noncomputable def unary : Parameters (VarLabel := Nat) sortNames (Prefix.empty sorts) :=
  .extend emptyPrefix.names (fun _ : PUnit => .literal () 0) (fun _ => ((), 0)) (fun _ => .literal rfl)
    (.stop parameterPrefix.names)

def predecessorCall : SignatureCompleteTerms.Raw inheritedRegistry :=
  .call 1 [] (fun _ _ => .localVar 1)

private noncomputable def betaSite : Site.{0,0} (VarLabel := Nat) sortNames inheritedRegistry where
  source := .jBeta (.localVar 0) (.localVar 2) predecessorCall
  context := context
  parameter := ⟨0, PUnit.unit⟩
  resultToken := ()
  resultSort := ()
  sortRead := rfl
  parameters := unary

noncomputable def sites (position : Address) := { betaSite with source :=
  if position.down.val = 1 then betaSite.source else (companionSite betaSite rfl).source }

private noncomputable def pair : Pairing sites :=
  ⟨betaAddress, lowerAddress, .localVar 0, .localVar 2, predecessorCall, rfl, rfl⟩

private noncomputable def firstLookup : Resolved inheritedRegistry 1 [] := ⟨priorBeta, ⟨rfl, rfl⟩⟩

theorem first_computation_is_called :
    inheritedRegistry.check 1 [] = some firstLookup ∧ firstLookup.val = priorBeta :=
  ⟨rfl, rfl⟩

private def originalSeedOf {S : DirectedStages.{0}} {C : DiagramChain.{0,0,0,0} S sorts}
    {SortLabel VarLabel Token Root Label : Type} {sorts : Names SortLabel UnboundedProfile.sorts.Obj}
    {sortEq : DecidableEq UnboundedProfile.sorts.Obj}
    {table : Table SortLabel VarLabel Token Root Label} {body : Independent.Body table}
    {compiled : Compiled C sorts sortEq body} {X : Diagram UnboundedProfile.sorts}
    {seed : compiled.Rows X} {op : compiled.headers.signature.Operation}
    {row : (compiled.freeRows seed).Row op}
    {value : (X.carrier (compiled.headers.signature.head op).sort).At (compiled.headers.signature.head op).cube}
    (_ : (compiled.freeRows seed).output row = ((compiled.unit seed).component _).apply value) :=
  seed

private noncomputable abbrev initialSeed := originalSeedOf SignatureAppendedComputationExample.retained_result
private noncomputable abbrev previousModel := before.compiled.Free initialSeed
private noncomputable abbrev previousRows := before.compiled.freeRows initialSeed
private noncomputable abbrev previousUnit := (before.compiled.unit initialSeed).component ()

private noncomputable def previousBeta : previousRows.Row priorBeta :=
  Classical.choose SignatureAppendedComputationExample.upper_is_successor_of_seven

theorem previous_beta_value :
    (previousModel.carrier ()).restrict (previousRows.output previousBeta) (CubeSub.close true) =
      previousUnit.apply (8 : Nat) :=
  (Classical.choose_spec SignatureAppendedComputationExample.upper_is_successor_of_seven).2

private theorem previous_beta_input (slot : (before.signature.head priorBeta).inputs.scope.Variable) :
    previousRows.input previousBeta slot = previousUnit.apply (7 : Nat) :=
  (Classical.choose_spec SignatureAppendedComputationExample.upper_is_successor_of_seven).1 slot


private noncomputable abbrev fresh := Allocated.table (Token := Unit) sites
private noncomputable abbrev joined := Table.append before.table fresh
private noncomputable abbrev freshHeads := Allocated.checked (Token := Unit) sites
private noncomputable abbrev headings := Allocated.appendedHeader sites before.compiled.headers
private noncomputable abbrev retainedBeta : headings.signature.Operation :=
  Table.oldTyped before.table fresh sortNames before.compiled.headers freshHeads priorBeta
private noncomputable abbrev newBeta := Allocated.appendedOp (Token := Unit) sites before.compiled.headers betaAddress

private def printJoined (token : Nat) : before.Label ⊕ Address :=
  if token = 1 then .inl (printOld 1) else .inr (ULift.up ⟨token % 2, Nat.mod_lt _ (by decide)⟩)

private noncomputable def joinedRegistry := headings.numericRegistry printJoined printExternal
private noncomputable def selected : Resolved joinedRegistry 1 [] := ⟨retainedBeta, ⟨rfl, rfl⟩⟩

private noncomputable def branch : BranchAlignment inheritedRegistry joinedRegistry 1 [] 1 [] :=
  ⟨firstLookup, rfl, selected, rfl, rfl⟩

def taggedCall : SignatureCompleteTerms.Raw joinedRegistry := .call 1 [] (fun _ _ => .localVar 1)

theorem retained_computation_embeds : Embeds predecessorCall taggedCall := by
  exact .call branch (fun _ => .variableAt 1)

theorem original_computation_keeps_its_tag :
    headings.names.lookup (Sum.inl (printOld 1), []) = some retainedBeta := rfl

private noncomputable def naming : NamesAtBeta (Token := Unit) sites pair where
  names := parameterPrefix.names
  token
    | .inl absent => absent.elim
    | .inr _ => ⟨1, rfl⟩

private noncomputable abbrev variables' :=
  SignatureAppendedComputationGuards.variables before sites pair naming

private noncomputable abbrev inputSlot : (headings.signature.head newBeta).inputs.scope.Variable := Sum.inr PUnit.unit

private noncomputable def inputSymbol : Symbolic headings variables' () 0 :=
  let named := SignatureAppendedComputationGuards.variableNamed before sites pair naming inputSlot
  Symbolic.ofVariable named.val inputSlot named.property

private noncomputable def forwarded (slot : (headings.signature.head retainedBeta).inputs.scope.Variable) :
    Symbolic headings variables' ((headings.signature.head retainedBeta).inputs.scope.sort slot)
      ((headings.signature.head retainedBeta).inputs.scope.cube slot) :=
  match slot with
  | .inl absent => absent.elim
  | .inr _ => inputSymbol

private noncomputable def upper : Symbolic headings variables' () 0 :=
  (Symbolic.call (HeadNames.numeric headings printJoined printExternal) selected forwarded).restrict
    (CubeSub.close true)

theorem upper_is_previous_face :
    upper.code = .restrict (CubeSub.close true) (.apply retainedBeta (fun slot => (forwarded slot).code)) :=
  rfl

private noncomputable def pairs (_ : PUnit) := pair
private noncomputable def names (_ : PUnit) := naming
private noncomputable def methods (_ : PUnit) := upper
private noncomputable def domains (op : fresh.RawOperation) : Domains (J := sorts) joined (fresh.rawLayout op) :=
  .extend .empty emptyPrefix.names (fun _ => none)

private noncomputable abbrev added :=
  SignatureAppendedComputationGuards.additions before sites pairs names methods domains

private noncomputable def request :=
  SignatureAppendedComputationGuards.request before sites pairs names methods domains

private noncomputable def plainContext (op : headings.signature.Operation) :
    Signature.Context headings.signature (headings.signature.head op).inputs := by
  rcases op with ⟨(original | previous) | fresh, choice⟩
  all_goals exact .extend .empty (fun _ => none)

private noncomputable def freshFit (op : freshHeads.signature.Operation) :
    Layout.Fits sorts (fresh.rawLayout (freshHeads.rawOperation op))
      (headings.signature.head (newTyped before.compiled.headers freshHeads op)).inputs :=
  .extend .empty

private noncomputable def freshNamed (op : freshHeads.signature.Operation) :
    Telescope Nat headings.names (headings.signature.head (newTyped before.compiled.headers freshHeads op)).inputs :=
  .extend .empty ((Layout.Fits.empty (J := sorts)).bindings emptyPrefix.names) (fun _ => none)

private theorem freshLowered (op : freshHeads.signature.Operation) :
    Domains.lower headings sortEq Assembly.classical ((headings).inputFit (newTyped before.compiled.headers freshHeads op))
      (newDomain before.compiled.headers freshHeads added op) = some (freshNamed op) := by
  have same : headings.inputFit (newTyped before.compiled.headers freshHeads op) = freshFit op :=
    Subsingleton.elim _ _
  rw [same]
  change (DeclarativeRaw.Named.Assembly.collect Assembly.classical
    (fun _ : PUnit => some (none : Option (DeclarativeRaw.Named.IndexDecl Nat headings.names .empty () 0)))).bind _ = _
  rw (config := { transparency := .default })
    [DeclarativeRaw.Named.Assembly.collect_of_exact _ Assembly.classical_complete (fun _ => none) (fun _ => rfl)]
  rfl

private noncomputable def domainRead (op : freshHeads.signature.Operation) :
    NewRead.DomainResult before.compiled.headers freshHeads added sortEq Assembly.classical op :=
  ⟨freshNamed op, freshLowered op, ⟨plainContext _, .extend .empty (fun _ => .absent)⟩⟩

private noncomputable abbrev rawRead :=
  SignatureAppendedComputationGuards.read before sites pairs names methods domains domainRead

private noncomputable abbrev whole := scopedAppend before freshHeads added rawRead

private theorem noChecks (op : headings.signature.Operation) : (plainContext op).Guard → False := by
  have test (op : headings.signature.Operation) : (plainContext op).Guard → False := by
    rcases op with ⟨(original | previous) | fresh, choice⟩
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
    SignatureAppendedComputationGuards.Copied before sites pairs names methods domains domainRead position := rfl

private theorem fresh_argument_exact {old : Stage (VarLabel := Nat) (Token := Unit) chain sortNames sortEq}
    (step : Step old) (op : step.headers.signature.Operation) :
    step.next.written.domains.context (newTyped old.compiled.headers step.headers op) =
      (step.evidence.read.domainScope op).context := by
  let shape := scopedAppend old step.headers step.addition step.evidence.read
  let raw := step.request.written
  let header := step.request.joined
  let address := newTyped old.compiled.headers step.headers op
  change shape.scope.domains.context address = (step.evidence.read.domainScope op).context
  obtain ⟨_, _, argumentRead, _, source⟩ := raw.lower_exact header sortEq Assembly.classical shape.lowered
  have lowered : Domains.lower header sortEq Assembly.classical (header.inputFit address)
      (raw.arguments (header.rawOperation address)) = some (shape.named.arguments address) := by
    rw [source]
    exact argumentRead address
  rw [AppendConstruction.newDomain_eq old.compiled.headers step.headers step.addition old.body op] at lowered
  have namedSame := Option.some.inj (lowered.symm.trans (step.evidence.read.domainLower op))
  have same_context {one two : Telescope Nat header.names (header.signature.head address).inputs}
      (exactNames : one = two) (first : one.Checked) (second : two.Checked) : first.context = second.context := by
    subst two
    exact congrArg Telescope.Checked.context (Option.some.inj
      ((one.check_replay sortEq Assembly.classical Assembly.classical_complete first).symm.trans
        (one.check_replay sortEq Assembly.classical Assembly.classical_complete second)))
  exact same_context namedSame (shape.scope.arguments address) (step.evidence.read.domainScope op)

private theorem retained_context : whole.scope.domains.context retainedBeta = plainContext retainedBeta := by
  rw (config := {transparency := .default}) [original_domains_exact before freshHeads added rawRead priorBeta,
    fresh_argument_exact initialStep priorFreshBeta]
  rfl

private theorem upper_licensed (position : PUnit) :
    (methods position).code.Licensed whole.scope.domains chain
      (AdaptiveGuards.Writer (whole.scope.domains.context (Allocated.appendedOp sites before.compiled.headers (pairs position).beta))) := by
  change upper.code.Licensed whole.scope.domains chain _
  rw [upper_is_previous_face]
  refine .restrict _ (.apply retainedBeta _ ?_ ?_)
  · intro slot
    rcases slot with absent | mark
    · exact absent.elim
    · cases mark
      exact Signature.Code.Licensed.var (scope := (headings.signature.head newBeta).inputs.scope) inputSlot
  · intro guard
    exact (noChecks retainedBeta (retained_context ▸ guard)).elim

private noncomputable def acceptedEvidence :=
  SignatureAppendedComputationGuards.accepted before sites pairs names methods domains domainRead prefixes copied upper_licensed

noncomputable def step : Step before := ⟨request, acceptedEvidence⟩

theorem second_append_replays :
    Allocated.append sites before added = some step.next :=
  (Allocated.append_replay sites before added acceptedEvidence).1

theorem second_compiler_replays :
    check request.written chain sortNames sortEq = some step.next.compiled :=
  SignatureAppendedComputationGuards.compiled_replay before sites pairs names methods domains domainRead prefixes copied upper_licensed



private noncomputable abbrev sequel := step.next.compiled
private noncomputable abbrev seed := step.seedRows previousRows
private noncomputable abbrev rows := sequel.freeRows seed
private noncomputable abbrev carrier := (sequel.Free seed).carrier ()
private noncomputable abbrev includeSeed := (sequel.unit seed).component ()

private noncomputable def retainedRow : rows.Row retainedBeta :=
  (sequel.unitRows seed).row (op := retainedBeta) previousBeta

private theorem retained_input (slot : (headings.signature.head retainedBeta).inputs.scope.Variable) :
    rows.input retainedRow slot = includeSeed.apply (previousUnit.apply (7 : Nat)) :=
  ((sequel.unitRows seed).input (op := retainedBeta) previousBeta slot).trans
    (congrArg includeSeed.apply (previous_beta_input slot))

theorem retained_face :
    carrier.restrict (rows.output retainedRow) (CubeSub.close true) =
      includeSeed.apply (previousUnit.apply (8 : Nat)) := by
  have value := (sequel.unitRows seed).output (op := retainedBeta) previousBeta
  change rows.output retainedRow = includeSeed.apply (previousRows.output previousBeta) at value
  exact (congrArg (fun cube : carrier.At 1 => carrier.restrict cube (CubeSub.close true)) value).trans
    ((includeSeed.natural _ _).trans (congrArg includeSeed.apply previous_beta_value))

private noncomputable def demanded :
    (headings.signature.head newBeta).inputs.scope.Env (sequel.Free seed) :=
  fun _ => includeSeed.apply (previousUnit.apply (7 : Nat))

private theorem argument_admitted :
    (sequel.written.domains.context newBeta).Valid rows demanded := by
  change (whole.scope.domains.context (newTyped before.compiled.headers freshHeads (Allocated.op sites betaAddress))).Valid rows demanded
  rw (config := {transparency := .default}) [SignatureAppendedComputationGuards.fresh_context before sites pairs names methods domains domainRead]
  refine ⟨True.intro, ?_⟩
  rintro ⟨_, absent⟩
  cases absent

private noncomputable abbrev freshPath : sequel.scope.direct.Cell :=
  SignatureAppendedComputationGuards.freshName before sites pairs names methods domains domainRead PUnit.unit

private theorem fresh_subject_exact : sequel.written.cell freshPath = newBeta :=
  SignatureAppendedComputationGuards.fresh_subject before sites pairs names methods domains domainRead PUnit.unit

private theorem fresh_degree_exact : sequel.written.dimension freshPath = 0 :=
  SignatureAppendedComputationGuards.fresh_dimension before sites pairs names methods domains domainRead PUnit.unit

private theorem fresh_upper_exact : HEq ((sequel.written.identity freshPath).endpoint true) upper.code := by
  have compare :
      ∀ {first next : (d : Nat) × DeclarativeRaw.Named.Cell Nat headings.names d},
        first = next → ∀ (start : first.2.Checked) (finish : next.2.Checked),
          HEq start finish → HEq (start.ends true).code (finish.ends true).code := by
    rintro _ _ rfl first next same
    obtain rfl := eq_of_heq same
    rfl
  have same := compare
    (SignatureAppendedComputationGuards.fresh_named_cell before sites pairs names methods domains domainRead PUnit.unit)
    (whole.scope.cells freshPath)
    (SignatureAppendedComputationGuards.checkedCell before sites pair naming upper)
    (SignatureAppendedComputationGuards.fresh_cell_exact before sites pairs names methods domains domainRead PUnit.unit)
  exact same

private theorem certified_incidence {op : headings.signature.Operation} {d : Nat}
    (path : Signature.IdentityConstructor headings.signature op d)
    (actualOp : op = newBeta) (actualDegree : d = 0) (actualCode : HEq (path.endpoint true) upper.code)
    (betaRow : rows.Row newBeta) (input : ∀ slot, rows.input betaRow slot = demanded slot)
    (certified :
      let actual : rows.Row op := actualOp.symm ▸ betaRow
      DemandTerm.Eval rows (fun slot => rows.input actual slot) ((path.endpoint true).lower chain)
        (((sequel.Free seed).carrier _).restrict (rows.output actual) (path.face true))) :
    carrier.restrict (rows.output betaRow) (CubeSub.close true) =
      carrier.restrict (rows.output retainedRow) (CubeSub.close true) := by
  subst op
  subst d
  change DemandTerm.Eval rows (fun slot => rows.input betaRow slot) ((path.endpoint true).lower chain)
    (carrier.restrict (rows.output betaRow) (CubeSub.close true)) at certified
  rw (config := {transparency := .default}) [eq_of_heq actualCode, upper_is_previous_face] at certified
  have aligned : rows.input betaRow inputSlot = rows.input retainedRow (Sum.inr PUnit.unit) :=
    (input inputSlot).trans (retained_input (Sum.inr PUnit.unit)).symm
  exact TargetEvaluation.unique rows _ (sequel.free_full seed).functional _ certified
    (DemandTerm.Eval.restrict (CubeSub.close true)
      (DemandTerm.Eval.call (records := rows) (op := retainedBeta) _ retainedRow (fun slot => by
        rcases slot with impossible | mark
        · exact impossible.elim
        · cases mark
          exact aligned ▸ DemandTerm.Eval.var (records := rows)
            (env := fun slot => rows.input betaRow slot) inputSlot)))

/-- At the original input, the second cell computes the true face of
    the first cell in the actual relative free model of the second append. -/
theorem canonical_previous_face :
    ∃ row : rows.Row newBeta,
      (∀ slot, rows.input row slot = demanded slot) ∧
      carrier.restrict (rows.output row) (CubeSub.close true) =
        carrier.restrict (rows.output retainedRow) (CubeSub.close true) := by
  obtain ⟨row, supplied⟩ := (sequel.argument_fibres rows (sequel.free_is_source_model seed) _ demanded).mp argument_admitted
  refine ⟨row, supplied, ?_⟩
  apply certified_incidence (sequel.written.identity freshPath) fresh_subject_exact fresh_degree_exact fresh_upper_exact row supplied
  dsimp only
  exact (sequel.original_endpoint rows (sequel.free_is_source_model seed) freshPath true
    (fresh_subject_exact.symm ▸ row)).2

theorem canonical_value :
    ∃ row : rows.Row newBeta,
      (∀ slot, rows.input row slot = demanded slot) ∧
      carrier.restrict (rows.output row) (CubeSub.close true) = includeSeed.apply (previousUnit.apply (8 : Nat)) := by
  obtain ⟨row, supplied, upper⟩ := canonical_previous_face
  exact ⟨row, supplied, upper.trans retained_face⟩

/-- A chain with the two actual adaptive append certificates. -/
noncomputable def nativeChain :=
  Chain.snoc (Chain.snoc .nil initialStep) step

theorem two_native_appends : nativeChain.length = 2 := rfl

theorem successive_and_one_shot_compare :
    Nonempty (Chain.Comparison (initialStep.reduct initialSeed) nativeChain) :=
  Chain.compare_nonempty (initialStep.reduct initialSeed) nativeChain (by decide)

end NatCubical.Glue.Sections.SignatureSequentialComputationExample
