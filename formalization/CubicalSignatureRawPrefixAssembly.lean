import CubicalSignatureRawPrefixRecovery

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.RawPrefixRecovery

open Signature
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)

universe m

variable {J : SortCategory.{m,m}}
  {SortLabel VarLabel Token Root Label : Type m}
  (whole : Table SortLabel VarLabel Token Root Label) (visible : Root → Prop)
  {sorts : Names SortLabel J.Obj}

set_option hygiene false in
local notation "Smaller" => table whole visible

section Assemble

open PointwiseCompiler (DomainReading EquationReading)

variable (header : Table.Checked sorts Smaller) (sortEq : DecidableEq J.Obj)

structure DomainAt (op : header.signature.Operation) where
  body : Domains (J := J) Smaller ((Smaller).rawLayout (header.rawOperation op))
  reading : DomainReading J Smaller (header.inputFit op) body
  context : Context header.signature (header.signature.head op).inputs
  checked : (reading.print header).Reads context

structure IndexAtAddress (i : J.Obj) (d : Nat) where
  body : Equation (J := J) Smaller i d
  reading : EquationReading header body
  checked : (reading.print header).Checked

structure CellAtAddress where
  body : Cell (J := J) Smaller
  checked : (body.lower header).Checked
  size : (header.signature.head checked.op.val).cube = body.dimension + 1

structure ScopedSource where
  raw : Body (J := J) Smaller
  named : DeclarativeRaw.Named.Source VarLabel header.names
  lowered : raw.lower header sortEq Assembly.classical = some named
  checked : named.Scoped
  size : ∀ name : named.Identity,
    (header.signature.head (checked.cells name).op.val).cube = named.dimension name + 1

variable (domains : ∀ op, DomainAt whole visible header op)

private noncomputable def rawArguments (op : (Smaller).RawOperation) :
    Domains (J := J) Smaller ((Smaller).rawLayout op) :=
  cast (congrArg (fun op => Domains (J := J) Smaller ((Smaller).rawLayout op)) (header.raw_typed_inverse op))
    (domains (header.typedOperation op)).body

private theorem uncast {A : Type _} (family : A → Type _) (value : ∀ x, family x) {x y : A} (same : x = y) :
    cast (congrArg family same) (value x) = value y := by
  cases same
  rfl

private theorem rawArgument_actual (op : header.signature.Operation) :
    rawArguments whole visible header domains (header.rawOperation op) = (domains op).body :=
  uncast (fun chosen => Domains (J := J) Smaller ((Smaller).rawLayout (header.rawOperation chosen)))
    (fun chosen => (domains chosen).body) (header.typed_raw_inverse op)

private theorem print_retype {layout arity} {fit : Layout.Fits J layout arity}
    {first next : Domains (J := J) Smaller layout} (same : first = next)
    (reading : DomainReading J Smaller fit first) :
    DomainReading.print header (cast (congrArg (DomainReading J Smaller fit) same) reading) =
      DomainReading.print header reading := by
  cases same
  rfl

variable (indices : J.Obj → Nat → Type m) (cells : Type m)
  (observations : ∀ {i d}, indices i d → IndexAtAddress whole visible header i d)
  (endpoints : cells → CellAtAddress whole visible header)

/-- Collect recovered raw clauses to make one genuine independent
    source and rerun its whole body lowering and named scoping. -/
noncomputable def assemble : ScopedSource whole visible header sortEq := by
  let raw : Body (J := J) Smaller :=
    ⟨rawArguments whole visible header domains, indices, fun key => (observations key).body, cells,
      fun key => (endpoints key).body⟩
  let read : PointwiseCompiler.BodyReading header raw :=
    ⟨fun op => cast (congrArg (DomainReading J Smaller (header.inputFit op))
        (rawArgument_actual whole visible header domains op).symm) (domains op).reading,
      fun address => (observations address.2.2).reading⟩
  let checked : read.named.Scoped := by
    refine ⟨?_, fun address => (observations address.2.2).checked, fun key => (endpoints key).checked⟩
    intro op
    refine ⟨(domains op).context, ?_⟩
    exact Eq.mp (congrArg (fun printed => printed.Reads (domains op).context)
      (print_retype whole visible header (rawArgument_actual whole visible header domains op).symm (domains op).reading).symm)
      (domains op).checked
  exact ⟨raw, read.named, PointwiseCompiler.BodyReading.lower header sortEq raw read, checked,
    fun key => (endpoints key).size⟩

end Assemble

namespace ScopedSource

variable {header : Table.Checked sorts Smaller} {sortEq : DecidableEq J.Obj}
  (source : ScopedSource whole visible header sortEq)

theorem scope_replay :
    source.named.scope sortEq Assembly.classical = some source.checked :=
  source.named.scope_replay sortEq Assembly.classical Assembly.classical_complete source.checked

section Policy

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  (policy : ∀ choice : Table.Checked sorts Smaller, DeclarativeRaw.Named.Source.GuardPolicy (sig := choice.signature) C)

/-- Recovered cell scope includes the size check. The remaining
    requirements license the actual index and endpoint codes at their
    extracted dependent contexts. -/
structure RemainingGuards : Prop where
  domains : ∀ op, DeclarativeRaw.PrefixPlan.Conditions (source.checked.plan (policy header)).shape.domains
    ((source.checked.plan (policy header)).earlier op)
  indices : ∀ a : source.named.IndexAddress,
    DeclarativeRaw.LocalCode.Conditions (source.checked.plan (policy header)).shape.domains
      ((source.checked.plan (policy header)).completeScope (source.checked.direct.index a.2.2).op)
      ((source.checked.plan (policy header)).shape.index a)
  endpoints : ∀ a : source.named.Identity × Bool,
    DeclarativeRaw.LocalCode.Conditions (source.checked.plan (policy header)).shape.domains
      ((source.checked.plan (policy header)).completeScope (source.checked.direct.cell a.1))
      ((source.checked.plan (policy header)).shape.endpoint a.1 a.2)

theorem conditions_iff : (source.checked.plan (policy header)).Conditions ↔ RemainingGuards whole visible source policy :=
  ⟨fun accepted => ⟨accepted.1, accepted.2.1, accepted.2.2.2⟩,
    fun checks => ⟨checks.domains, checks.indices, source.size, checks.endpoints⟩⟩

def accepted (guards : RemainingGuards whole visible source policy) :
    Independent.Compiled source.raw sortEq Assembly.classical policy :=
  ⟨header, source.named, source.lowered, ⟨source.checked, (source.conditions_iff whole visible policy).mpr guards⟩⟩

theorem compiler_replay (guards : RemainingGuards whole visible source policy) :
    Independent.check source.raw sortEq Assembly.classical policy = some (source.accepted whole visible policy guards) :=
  Independent.check_replay source.raw sortEq Assembly.classical policy Assembly.classical_complete _

/-- Exact guard criterion for the actual compiler on the assembled
    source. Its successful header, body and scope are already determined. -/
theorem compiler_iff :
    (Independent.check source.raw sortEq Assembly.classical policy).isSome ↔ RemainingGuards whole visible source policy := by
  unfold Independent.check
  rw [Table.check_replay sorts Smaller Assembly.classical Assembly.classical_complete header]
  change ((source.raw.lower header sortEq Assembly.classical).attach.bind _).isSome ↔ _
  rw [Option.attach_eq_some _ ⟨source.named, source.lowered⟩]
  change ((source.named.check sortEq Assembly.classical (policy header)).map _).isSome ↔ _
  rw [Option.isSome_map]
  unfold DeclarativeRaw.Named.Source.check
  rw [source.scope_replay whole visible]
  change (((source.checked.plan (policy header)).run Assembly.classical).map _).isSome ↔ _
  rw [Option.isSome_map]
  exact ((source.checked.plan (policy header)).run_iff Assembly.classical Assembly.classical_complete).trans
    (source.conditions_iff whole visible policy)

end Policy
end ScopedSource

section ReflectGuards

open GuardTransitivity.Local (PrefixSupport)

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J} {base : Signature J} {Label : Type m}
  (lookup : Label → base.Constructor)

set_option hygiene false in
local notation "Source" => OperationReindex.indexed base lookup

variable (small : Signature.Domains Source) (big : Signature.Domains base)
  (exactDomains : ∀ op, big.context (OperationReindex.operation base lookup op) =
    OperationReindex.context base lookup (small.context op))

include exactDomains in
theorem reflect_code_conditions {arity} {source : Context Source arity} {target : Context base arity}
    (before : PrefixSupport C source) (after : PrefixSupport C target)
    (reflect : ∀ query, after.CertifiedQuery (OperationReindex.test base lookup C query) → before.CertifiedQuery query)
    {i d} (body : Code Source arity.scope i d)
    (checked : DeclarativeRaw.LocalCode.Conditions big after (OperationReindex.code base lookup body)) :
    DeclarativeRaw.LocalCode.Conditions small before body := by
  induction body with
  | var _ => exact True.intro
  | restrict _ _ ih => exact ih checked
  | project _ _ ih => exact ih checked
  | apply op args ih =>
    refine ⟨fun slot => ih slot (checked.1 slot), ?_⟩
    intro guard
    let ctx := small.context op
    let largeOp := OperationReindex.operation base lookup op
    let inputs := fun slot => (args slot).lower C
    let wideInputs := fun slot => (OperationReindex.code base lookup (args slot)).lower C
    have sameInputs : wideInputs = fun slot => OperationReindex.term base lookup C (inputs slot) :=
      funext (fun slot => OperationReindex.lower_code base lookup (C := C) (args slot))
    let obligations (context : Context base (base.head largeOp).inputs) :=
      ∀ guard : context.Guard, after.CertifiedQuery ((context.test C guard).substitutePositive wideInputs)
    have requires : obligations (big.context largeOp) := checked.2
    have expanded : obligations (OperationReindex.context base lookup ctx) :=
      Eq.mp (congrArg obligations (exactDomains op)) requires
    obtain ⟨selected, reads⟩ := OperationReindex.oldGuard_onto base lookup ctx guard
    have selectedProof := expanded selected
    change after.CertifiedQuery (((OperationReindex.context base lookup ctx).test C selected).substitutePositive wideInputs)
      at selectedProof
    rw [sameInputs, OperationReindex.guard_substitute, reads] at selectedProof
    exact reflect _ selectedProof

include exactDomains in
theorem reflect_prefix_conditions
    (before : DeclarativeRaw.Named.Source.GuardPolicy (sig := Source) C)
    (after : DeclarativeRaw.Named.Source.GuardPolicy (sig := base) C)
    (reflect : ∀ {arity} (earlier : Context Source arity) query,
      (after.earlier (OperationReindex.context base lookup earlier)).CertifiedQuery (OperationReindex.test base lookup C query) →
        (before.earlier earlier).CertifiedQuery query)
    {arity} (body : Context Source arity)
    (checked : DeclarativeRaw.PrefixPlan.Conditions big (after.planPrefix (OperationReindex.context base lookup body))) :
    DeclarativeRaw.PrefixPlan.Conditions small (before.planPrefix body) := by
  induction body with
  | empty => exact True.intro
  | @extend prior I sort cube earlier fields ih =>
    refine ⟨ih checked.1, ?_⟩
    intro tag
    let slot : {i // ((fields i).map (OperationReindex.index base lookup)).isSome} :=
      ⟨tag.val, by simpa only [Option.isSome_map] using tag.property⟩
    let field := (fields tag.val).get tag.property
    have exactField : ((fields slot.val).map (OperationReindex.index base lookup)).get slot.property =
        OperationReindex.index base lookup field := Option.get_map
    have steps := checked.2 slot
    change DeclarativeRaw.LocalCode.Conditions big (after.earlier (OperationReindex.context base lookup earlier))
      (((fields slot.val).map (OperationReindex.index base lookup)).get slot.property).expected at steps
    rw [exactField] at steps
    exact reflect_code_conditions lookup small big exactDomains _ _ (reflect earlier) field.expected steps

end ReflectGuards

section ActualSource

open PointwiseCompiler (DomainReading)

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J} {sortEq : DecidableEq J.Obj}
  (original : Body (J := J) whole)
  {policy : ∀ header : Table.Checked sorts whole, DeclarativeRaw.Named.Source.GuardPolicy (sig := header.signature) C}
  (compiled : Independent.Compiled original sortEq Assembly.classical policy)

/-- Law addresses are selected in the original raw source. -/
structure LawSelection (body : Body (J := J) whole) where
  index : ∀ {i d}, body.IndexLaw i d → Prop
  cell : body.Identity → Prop

variable (selection : LawSelection whole original)

set_option hygiene false in
local notation "Earlier" => checkedHeader whole visible compiled.headers
set_option hygiene false in
local notation "Embed" => inclusion whole visible
set_option hygiene false in
local notation "Keep" => (fun name : {root : Root // visible root} => name.val)
set_option hygiene false in
local notation "Expand(" op ")" => OperationReindex.operation compiled.headers.signature Keep op
set_option hygiene false in
local notation "Written" => compiled.result.certificate.lower
set_option hygiene false in
local notation "IndexName(" i "," d ")" => ({name : original.IndexLaw i d // selection.index name})
set_option hygiene false in
local notation "CellName" => ({name : original.Identity // selection.cell name})

private def indexAddress {i d} (name : original.IndexLaw i d) : (Written).IndexLaw i d :=
  cast (AppendConstruction.acceptedIndexType compiled.bodyRead compiled.result).symm name

private def cellAddress (name : original.Identity) : (Written).Identity :=
  cast (AppendConstruction.acceptedCellType compiled.bodyRead compiled.result).symm name

private def originalCellObservation (name : original.Identity) : HeaderInclusion.CellData compiled.headers.signature :=
  let address := cellAddress whole original compiled name
  ⟨(Written).dimension address, (Written).cell address, (Written).identity address⟩

/-- Only the used roots in an actual selected clause must be visible.
    Constructor arguments are indexed by all actual selected external choices. -/
structure Closed : Prop where
  domains : ∀ (op : (Earlier).signature.Operation) root,
    DependencyProvenance.domains root (original.arguments (compiled.headers.rawOperation (Expand(op)))) → visible root
  indices : ∀ {i d} (name : IndexName(i, d)) root,
    DependencyProvenance.rawEquation root (original.index name.val) → visible root
  cells : ∀ (name : CellName) root side,
    DependencyProvenance.rawCellEndpoint root (original.identity name.val) side → visible root

/-- This package remembers both the smaller clauses and their exact
    correspondence to the actual outer compiler result. -/
structure RecoveredSource where
  domains : ∀ op : (Earlier).signature.Operation, DomainAt whole visible Earlier op
  indices : ∀ {i d}, IndexName(i, d) → IndexAtAddress whole visible Earlier i d
  cells : CellName → CellAtAddress whole visible Earlier
  domainRaw : ∀ op, (Embed).domains (domains op).body =
    original.arguments (compiled.headers.rawOperation (Expand(op)))
  domainTyped : ∀ op, OperationReindex.context compiled.headers.signature Keep (domains op).context =
    (Written).domains.context (Expand(op))
  indexRaw : ∀ {i d} (name : IndexName(i, d)), (Embed).equation (indices name).body = original.index name.val
  indexTyped : ∀ {i d} (name : IndexName(i, d)),
    OperationReindex.equation compiled.headers.signature Keep (HeaderInclusion.observation (indices name).checked) =
      (Written).indexEquation (indexAddress whole original compiled name.val)
  cellRaw : ∀ (name : CellName), (Embed).cell (cells name).body = original.identity name.val
  cellTyped : ∀ (name : CellName),
    HeaderInclusion.reindexCell compiled.headers.signature Keep
      (HeaderInclusion.cellData ((cells name).body.lower Earlier) (cells name).checked (cells name).size) =
        originalCellObservation whole original compiled name.val

private theorem print_fit {arity layout} (localHeader : Table.Checked sorts Smaller)
    {prior next : Layout.Fits J layout arity} (same : prior = next)
    {raw : Domains (J := J) Smaller layout} (read : DomainReading J Smaller prior raw) :
    DomainReading.print localHeader (cast (congrArg (fun fit => DomainReading J Smaller fit raw) same) read) =
      DomainReading.print localHeader read := by
  cases same
  rfl

private theorem inner_domain (op : (Earlier).signature.Operation)
    (within : ∀ (other : (Earlier).signature.Operation) root,
      DependencyProvenance.domains root (original.arguments (compiled.headers.rawOperation (Expand(other)))) → visible root) :
    ∃ chosen : DomainAt whole visible Earlier op,
      (Embed).domains chosen.body = original.arguments (compiled.headers.rawOperation (Expand(op))) ∧
      OperationReindex.context compiled.headers.signature Keep chosen.context =
        (Written).domains.context (Expand(op)) := by
  obtain ⟨actual, _⟩ := compiler_domains_recover whole visible sortEq original compiled within
  let read := actual op
  have sameFit : compiled.headers.inputFit (Expand(op)) = (Earlier).inputFit op := Subsingleton.elim _ _
  let typed : DomainReading J Smaller ((Earlier).inputFit op) read.body :=
    cast (congrArg (fun fit => DomainReading J Smaller fit read.body) sameFit) read.reading
  have printed : DomainReading.print Earlier typed = DomainReading.print Earlier read.reading :=
    print_fit whole visible Earlier sameFit read.reading
  exact ⟨⟨read.body, typed, read.context, printed.symm ▸ read.checked⟩, read.exactBody, read.exactContext⟩

private theorem inner_index {i d} (name : original.IndexLaw i d)
    (within : ∀ root, DependencyProvenance.rawEquation root (original.index name) → visible root) :
    ∃ chosen : IndexAtAddress whole visible Earlier i d,
      (Embed).equation chosen.body = original.index name ∧
      OperationReindex.equation compiled.headers.signature Keep (HeaderInclusion.observation chosen.checked) =
        (Written).indexEquation (indexAddress whole original compiled name) := by
  obtain ⟨header, named, lowered, accepted⟩ := compiled
  obtain ⟨_, _, _, each, same⟩ := original.lower_exact header sortEq Assembly.classical lowered
  subst named
  obtain ⟨prior, exact, resolved, found, _, _, native⟩ :=
    recover_checked_index whole visible header sortEq (original.index name) (each ⟨i,d,name⟩)
      (accepted.named.indices ⟨i,d,name⟩) within
  exact ⟨⟨prior, resolved, found⟩, exact, native⟩

private theorem inner_cell (name : original.Identity)
    (within : ∀ root side, DependencyProvenance.rawCellEndpoint root (original.identity name) side → visible root) :
    ∃ chosen : CellAtAddress whole visible Earlier,
      (Embed).cell chosen.body = original.identity name ∧
      HeaderInclusion.reindexCell compiled.headers.signature Keep
        (HeaderInclusion.cellData (chosen.body.lower Earlier) chosen.checked chosen.size) =
          originalCellObservation whole original compiled name := by
  obtain ⟨header, named, lowered, accepted⟩ := compiled
  obtain ⟨_, _, _, _, same⟩ := original.lower_exact header sortEq Assembly.classical lowered
  subst named
  obtain ⟨prior, exact, found, _, size, native⟩ :=
    recover_checked_cell whole visible header sortEq (original.identity name)
      (accepted.named.cells name) (accepted.guards.2.2.1 name) within
  exact ⟨⟨prior, found, size⟩, exact, native⟩

/-- Recover the smaller source clauses and their checker results
    from one accepted outer source. -/
noncomputable def recoverSource (closed : Closed whole visible original compiled selection) :
    RecoveredSource whole visible original compiled selection :=
  let domainProof op := inner_domain whole visible original compiled op closed.domains
  let indexProof {i d} (name : IndexName(i, d)) := inner_index whole visible original compiled name.val (closed.indices name)
  let cellProof (name : CellName) := inner_cell whole visible original compiled name.val (closed.cells name)
  { domains := fun op => Classical.choose (domainProof op)
    indices := fun name => Classical.choose (indexProof name)
    cells := fun name => Classical.choose (cellProof name)
    domainRaw := fun op => (Classical.choose_spec (domainProof op)).1
    domainTyped := fun op => (Classical.choose_spec (domainProof op)).2
    indexRaw := fun name => (Classical.choose_spec (indexProof name)).1
    indexTyped := fun name => (Classical.choose_spec (indexProof name)).2
    cellRaw := fun name => (Classical.choose_spec (cellProof name)).1
    cellTyped := fun name => (Classical.choose_spec (cellProof name)).2 }

namespace RecoveredSource

variable (recovered : RecoveredSource whole visible original compiled selection)

noncomputable def assembled : ScopedSource whole visible Earlier sortEq :=
  assemble whole visible Earlier sortEq recovered.domains (fun i d => IndexName(i, d)) CellName
    recovered.indices recovered.cells

/-- The assembled raw reader at each originally selected external
    operation is literally the recovered earlier argument telescope. -/
theorem raw_domain (op : (Earlier).signature.Operation) :
    (Embed).domains ((recovered.assembled whole visible original compiled selection).raw.arguments ((Earlier).rawOperation op)) =
      original.arguments (compiled.headers.rawOperation (Expand(op))) :=
  (congrArg (Embed).domains (rawArgument_actual whole visible Earlier recovered.domains op)).trans (recovered.domainRaw op)

theorem raw_index {i d} (name : IndexName(i, d)) :
    (Embed).equation ((recovered.assembled whole visible original compiled selection).raw.index name) =
      original.index name.val :=
  recovered.indexRaw name

theorem raw_cell (name : CellName) :
    (Embed).cell ((recovered.assembled whole visible original compiled selection).raw.identity name) =
      original.identity name.val :=
  recovered.cellRaw name

variable (earlierPolicy : ∀ header : Table.Checked sorts Smaller,
  DeclarativeRaw.Named.Source.GuardPolicy (sig := header.signature) C)

set_option hygiene false in
local notation "ScopeSource" => recovered.assembled whole visible original compiled selection

set_option hygiene false in
local notation "Narrow" => earlierPolicy Earlier
set_option hygiene false in
local notation "Wide" => policy compiled.headers
set_option hygiene false in
local notation "SmallerDomains" => (ScopeSource).checked.domains
set_option hygiene false in
local notation "LargerDomains" => compiled.result.named.domains
set_option hygiene false in
local notation "NativeContext(" body ")" => OperationReindex.context compiled.headers.signature Keep body
set_option hygiene false in
local notation "NativeTest(" query ")" => OperationReindex.test compiled.headers.signature Keep C query

/-- A policy can reflect certified queries at the reindexed contexts.
    This refers only to the policy and its local query certification. -/
structure ReflectsPolicy : Prop where
  earlier : ∀ {arity} (body : Context (Earlier).signature arity) query,
    ((Wide).earlier (NativeContext(body))).CertifiedQuery (NativeTest(query)) →
      ((Narrow).earlier body).CertifiedQuery query
  law : ∀ (op : (Earlier).signature.Operation) (body : Context (Earlier).signature ((Earlier).signature.head op).inputs) query,
    ((Wide).law (Expand(op)) (NativeContext(body))).CertifiedQuery (NativeTest(query)) →
      ((Narrow).law op body).CertifiedQuery query

private theorem domains_aligned (op : (Earlier).signature.Operation) :
    (LargerDomains).context (Expand(op)) = NativeContext((SmallerDomains).context op) :=
  (recovered.domainTyped op).symm

/-- All guards of the assembled source follow from the actual outer
    accepted guards if the chosen prefix policy reflects certification. -/
theorem guards_from_original (reflects : ReflectsPolicy whole visible original compiled earlierPolicy) :
    ScopedSource.RemainingGuards whole visible ScopeSource earlierPolicy := by
  have exactDomains := domains_aligned whole visible original compiled selection recovered
  refine ⟨?_, ?_, ?_⟩
  · intro op
    let body := (SmallerDomains).context op
    have accepted := compiled.result.guards.1 (Expand(op))
    change DeclarativeRaw.PrefixPlan.Conditions LargerDomains
      ((Wide).planPrefix ((LargerDomains).context (Expand(op)))) at accepted
    rw [exactDomains op] at accepted
    exact reflect_prefix_conditions (base := compiled.headers.signature) Keep SmallerDomains LargerDomains exactDomains Narrow Wide
      (fun body query => reflects.earlier body query) body accepted
  · intro address
    rcases address with ⟨i, d, name⟩
    have accepted := compiled.result.guards.2.1 ⟨i, d, indexAddress whole original compiled name.val⟩
    let requirement (law : Signature.Equation compiled.headers.signature i d) :=
      DeclarativeRaw.LocalCode.Conditions LargerDomains ((Wide).law law.op ((LargerDomains).context law.op)) law.result
    let small := HeaderInclusion.observation (recovered.indices name).checked
    have checks := Eq.mpr (congrArg requirement (recovered.indexTyped name)) accepted
    change DeclarativeRaw.LocalCode.Conditions LargerDomains ((Wide).law (Expand(small.op))
      ((LargerDomains).context (Expand(small.op)))) (OperationReindex.code compiled.headers.signature Keep small.result) at checks
    rw [exactDomains small.op] at checks
    exact reflect_code_conditions (base := compiled.headers.signature) Keep SmallerDomains LargerDomains exactDomains _ _
      (reflects.law small.op ((SmallerDomains).context small.op)) small.result checks
  · rintro ⟨name, side⟩
    have accepted := compiled.result.guards.2.2.2 (cellAddress whole original compiled name.val, side)
    let requirement (data : HeaderInclusion.CellData compiled.headers.signature) :=
      DeclarativeRaw.LocalCode.Conditions LargerDomains ((Wide).law data.2.1 ((LargerDomains).context data.2.1))
        (data.2.2.endpoint side)
    let small := recovered.cells name
    let op := small.checked.op.val
    let result := (small.checked.ends side).code
    have checks := Eq.mpr (congrArg requirement (recovered.cellTyped name)) accepted
    change DeclarativeRaw.LocalCode.Conditions LargerDomains ((Wide).law (Expand(op)) ((LargerDomains).context (Expand(op))))
      (OperationReindex.code compiled.headers.signature Keep result) at checks
    rw [exactDomains op] at checks
    exact reflect_code_conditions (base := compiled.headers.signature) Keep SmallerDomains LargerDomains exactDomains _ _
      (reflects.law op ((SmallerDomains).context op)) result checks

variable (guards : ScopedSource.RemainingGuards whole visible ScopeSource earlierPolicy)

set_option hygiene false in
local notation "EarlierCompiler" => ScopedSource.accepted whole visible ScopeSource earlierPolicy guards
set_option hygiene false in
local notation "EarlierWritten" => (EarlierCompiler).result.certificate.lower

theorem assembled_compiler_exact :
    Independent.check (ScopeSource).raw sortEq Assembly.classical earlierPolicy = some EarlierCompiler :=
  ScopedSource.compiler_replay whole visible ScopeSource earlierPolicy guards

theorem compiled_domain (op : (Earlier).signature.Operation) :
    OperationReindex.context compiled.headers.signature Keep ((EarlierWritten).domains.context op) =
      (Written).domains.context (Expand(op)) :=
  recovered.domainTyped op

theorem compiled_index {i d} (name : IndexName(i, d)) :
    OperationReindex.equation compiled.headers.signature Keep ((EarlierWritten).indexEquation name) =
      (Written).indexEquation (indexAddress whole original compiled name.val) :=
  recovered.indexTyped name

theorem compiled_cell (name : CellName) :
    HeaderInclusion.reindexCell compiled.headers.signature Keep
      ⟨(EarlierWritten).dimension name, (EarlierWritten).cell name, (EarlierWritten).identity name⟩ =
        originalCellObservation whole original compiled name.val :=
  recovered.cellTyped name

theorem compiler_replay_of_policy (reflects : ReflectsPolicy whole visible original compiled earlierPolicy) :
    let proof := guards_from_original whole visible original compiled selection recovered earlierPolicy reflects
    Independent.check (ScopeSource).raw sortEq Assembly.classical earlierPolicy =
      some (ScopedSource.accepted whole visible ScopeSource earlierPolicy proof) :=
  assembled_compiler_exact whole visible original compiled selection recovered earlierPolicy
    (guards_from_original whole visible original compiled selection recovered earlierPolicy reflects)

end RecoveredSource
end ActualSource

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.RawPrefixRecovery
