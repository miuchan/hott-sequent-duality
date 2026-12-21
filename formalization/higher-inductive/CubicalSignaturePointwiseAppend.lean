import CubicalSignaturePointwiseCompiler
import CubicalSignatureFiniteAppendTower
import CubicalSignatureIndependentSourceExample

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction

open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open FiniteAppendTower
open PointwiseCompiler

universe m

namespace PointwiseAppend

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "StageType" => FiniteAppendTower.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq Assembly.classical

section Initial

variable {Root RootLabel : Type m} {table : Table SortLabel VarLabel Token Root RootLabel}
  (body : Body (J := J) table)
  (policy : ∀ header : Table.Checked sorts table, DeclarativeRaw.Named.Source.GuardPolicy (sig := header.signature) C)

/-- The first stage is computed from the declared source evidence,
    with no finite cover or preexisting compiler result. -/
noncomputable def initial (read : Evidence body policy) : StageType :=
  ⟨Root,RootLabel,table,body,policy,compile body sortEq policy read⟩

theorem initial_replays (read : Evidence body policy) :
    Independent.check body sortEq Assembly.classical policy = some (initial (sortEq := sortEq) body policy read).compiled :=
  compiler_replay body sortEq policy read

end Initial

/-- An append chooses a written arbitrary-index block. The new header
    reads, rather than a checked header package, are the given evidence. -/
structure Request (earlier : StageType) where
  Root : Type m
  Label : Type m
  table : Table SortLabel VarLabel Token Root Label
  headerReads : HeaderReads sorts table
  additions : Additions (J := J) earlier.table table
  policy : DeclarativeRaw.Named.Source.GuardPolicy
    (sig := (Table.appendChecked earlier.table table sorts earlier.compiled.headers (headers headerReads)).signature) C
  overlaps : SharedPolicy.SharedSupport earlier.compiled.headers (headers headerReads) Assembly.classical Assembly.classical_complete
    (earlier.policy earlier.compiled.headers)
  coverage : SharedPolicy.Coverage

namespace Request

variable {earlier : StageType} (request : Request earlier)

noncomputable abbrev header := headers request.headerReads
noncomputable abbrev joined := Table.appendChecked earlier.table request.table sorts earlier.compiled.headers request.header
abbrev written := Body.append earlier.table request.table earlier.body request.additions

local notation "NewHead" => newTyped earlier.compiled.headers request.header
local notation "Domain" => newDomain earlier.compiled.headers request.header request.additions
local notation "EquationAddress" => (i : J.Obj) × (e : Nat) × request.additions.IndexLaw i e

noncomputable def joinedPolicy (checked : Table.Checked sorts (Table.append earlier.table request.table)) :
    DeclarativeRaw.Named.Source.GuardPolicy (sig := checked.signature) C :=
  SharedPolicy.compilerPolicy earlier.compiled.headers request.header Assembly.classical Assembly.classical_complete
    (earlier.policy earlier.compiled.headers) request.policy request.overlaps request.coverage checked

/-- Only the genuinely added clauses are described. Domain readings
    record present dependent fields, and both boundaries are typed at
    their own actual subject. There are no lowering or compilation runs
    in these fields. -/
structure NewReadings where
  domains : ∀ op : request.header.signature.Operation,
    DomainReading J (Table.append earlier.table request.table) (request.joined.inputFit (NewHead op)) (Domain op)
  domainScopes : ∀ op, ∃ context, (DomainReading.print request.joined (domains op)).Reads context
  equations : ∀ address : EquationAddress, EquationReading request.joined (request.additions.index address.2.2)
  equationScopes : ∀ address, (EquationReading.print request.joined (equations address)).WellScoped
  cellScopes : ∀ name : request.additions.Identity, ((request.additions.identity name).lower request.joined).WellScoped

local notation "NewReadType" => NewRead earlier.compiled.headers request.header request.additions sortEq Assembly.classical
local notation "Scope" => ScopedPackage earlier.compiled.headers request.header request.additions sortEq Assembly.classical earlier.body

noncomputable def selectNew (read : request.NewReadings) : NewReadType where
  domain op := DomainReading.print request.joined (read.domains op)
  domainLower op := DomainReading.lower request.joined sortEq (read.domains op)
  domainScope op := ⟨Classical.choose (read.domainScopes op), Classical.choose_spec (read.domainScopes op)⟩
  equation address := EquationReading.print request.joined (read.equations address)
  equationLower address := EquationReading.lower request.joined sortEq (read.equations address)
  equationScope address := Classical.choice ((EquationReading.print request.joined (read.equations address)).certified_iff.mpr
    (read.equationScopes address))
  cellScope name := Classical.choice (((request.additions.identity name).lower request.joined).certified_iff.mpr (read.cellScopes name))

theorem new_reflects (actual : NewReadType) : Nonempty request.NewReadings := by
  let domains op := DomainReading.reflect request.joined sortEq (request.joined.inputFit (NewHead op)) (Domain op)
    (actual.domainLower op)
  let equations address := EquationReading.reflect request.joined sortEq (actual.equationLower address)
  refine ⟨⟨fun op => Classical.choose (domains op), ?_, fun address => Classical.choose (equations address), ?_, ?_⟩⟩
  · intro op
    exact Eq.mpr (congrArg (fun printed => ∃ context, printed.Reads context) (Classical.choose_spec (domains op)))
      ⟨(actual.domainScope op).context, (actual.domainScope op).reads⟩
  · intro address
    exact Eq.mpr (congrArg (fun printed => printed.WellScoped) (Classical.choose_spec (equations address)))
      ((actual.equation address).certified_iff.mp ⟨actual.equationScope address⟩)
  · intro name
    exact _root_.Iff.mp ((request.additions.identity name).lower request.joined).certified_iff ⟨actual.cellScope name⟩

noncomputable def assemble (read : request.NewReadings) : Scope :=
  Classical.choice (build_scope earlier.compiled.headers request.header request.additions sortEq Assembly.classical earlier.body
    Assembly.classical_complete earlier.compiled.bodyRead earlier.compiled.result.named (request.selectNew read))

def Demands (read : request.NewReadings) : Prop :=
  AddedGuards (request.assemble read) request.joinedPolicy

/-- The independently given new readings and new demands determine
    one actual accepted append, even for arbitrary indexed families. -/
noncomputable def step (read : request.NewReadings) (guards : request.Demands read) : Step earlier :=
  ⟨request.Root, request.Label, request.table, request.additions, request.header, Assembly.classical_complete,
    request.policy, request.overlaps, request.coverage,
    AcceptedModel.ofAdded earlier.compiled request.header request.additions Assembly.classical_complete
      request.policy request.overlaps request.coverage (request.assemble read) guards⟩

theorem step_replays (read : request.NewReadings) (guards : request.Demands read) :
    Independent.check request.written sortEq Assembly.classical request.joinedPolicy =
      some (request.step read guards).next.compiled :=
  AcceptedModel.check_replay (request.step read guards).accepted

theorem check_iff_given_reads (read : request.NewReadings) :
    (Independent.check request.written sortEq Assembly.classical request.joinedPolicy).isSome ↔ request.Demands read :=
  acceptance_iff_added_via_policy earlier.compiled.headers request.header sortEq Assembly.classical earlier.body
    request.additions request.joinedPolicy Assembly.classical_complete earlier.compiled.bodyRead
    (earlier.policy earlier.compiled.headers) earlier.compiled.result (request.assemble read)
    (SharedPolicy.compiler_morphism earlier.compiled.headers request.header Assembly.classical Assembly.classical_complete
      (earlier.policy earlier.compiled.headers) request.policy request.overlaps request.coverage earlier.compiled.result.named.domains)

/-- Reflection recovers pointwise independent evidence and added-only
    guards, rather than returning an opaque success certificate. -/
theorem check_iff :
    (Independent.check request.written sortEq Assembly.classical request.joinedPolicy).isSome ↔
      ∃ read : request.NewReadings, request.Demands read := by
  constructor
  · intro accepted
    have found := ((whole_append_iff earlier.compiled.headers request.header request.additions sortEq Assembly.classical
      earlier.body request.joinedPolicy Assembly.classical_complete).mp accepted).1
    obtain ⟨fresh⟩ := (NewRead.check_iff earlier.compiled.headers request.header request.additions sortEq Assembly.classical
      Assembly.classical_complete).mp found
    obtain ⟨read⟩ := request.new_reflects fresh
    exact ⟨read, (request.check_iff_given_reads read).mp accepted⟩
  · rintro ⟨read, guards⟩
    exact Option.isSome_of_eq_some (request.step_replays read guards)

theorem append_and_compare {original : StageType} (chain : Chain original earlier)
    {X : Diagram.{m,m,m} J} (oldRows : original.Rows X) (read : request.NewReadings) (guards : request.Demands read) :
    (Independent.check request.written sortEq Assembly.classical request.joinedPolicy =
      some (request.step read guards).next.compiled) ∧
      Nonempty (Chain.Comparison oldRows (.snoc chain (request.step read guards))) :=
  ⟨request.step_replays read guards, Chain.compare_nonempty _ _ (Nat.zero_lt_succ _)⟩

end Request

namespace IndexedBatch

variable {I : Type m} {Root Label : I → Type m}
  (blocks : ∀ i, Table SortLabel VarLabel Token (Root i) (Label i))

/-- A small indexed collection of independently named tables has a
    disjoint namespace with an explicit block component in each key. -/
def table : Table SortLabel VarLabel Token (Sigma Root) (Sigma Label) where
  names :=
    let lookup := fun name : Sigma Label => ((blocks name.1).names.lookup name.2).map (Sigma.mk name.1)
    ⟨fun name root => lookup name = some root, lookup, fun _ _ => Iff.rfl⟩
  declare root := (blocks root.1).declare root.2

theorem lookup (block : I) (name : Label block) :
    (table blocks).names.lookup ⟨block,name⟩ = ((blocks block).names.lookup name).map (Sigma.mk block) := rfl

def rawOperation (block : I) (op : (blocks block).RawOperation) : (table blocks).RawOperation :=
  ⟨⟨block,op.1⟩,op.2⟩

theorem raw_layout (block : I) (op : (blocks block).RawOperation) :
    (table blocks).rawLayout (rawOperation blocks block op) = (blocks block).rawLayout op := rfl

theorem raw_lookup (block : I) (name : Table.HeadName (RootLabel := Label block) (Token := Token)) :
    (table blocks).rawLookup (⟨block,name.1⟩,name.2) = ((blocks block).rawLookup name).map (rawOperation blocks block) := by
  change (((blocks block).names.lookup name.1).map (Sigma.mk block)).bind _ =
    (((blocks block).names.lookup name.1).bind _).map _
  cases (blocks block).names.lookup name.1 with
  | none => rfl
  | some root =>
    change (((blocks block).declare root).readChoice name.2).map _ =
      ((((blocks block).declare root).readChoice name.2).map _).map _
    cases ((blocks block).declare root).readChoice name.2 <;> rfl

theorem headers_read (each : ∀ i, HeaderReads sorts (blocks i)) : HeaderReads sorts (table blocks) :=
  fun root => each root.1 root.2

theorem headers_check_iff : (Table.check sorts (table blocks) Assembly.classical).isSome ↔
    ∀ i, HeaderReads sorts (blocks i) := by
  refine (Table.check_iff sorts (table blocks) Assembly.classical Assembly.classical_complete).trans ?_
  exact ⟨fun whole block root => whole ⟨block,root⟩, headers_read blocks⟩

variable {earlier : StageType}

/-- The bodies are written over the actual joint namespace and retain
    their original slots. Index-law and cell addresses also name their
    block, independently of the size of the block index type. -/
structure Bodies where
  arguments : ∀ block (op : (blocks block).RawOperation),
    Domains (J := J) (Table.append earlier.table (table blocks)) ((blocks block).rawLayout op)
  IndexLaw : I → J.Obj → Nat → Type m
  index : ∀ {block i e}, IndexLaw block i e → Equation (Table.append earlier.table (table blocks)) i e
  Identity : I → Type m
  identity : ∀ block, Identity block → Cell (J := J) (Table.append earlier.table (table blocks))

variable (bodies : Bodies (earlier := earlier) blocks)

def additions : Additions (J := J) earlier.table (table blocks) where
  arguments op := bodies.arguments op.1.1 ⟨op.1.2,op.2⟩
  IndexLaw i e := (block : I) × bodies.IndexLaw block i e
  index address := bodies.index address.2
  Identity := Sigma bodies.Identity
  identity address := bodies.identity address.1 address.2

variable (declarations : ∀ i, HeaderReads sorts (blocks i))

local notation "BatchHeader" => headers (headers_read blocks declarations)
local notation "Joined" => Table.appendChecked earlier.table (table blocks) sorts earlier.compiled.headers BatchHeader

/-- Appending a batch uses the same checked rows, conditions and
    comparison as a single independently written request. -/
noncomputable def request
    (policy : DeclarativeRaw.Named.Source.GuardPolicy (sig := (Joined).signature) C)
    (overlaps : SharedPolicy.SharedSupport earlier.compiled.headers BatchHeader Assembly.classical Assembly.classical_complete
      (earlier.policy earlier.compiled.headers)) (coverage : SharedPolicy.Coverage) : Request earlier :=
  ⟨Sigma Root, Sigma Label, table blocks, headers_read blocks declarations, additions blocks bodies, policy, overlaps, coverage⟩

end IndexedBatch

/-- Each block carries pointwise clauses and only its added guard
    conditions. The sequence is finite, with arbitrary small indexing
    within each block. Its compiled endpoint is computed by the rules. -/
inductive Program (original : StageType) : StageType → Type (m+1) where
  | empty : Program original original
  | snoc {earlier : StageType} (prefixChain : Program original earlier) (request : Request earlier)
      (reads : request.NewReadings) (guards : request.Demands reads) :
      Program original (request.step reads guards).next

namespace Program

variable {original final : StageType}

noncomputable def realize : ∀ {endpoint : StageType}, Program original endpoint → Chain original endpoint
  | _, .empty => .nil
  | _, .snoc previous request reads guards => .snoc (realize previous) (request.step reads guards)

def length : ∀ {endpoint : StageType}, Program original endpoint → Nat
  | _, .empty => 0
  | _, .snoc previous _ _ _ => length previous + 1

theorem realize_length (script : Program original final) : script.realize.length = script.length := by
  induction script with
  | empty => rfl
  | snoc previous request reads guards ih => exact congrArg (fun size => size+1) ih

theorem final_replays (script : Program original final) :
    Independent.check final.body sortEq Assembly.classical final.policy = some final.compiled := by
  cases script with
  | empty => exact original.replays Assembly.classical_complete
  | snoc previous request reads guards => exact request.step_replays reads guards

theorem compare_models (script : Program original final) {X : Diagram.{m,m,m} J} (seed : original.Rows X)
    (empty : script.length = 0 → original.Full seed) : Nonempty (Chain.Comparison seed script.realize) :=
  Chain.compare seed script.realize (fun none => empty (script.realize_length.symm.trans none))

end Program

section FromRaw

variable {Root RootLabel : Type m} {table : Table SortLabel VarLabel Token Root RootLabel}
  (body : Body (J := J) table)
  (policy : ∀ header : Table.Checked sorts table, DeclarativeRaw.Named.Source.GuardPolicy (sig := header.signature) C)
  (first : Evidence body policy) {final : StageType}
  (script : Program (initial (sortEq := sortEq) body policy first) final)

/-- Both ordinary compiler outputs and the relative comparison follow
    directly from the raw pointwise evidence. Empty scripts compare when
    their original seed is already a full model. -/
theorem compile_and_compare {X : Diagram.{m,m,m} J}
    (originalRows : (initial (sortEq := sortEq) body policy first).Rows X)
    (empty : script.length = 0 → (initial (sortEq := sortEq) body policy first).Full originalRows) :
    Independent.check body sortEq Assembly.classical policy = some (initial (sortEq := sortEq) body policy first).compiled ∧
    Independent.check final.body sortEq Assembly.classical final.policy = some final.compiled ∧
      Nonempty (Chain.Comparison originalRows script.realize) :=
  ⟨initial_replays body policy first, script.final_replays, script.compare_models originalRows empty⟩

end FromRaw

namespace Example

private def ExactReflection {Root Label : Type m} {table : Table SortLabel VarLabel Token Root Label}
    {body : Body (J := J) table}
    {policy : ∀ header : Table.Checked sorts table, DeclarativeRaw.Named.Source.GuardPolicy (sig := header.signature) C}
    {target : Compiled body sortEq Assembly.classical policy}
    (_ : Independent.check body sortEq Assembly.classical policy = some target) : Prop :=
    ∃ read : Evidence body policy, Independent.check body sortEq Assembly.classical policy =
      some (compile body sortEq policy read) ∧ compile body sortEq policy read = target

private theorem recover_at {Root Label : Type m} {table : Table SortLabel VarLabel Token Root Label}
    {body : Body (J := J) table}
    {policy : ∀ header : Table.Checked sorts table, DeclarativeRaw.Named.Source.GuardPolicy (sig := header.signature) C}
    {target : Compiled body sortEq Assembly.classical policy}
    (found : Independent.check body sortEq Assembly.classical policy = some target) : ExactReflection found := by
  obtain ⟨read, exactCompiler⟩ := compiler_recovers body sortEq policy target
  exact ⟨read, exactCompiler.symm ▸ found, exactCompiler⟩

/-- The independent example has a function-indexed external family
    and retained function-indexed arguments. Its pointwise reading
    recovers the exact previously verified compiler output. -/
theorem function_indexed_source : ExactReflection Independent.Example.checked_whole_source :=
  recover_at Independent.Example.checked_whole_source

end Example

end PointwiseAppend

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
