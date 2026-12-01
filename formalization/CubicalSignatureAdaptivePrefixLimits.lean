import CubicalSignatureGeneratedDeclarationStages
import CubicalSignatureAdaptiveAppendChains

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent

open Signature
open AppendConstruction
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open PointwiseCompiler (BodyReading DomainReading EquationReading)
open AdaptiveGuards (PrefixReads Writer)

universe m

namespace PrefixLimits

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {whole : Table SortLabel VarLabel Token Root Label}
  (header : Table.Checked sorts whole) (body : Body (J := J) whole)

set_option hygiene false in
local notation "At(" visible ")" => RawPrefixRecovery.table whole visible
set_option hygiene false in
local notation "Before(" visible ")" => RawPrefixRecovery.checkedHeader whole visible header
set_option hygiene false in
local notation "Expand(" visible ")" => (fun root : {root : Root // visible root} => root.val)
set_option hygiene false in
local notation "Embed(" visible ")" => RawPrefixRecovery.inclusion whole visible
set_option hygiene false in
local notation "Operation(" visible ")" => OperationReindex.operation header.signature (Expand(visible))

/-- A local adaptive compiler certificate with exact raw clause
    comparisons into an independently written prospective limit. -/
structure Prefix where
  visible : Root → Prop
  raw : Body (J := J) (At(visible))
  read : BodyReading (Before(visible)) raw
  scope : read.named.Scoped
  guards : AdaptiveGuards.Scoped.Conditions scope.directShape C
  indexAddress : ∀ {i d}, raw.IndexLaw i d → body.IndexLaw i d
  cellAddress : raw.Identity → body.Identity
  rawDomain : ∀ op : (Before(visible)).signature.Operation,
    (Embed(visible)).domains (raw.arguments ((Before(visible)).rawOperation op)) =
      body.arguments (header.rawOperation (Operation(visible) op))
  rawIndex : ∀ {i d} (name : raw.IndexLaw i d),
    (Embed(visible)).equation (raw.index name) = body.index (indexAddress name)
  rawCell : ∀ name, (Embed(visible)).cell (raw.identity name) = body.identity (cellAddress name)

namespace Prefix

variable {header body} (earlier : Prefix (C := C) header body)

noncomputable def compiler : AdaptiveSequential.Compiled C sorts sortEq earlier.raw :=
  ⟨Before(earlier.visible), earlier.read.named, BodyReading.lower (Before(earlier.visible)) sortEq earlier.raw earlier.read,
    earlier.scope, earlier.guards⟩

theorem replays : AdaptiveSequential.check earlier.raw C sorts sortEq = some earlier.compiler :=
  AdaptiveSequential.check_replay earlier.raw earlier.compiler

/-- The local certificate is available as an actual adaptive append
    stage and may be used by the existing append programs. -/
noncomputable def stage (sortEq : DecidableEq J.Obj) :
    AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq :=
  ⟨{root : Root // earlier.visible root},
    {label : Label // RawPrefixRecovery.StableName (whole := whole) earlier.visible label},
    At(earlier.visible), earlier.raw, earlier.compiler⟩

/-- Attach the raw comparison data to an existing adaptive compiler
    certificate. The original compiler result and header are retained. -/
theorem exists_of_compiled (keeps : Root → Prop) {raw : Body (J := J) (At(keeps))}
    (accepted : AdaptiveSequential.Compiled C sorts sortEq raw)
    (sameHeader : accepted.headers = Before(keeps))
    (indexAddress : ∀ {i d}, raw.IndexLaw i d → body.IndexLaw i d)
    (cellAddress : raw.Identity → body.Identity)
    (rawDomain : ∀ op : (Before(keeps)).signature.Operation,
      (Embed(keeps)).domains (raw.arguments ((Before(keeps)).rawOperation op)) =
        body.arguments (header.rawOperation (Operation(keeps) op)))
    (rawIndex : ∀ {i d} (name : raw.IndexLaw i d),
      (Embed(keeps)).equation (raw.index name) = body.index (indexAddress name))
    (rawCell : ∀ name, (Embed(keeps)).cell (raw.identity name) = body.identity (cellAddress name)) :
    ∃ part : Prefix (C := C) header body, part.visible = keeps ∧
      HEq (part.compiler (sortEq := sortEq)) accepted ∧
      HEq (fun (i : J.Obj) (d : Nat) (key : part.raw.IndexLaw i d) => part.indexAddress key)
        (fun (i : J.Obj) (d : Nat) (key : raw.IndexLaw i d) => indexAddress key) ∧ HEq part.cellAddress cellAddress := by
  obtain ⟨checked, source, lowered, scope, guards⟩ := accepted
  change checked = Before(keeps) at sameHeader
  subst checked
  obtain ⟨reading, exactNamed⟩ := BodyReading.reflect (Before(keeps)) sortEq raw lowered
  subst source
  let part : Prefix (C := C) header body :=
    ⟨keeps, raw, reading, scope, guards, indexAddress, cellAddress, rawDomain, rawIndex, rawCell⟩
  exact ⟨part, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

end Prefix

structure DomainAt (op : header.signature.Operation) where
  raw : DeclarativeRaw.Named.Telescope VarLabel header.names (header.signature.head op).inputs
  lowered : Domains.lower header sortEq Assembly.classical (header.inputFit op)
    (body.arguments (header.rawOperation op)) = some raw
  checked : DeclarativeRaw.Named.Telescope.Checked raw

structure IndexAt {i d} (name : body.IndexLaw i d) where
  raw : DeclarativeRaw.Named.Equation VarLabel header.names i d
  lowered : (body.index name).lower header sortEq = some raw
  checked : raw.Checked

structure CellReading (raw : Cell (J := J) whole) where
  checked : (raw.lower header).Checked
  size : (header.signature.head checked.op.val).cube = raw.dimension + 1

abbrev CellAt (name : body.Identity) := CellReading header (body.identity name)

namespace Prefix

variable {header body} (earlier : Prefix (C := C) header body)

set_option hygiene false in
local notation "Small" => Before(earlier.visible)
set_option hygiene false in
local notation "Select" => Expand(earlier.visible)
set_option hygiene false in
local notation "NamesAt" => (At(earlier.visible)).names

private theorem included_names (name : {label : Label // RawPrefixRecovery.StableName (whole := whole) earlier.visible label}) :
    whole.names.lookup name.val = ((NamesAt).lookup name).map Subtype.val :=
  (RawPrefixRecovery.names_include whole earlier.visible name).symm

set_option hygiene false in
local notation "Lookup" => included_names earlier

noncomputable def domainAt (op : (Small).signature.Operation) : DomainAt (sortEq := sortEq) header body (Operation(earlier.visible) op) := by
  let raw := earlier.raw.arguments ((Small).rawOperation op)
  let named := earlier.read.named.arguments op
  let found := earlier.scope.arguments op
  let mapped := HeaderInclusion.namedTelescope header NamesAt Select Subtype.val Lookup named
  have accepts : Domains.lower (Small) sortEq Assembly.classical ((Small).inputFit op) raw = some named :=
    DomainReading.lower (Small) sortEq (earlier.read.arguments op)
  have next := HeaderInclusion.lower_telescope_replay header NamesAt Select Subtype.val Lookup sortEq Assembly.classical
    Assembly.classical_complete ((Small).inputFit op) raw named accepts
  have sameFit : header.inputFit (Operation(earlier.visible) op) = (Small).inputFit op := Subsingleton.elim _ _
  refine ⟨mapped, ?_, ⟨OperationReindex.context header.signature Select found.context, ?_⟩⟩
  · rw [sameFit, ← earlier.rawDomain op]
    exact next
  · exact HeaderInclusion.namedTelescope_reads header NamesAt Select Subtype.val Lookup found.reads

noncomputable def indexAt {i d} (name : earlier.raw.IndexLaw i d) :
    IndexAt (sortEq := sortEq) header body (earlier.indexAddress name) := by
  let read := earlier.read.indices ⟨i,d,name⟩
  let above := HeaderInclusion.replayObservation header NamesAt Select Subtype.val Lookup read
  let checked := earlier.scope.indices ⟨i,d,name⟩
  refine ⟨above.print header, ?_, HeaderInclusion.replayEquation header NamesAt Select Subtype.val Lookup read checked⟩
  rw [← earlier.rawIndex name]
  exact EquationReading.lower header sortEq above


private def cell_retype {left right : Cell (J := J) whole} (same : left = right) (found : CellReading header left) :
    CellReading header right := same ▸ found

private theorem cell_retype_exact {left right : Cell (J := J) whole} (same : left = right) (found : CellReading header left) :
    HeaderInclusion.cellData (right.lower header) (cell_retype same found).checked (cell_retype same found).size =
      HeaderInclusion.cellData (left.lower header) found.checked found.size := by
  cases same
  rfl

noncomputable def cellAt (name : earlier.raw.Identity) : CellAt header body (earlier.cellAddress name) := by
  let native := earlier.raw.identity name
  let found := earlier.scope.cells name
  let lifted := HeaderInclusion.replayCell header NamesAt Select Subtype.val Lookup native found
  have size : (header.signature.head lifted.op.val).cube = ((Embed(earlier.visible)).cell native).dimension + 1 :=
    earlier.guards.2.2.1 name
  exact cell_retype (earlier.rawCell name) ⟨lifted, size⟩

theorem domain_context (op : (Small).signature.Operation) :
    (earlier.domainAt (sortEq := sortEq) op).checked.context =
      OperationReindex.context header.signature Select (earlier.scope.domains.context op) :=
  rfl

theorem index_observation {i d} (name : earlier.raw.IndexLaw i d) :
    HeaderInclusion.observation (earlier.indexAt (sortEq := sortEq) name).checked =
      OperationReindex.equation header.signature Select (HeaderInclusion.observation (earlier.scope.indices ⟨i,d,name⟩)) := by
  exact HeaderInclusion.checked_index_observation header NamesAt Select Subtype.val Lookup sortEq Assembly.classical
    Assembly.classical_complete (earlier.read.indices ⟨i,d,name⟩) (earlier.scope.indices ⟨i,d,name⟩)
    (earlier.indexAt (sortEq := sortEq) name).checked

theorem cell_observation (name : earlier.raw.Identity) :
    HeaderInclusion.cellData ((body.identity (earlier.cellAddress name)).lower header)
        (earlier.cellAt name).checked (earlier.cellAt name).size =
      HeaderInclusion.reindexCell header.signature Select (HeaderInclusion.cellData
        ((earlier.raw.identity name).lower Small) (earlier.scope.cells name) (earlier.guards.2.2.1 name)) := by
  exact cell_retype_exact (earlier.rawCell name) _

end Prefix

section Determinacy

variable {header body}

private theorem domain_unique {op : header.signature.Operation}
    (first next : DomainAt (sortEq := sortEq) header body op) : first = next := by
  rcases first with ⟨raw, lower₁, checked₁⟩
  rcases next with ⟨other, lower₂, checked₂⟩
  have same : raw = other := Option.some.inj (lower₁.symm.trans lower₂)
  subst other
  have unique := Option.some.inj ((DeclarativeRaw.Named.Telescope.check_replay sortEq Assembly.classical
    Assembly.classical_complete checked₁).symm.trans (DeclarativeRaw.Named.Telescope.check_replay sortEq Assembly.classical
      Assembly.classical_complete checked₂))
  cases unique
  rfl

private theorem index_unique {i d} {name : body.IndexLaw i d}
    (first next : IndexAt (sortEq := sortEq) header body name) : first = next := by
  rcases first with ⟨raw, lower₁, checked₁⟩
  rcases next with ⟨other, lower₂, checked₂⟩
  have same : raw = other := Option.some.inj (lower₁.symm.trans lower₂)
  subst other
  have unique := Option.some.inj ((raw.check_replay sortEq Assembly.classical Assembly.classical_complete checked₁).symm.trans
    (raw.check_replay sortEq Assembly.classical Assembly.classical_complete checked₂))
  cases unique
  rfl

include sortEq in
private theorem cell_unique {raw : Cell (J := J) whole} (first next : CellReading header raw) : first = next := by
  rcases first with ⟨checked₁, size₁⟩
  rcases next with ⟨checked₂, size₂⟩
  have unique := Option.some.inj (((raw.lower header).check_replay sortEq Assembly.classical Assembly.classical_complete checked₁).symm.trans
    ((raw.lower header).check_replay sortEq Assembly.classical Assembly.classical_complete checked₂))
  cases unique
  rfl

end Determinacy

section AssemblyAtLimit

variable {I : Type m} (parts : I → Prefix (C := C) header body)

set_option hygiene false in
local notation "Visible(" level ")" => (parts level).visible
set_option hygiene false in
local notation "Small(" level ")" => Before(Visible(level))
set_option hygiene false in
local notation "Op(" level ")" => Operation(Visible(level))

/-- A small limit cover records the actual origins of every external
    constructor choice, raw index law, and raw cell. -/
structure Cover : Prop where
  operation : ∀ op : header.signature.Operation,
    ∃ (level : I) (earlier : (Small(level)).signature.Operation), Op(level) earlier = op
  index : ∀ {i d} (name : body.IndexLaw i d),
    ∃ (level : I) (earlier : (parts level).raw.IndexLaw i d), (parts level).indexAddress earlier = name
  cell : ∀ name : body.Identity,
    ∃ (level : I) (earlier : (parts level).raw.Identity), (parts level).cellAddress earlier = name

/-- At an arbitrary limit it suffices to cover original roots and raw
    law addresses. All external choices at a covered root are retained. -/
theorem Cover.of_roots (roots : ∀ root, ∃ level : I, (parts level).visible root)
    (indices : ∀ {i d} (name : body.IndexLaw i d),
      ∃ (level : I) (earlier : (parts level).raw.IndexLaw i d), (parts level).indexAddress earlier = name)
    (cells : ∀ name : body.Identity,
      ∃ (level : I) (earlier : (parts level).raw.Identity), (parts level).cellAddress earlier = name) :
    Cover header body parts := by
  refine ⟨?_, indices, cells⟩
  rintro ⟨root, choice⟩
  obtain ⟨level, appears⟩ := roots root
  exact ⟨level, ⟨⟨root, appears⟩, choice⟩, rfl⟩

variable {header body parts} (covers : Cover header body parts)

private noncomputable def operationOrigin (op : header.signature.Operation) :
    Σ level : I, { selected : (Small(level)).signature.Operation // Op(level) selected = op } :=
  let witness := covers.operation op
  ⟨Classical.choose witness, Classical.choose (Classical.choose_spec witness),
    Classical.choose_spec (Classical.choose_spec witness)⟩

private noncomputable def indexOrigin {i d} (name : body.IndexLaw i d) :
    Σ level : I, { selected : (parts level).raw.IndexLaw i d // (parts level).indexAddress selected = name } :=
  let witness := covers.index name
  ⟨Classical.choose witness, Classical.choose (Classical.choose_spec witness),
    Classical.choose_spec (Classical.choose_spec witness)⟩

private noncomputable def cellOrigin (name : body.Identity) :
    Σ level : I, { selected : (parts level).raw.Identity // (parts level).cellAddress selected = name } :=
  let witness := covers.cell name
  ⟨Classical.choose witness, Classical.choose (Classical.choose_spec witness),
    Classical.choose_spec (Classical.choose_spec witness)⟩

private noncomputable def domain (op : header.signature.Operation) : DomainAt (sortEq := sortEq) header body op :=
  let found := operationOrigin covers op
  found.2.property ▸ (parts found.1).domainAt found.2.val

private noncomputable def index {i d} (name : body.IndexLaw i d) : IndexAt (sortEq := sortEq) header body name :=
  let found := indexOrigin covers name
  found.2.property ▸ (parts found.1).indexAt found.2.val

private noncomputable def cell (name : body.Identity) : CellAt header body name :=
  let found := cellOrigin covers name
  found.2.property ▸ (parts found.1).cellAt found.2.val

/-- The literal prospective limit source replays through the real
    named lowering and scope passes, using the actual covered clauses. -/
noncomputable def named : DeclarativeRaw.Named.Source VarLabel header.names where
  arguments op := (domain (sortEq := sortEq) covers op).raw
  IndexLaw := body.IndexLaw
  index name := (index (sortEq := sortEq) covers name).raw
  Identity := body.Identity
  dimension name := (body.identity name).dimension
  identity name := (body.identity name).lower header

theorem lowered_exact :
    body.lower header sortEq Assembly.classical = some (named (sortEq := sortEq) covers) :=
  body.lower_replay header sortEq Assembly.classical Assembly.classical_complete _ _
    (fun op => (domain (sortEq := sortEq) covers op).lowered)
    (fun a => (index (sortEq := sortEq) covers a.2.2).lowered)

noncomputable def scope : (named (sortEq := sortEq) covers).Scoped where
  arguments op := (domain (sortEq := sortEq) covers op).checked
  indices a := (index (sortEq := sortEq) covers a.2.2).checked
  cells name := (cell covers name).checked

theorem scope_exact :
    (named (sortEq := sortEq) covers).scope sortEq Assembly.classical = some (scope covers) :=
  (named (sortEq := sortEq) covers).scope_replay sortEq Assembly.classical Assembly.classical_complete (scope covers)

set_option hygiene false in
local notation "BigScope" => scope (sortEq := sortEq) covers

/-- All local readings agree in the checked limit even when the cover
    chooses different witnesses for overlapping clauses. -/
theorem context_at (level : I) (op : (Small(level)).signature.Operation) :
    (BigScope).domains.context (Op(level) op) =
      OperationReindex.context header.signature (Expand(Visible(level))) ((parts level).scope.domains.context op) := by
  change (domain (sortEq := sortEq) covers (Op(level) op)).checked.context = _
  have same := domain_unique (domain (sortEq := sortEq) covers (Op(level) op)) ((parts level).domainAt (sortEq := sortEq) op)
  exact (congrArg (fun entry => entry.checked.context) same).trans ((parts level).domain_context op)

theorem index_at (level : I) {i d} (name : (parts level).raw.IndexLaw i d) :
    HeaderInclusion.observation ((BigScope).indices ⟨i,d,(parts level).indexAddress name⟩) =
      OperationReindex.equation header.signature (Expand(Visible(level)))
        (HeaderInclusion.observation ((parts level).scope.indices ⟨i,d,name⟩)) := by
  change HeaderInclusion.observation (index (sortEq := sortEq) covers ((parts level).indexAddress name)).checked = _
  have same := index_unique (index (sortEq := sortEq) covers ((parts level).indexAddress name))
    ((parts level).indexAt (sortEq := sortEq) name)
  exact (congrArg (fun entry => HeaderInclusion.observation entry.checked) same).trans ((parts level).index_observation name)

include sortEq in
theorem cell_at (level : I) (name : (parts level).raw.Identity) :
    let address := (parts level).cellAddress name
    HeaderInclusion.cellData ((body.identity address).lower header) (cell covers address).checked (cell covers address).size =
      HeaderInclusion.reindexCell header.signature (Expand(Visible(level)))
        (HeaderInclusion.cellData (((parts level).raw.identity name).lower (Small(level))) ((parts level).scope.cells name)
          ((parts level).guards.2.2.1 name)) := by
  intro address
  have same := cell_unique (sortEq := sortEq) (cell covers address) ((parts level).cellAt name)
  exact (congrArg (fun entry : CellAt header body address =>
      HeaderInclusion.cellData ((body.identity address).lower header) entry.checked entry.size) same).trans
    ((parts level).cell_observation name)

include sortEq in
/-- Guard proofs at the covered operations and law addresses transfer
    through the exact included contexts. The prospective whole scope
    can use any covering origin independently for each clause. -/
theorem adaptive_conditions : AdaptiveGuards.Scoped.Conditions (BigScope).directShape C := by
  refine ⟨?_, ?_, fun name => (cell covers name).size, ?_⟩
  · intro op
    obtain ⟨level, earlier, rfl⟩ := covers.operation op
    let part := parts level
    have aligned := context_at (sortEq := sortEq) covers level
    let oldContext := part.scope.domains.context earlier
    have proof := AdaptiveGuards.prefixes_reindex header.signature (Expand(Visible(level))) part.scope.domains
      (BigScope).domains aligned oldContext (part.guards.1 earlier)
    exact Eq.mpr (congrArg (fun context : Context header.signature (header.signature.head (Op(level) earlier)).inputs =>
      PrefixReads (C := C) (BigScope).domains context) (aligned earlier)) proof
  · rintro ⟨i,d,name⟩
    obtain ⟨level, earlier, rfl⟩ := covers.index name
    let part := parts level
    let law := HeaderInclusion.observation (part.scope.indices ⟨i,d,earlier⟩)
    let licensed (sentence : Signature.Equation header.signature i d) :=
      sentence.result.Licensed (BigScope).domains C (Writer ((BigScope).domains.context sentence.op))
    have noticed : law.result.Licensed part.scope.domains C (Writer (part.scope.domains.context law.op)) :=
      part.guards.2.1 ⟨i,d,earlier⟩
    have proof := AdaptiveGuards.equation_reindex header.signature (Expand(Visible(level))) part.scope.domains
      (BigScope).domains (context_at (sortEq := sortEq) covers level) law noticed
    exact Eq.mpr (congrArg licensed (index_at (sortEq := sortEq) covers level earlier)) proof
  · rintro ⟨name, side⟩
    obtain ⟨level, earlier, rfl⟩ := covers.cell name
    let part := parts level
    let data := HeaderInclusion.cellData ((part.raw.identity earlier).lower (Small(level))) (part.scope.cells earlier)
      (part.guards.2.2.1 earlier)
    let law := data.2.2.equation side
    let licensed (written : HeaderInclusion.CellData header.signature) :=
      ((written.2.2).endpoint side).Licensed (BigScope).domains C (Writer ((BigScope).domains.context written.2.1))
    have noticed : law.result.Licensed part.scope.domains C (Writer (part.scope.domains.context law.op)) :=
      part.guards.2.2.2 (earlier, side)
    have proof := AdaptiveGuards.equation_reindex header.signature (Expand(Visible(level))) part.scope.domains
      (BigScope).domains (context_at (sortEq := sortEq) covers level) law noticed
    exact Eq.mpr (congrArg licensed (cell_at (sortEq := sortEq) covers level earlier)) proof

/-- Global acceptance is assembled from actual adaptive acceptances
    at the covered smaller sources, before any whole certificate exists. -/
noncomputable def compile : AdaptiveSequential.Compiled C sorts sortEq body :=
  ⟨header, named (sortEq := sortEq) covers, lowered_exact covers, scope covers, adaptive_conditions covers⟩

theorem compiler_exact :
    AdaptiveSequential.check body C sorts sortEq = some (compile (sortEq := sortEq) covers) :=
  AdaptiveSequential.check_replay body (compile covers)

/-- Any two small covers of the same prospective source give the
    identical compiled limit. -/
theorem compiler_independent {K : Type m} {others : K → Prefix (C := C) header body} (extra : Cover header body others) :
    compile (sortEq := sortEq) covers = compile (sortEq := sortEq) extra :=
  Option.some.inj ((compiler_exact (sortEq := sortEq) covers).symm.trans (compiler_exact (sortEq := sortEq) extra))

/-- A prospective limit is an actual input stage for later adaptive
    append operations after its independently written body is checked. -/
noncomputable def stage : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq :=
  ⟨Root, Label, whole, body, compile covers⟩

theorem stage_replays : AdaptiveSequential.check (stage (sortEq := sortEq) covers).body C sorts sortEq =
    some (stage (sortEq := sortEq) covers).compiled :=
  compiler_exact covers

theorem compiled_domain (level : I) (op : (Small(level)).signature.Operation) :
    (stage (sortEq := sortEq) covers).written.domains.context (Op(level) op) =
      OperationReindex.context header.signature (Expand(Visible(level))) (((parts level).stage sortEq).written.domains.context op) :=
  context_at (sortEq := sortEq) covers level op

theorem compiled_index (level : I) {i d} (name : (parts level).raw.IndexLaw i d) :
    (stage (sortEq := sortEq) covers).written.indexEquation ((parts level).indexAddress name) =
      OperationReindex.equation header.signature (Expand(Visible(level))) (((parts level).stage sortEq).written.indexEquation name) :=
  index_at (sortEq := sortEq) covers level name

theorem compiled_cell (level : I) (name : (parts level).raw.Identity) :
    RawPrefixRecovery.Models.cellValue (stage (sortEq := sortEq) covers).written ((parts level).cellAddress name) =
      HeaderInclusion.reindexCell header.signature (Expand(Visible(level)))
        (RawPrefixRecovery.Models.cellValue ((parts level).stage sortEq).written name) :=
  cell_at (sortEq := sortEq) covers level name

end AssemblyAtLimit

end PrefixLimits

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent
