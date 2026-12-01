import CubicalSignatureAdaptiveWellFoundedSchedule

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.RawPrefixRecovery

open Signature
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open PointwiseCompiler (BodyReading DomainReading EquationReading)
open GeneratedPrefixes (Address)
open AppendConstruction
open AdaptiveGuards (PrefixReads Writer)

universe m

namespace ScopedDependencyAssembly

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {whole : Table SortLabel VarLabel Token Root Label}
  (header : Table.Checked sorts whole) (body : Body (J := J) whole)

/-- An independently scoped source, with its cell dimensions. Guard
    entailment and adaptive acceptance are separate. -/
structure ScopedRaw where
  reads : BodyReading header body
  scope : reads.named.Scoped
  dimensions : ∀ name : body.Identity, (header.signature.head (scope.cells name).op.val).cube =
    (body.identity name).dimension + 1

/-- The starting data are precisely the results of the actual raw
    lowering and named scope check, with the original cell sizes. -/
theorem scoped_raw_iff (sortEq : DecidableEq J.Obj) :
    Nonempty (ScopedRaw header body) ↔
      ∃ named : DeclarativeRaw.Named.Source VarLabel header.names,
        body.lower header sortEq Assembly.classical = some named ∧
        ∃ scopedResult : named.Scoped, named.scope sortEq Assembly.classical = some scopedResult ∧
          ∀ name : named.Identity, (header.signature.head (scopedResult.cells name).op.val).cube = named.dimension name + 1 := by
  constructor
  · rintro ⟨result⟩
    refine ⟨result.reads.named, BodyReading.lower header sortEq body result.reads, result.scope, ?_, result.dimensions⟩
    exact (result.reads.named).scope_replay sortEq Assembly.classical Assembly.classical_complete result.scope
  · rintro ⟨named, lowered, scope, _, dimensions⟩
    obtain ⟨reads, compared⟩ := BodyReading.reflect header sortEq body lowered
    subst named
    exact ⟨⟨reads, scope, dimensions⟩⟩

/-- Resolved raw dependency uses the checked header and original
    clauses. The header determines all actual external choices. -/
inductive Needs : Address body → Address body → Prop where
  | domain (op : header.signature.Operation) {root : Root}
      (used : DependencyProvenance.domains root (body.arguments (header.rawOperation op))) :
      Needs (.root root) (.root op.1)
  | index {i d} (name : body.IndexLaw i d) {root : Root}
      (used : DependencyProvenance.rawEquation root (body.index name)) :
      Needs (.root root) (.index name)
  | cell (name : body.Identity) (side : Bool) {root : Root}
      (used : DependencyProvenance.rawCellEndpoint root (body.identity name) side) :
      Needs (.root root) (.cell name)

abbrev Strict := Relation.TransGen (Needs header body)

structure Selection where
  keeps : Address body → Prop
  closed : ∀ {lower upper}, Needs header body lower upper → keeps upper → keeps lower

namespace Selection

variable {header body}

def visible (part : Selection header body) (root : Root) : Prop := part.keeps (.root root)

abbrev Indices (part : Selection header body) (i : J.Obj) (d : Nat) :=
  {name : body.IndexLaw i d // part.keeps (.index name)}

abbrev Cells (part : Selection header body) := {name : body.Identity // part.keeps (.cell name)}

def after (header : Table.Checked sorts whole) (body : Body (J := J) whole) (address : Address body) :
    Selection header body where
  keeps child := child = address ∨ Strict header body child address
  closed edge supported := by
    rcases supported with rfl | path
    · exact .inr (.single edge)
    · exact .inr ((Relation.TransGen.single edge).trans path)

def before (header : Table.Checked sorts whole) (body : Body (J := J) whole) (address : Address body) :
    Selection header body where
  keeps child := Strict header body child address
  closed edge path := (Relation.TransGen.single edge).trans path

theorem after_contains (address : Address body) : (after header body address).keeps address := .inl rfl

theorem inherited {smaller larger : Selection header body} (widen : ∀ address, smaller.keeps address → larger.keeps address)
    (root : {name : Root // smaller.visible name}) : larger.visible root.val := widen (.root root.val) root.property

theorem after_contained {part : Selection header body} {address : Address body} (retained : part.keeps address) :
    ∀ needed, (after header body address).keeps needed → part.keeps needed := by
  intro needed contains
  rcases contains with rfl | path
  · exact retained
  · induction path with
    | single edge => exact part.closed edge retained
    | tail first edge ih => exact ih (part.closed edge retained)

end Selection

variable {header body} (source : ScopedRaw header body) (part : Selection header body)

set_option hygiene false in
local notation "At(" p ")" => table whole (p).visible
set_option hygiene false in
local notation "Before(" p ")" => checkedHeader whole (p).visible header
set_option hygiene false in
local notation "Expand(" p ")" => (fun name : {root : Root // (p).visible root} => name.val)
set_option hygiene false in
local notation "Embed(" p ")" => inclusion whole (p).visible
set_option hygiene false in
local notation "Operation(" p ")" => OperationReindex.operation header.signature (Expand(p))

private theorem print_fit {arity layout} (localHeader : Table.Checked sorts (At(part)))
    {prior next : Layout.Fits J layout arity} (same : prior = next)
    {raw : Domains (J := J) (At(part)) layout} (read : DomainReading J (At(part)) prior raw) :
    DomainReading.print localHeader (cast (congrArg (fun fit => DomainReading J (At(part)) fit raw) same) read) =
      DomainReading.print localHeader read := by
  cases same
  rfl

include sortEq in
private theorem recover_domain (op : (Before(part)).signature.Operation) :
    ∃ chosen : DomainAt whole part.visible (Before(part)) op,
      (Embed(part)).domains chosen.body = body.arguments (header.rawOperation (Operation(part) op)) ∧
      OperationReindex.context header.signature (Expand(part)) chosen.context =
        source.scope.domains.context (Operation(part) op) := by
  let actual := Operation(part) op
  let raw := body.arguments (header.rawOperation actual)
  let lowered := DomainReading.lower header sortEq (source.reads.arguments actual)
  have closure : ∀ root, DependencyProvenance.domains root raw → part.visible root :=
    fun _ found => part.closed (.domain actual found) op.1.property
  obtain ⟨earlier, _⟩ := recover_checked_domain whole part.visible header sortEq (header.inputFit actual)
    raw lowered (source.scope.arguments actual).reads closure
  have sameFit : header.inputFit actual = (Before(part)).inputFit op := Subsingleton.elim _ _
  let reading : DomainReading J (At(part)) ((Before(part)).inputFit op) earlier.body :=
    cast (congrArg (fun fit => DomainReading J (At(part)) fit earlier.body) sameFit) earlier.reading
  have printed : DomainReading.print (Before(part)) reading = DomainReading.print (Before(part)) earlier.reading :=
    print_fit part (Before(part)) sameFit earlier.reading
  exact ⟨⟨earlier.body, reading, earlier.context, printed.symm ▸ earlier.checked⟩, earlier.exactBody, earlier.exactContext⟩

include sortEq in
private theorem recover_index {i d} (name : part.Indices i d) :
    ∃ chosen : IndexAtAddress whole part.visible (Before(part)) i d,
      (Embed(part)).equation chosen.body = body.index name.val ∧
      OperationReindex.equation header.signature (Expand(part)) (HeaderInclusion.observation chosen.checked) =
        HeaderInclusion.observation (source.scope.indices ⟨i,d,name.val⟩) := by
  obtain ⟨prior, exact, read, accepted, _, _, typed⟩ :=
    recover_checked_index whole part.visible header sortEq (body.index name.val)
      (EquationReading.lower header sortEq (source.reads.indices ⟨i,d,name.val⟩))
      (source.scope.indices ⟨i,d,name.val⟩) (fun _ found => part.closed (.index name.val found) name.property)
  exact ⟨⟨prior, read, accepted⟩, exact, typed⟩

include sortEq in
private theorem recover_cell (name : part.Cells) :
    ∃ chosen : CellAtAddress whole part.visible (Before(part)),
      (Embed(part)).cell chosen.body = body.identity name.val ∧
      HeaderInclusion.reindexCell header.signature (Expand(part))
        (HeaderInclusion.cellData (chosen.body.lower (Before(part))) chosen.checked chosen.size) =
      HeaderInclusion.cellData ((body.identity name.val).lower header) (source.scope.cells name.val) (source.dimensions name.val) := by
  obtain ⟨prior, exact, accepted, _, size, typed⟩ :=
    recover_checked_cell whole part.visible header sortEq (body.identity name.val)
      (source.scope.cells name.val) (source.dimensions name.val)
      (fun _ side found => part.closed (.cell name.val side found) name.property)
  exact ⟨⟨prior, accepted, size⟩, exact, typed⟩

noncomputable def domains (op : (Before(part)).signature.Operation) :
    DomainAt whole part.visible (Before(part)) op :=
  Classical.choose (recover_domain (sortEq := sortEq) source part op)

noncomputable def indices {i d} (name : part.Indices i d) : IndexAtAddress whole part.visible (Before(part)) i d :=
  Classical.choose (recover_index (sortEq := sortEq) source part name)

noncomputable def cells (name : part.Cells) : CellAtAddress whole part.visible (Before(part)) :=
  Classical.choose (recover_cell (sortEq := sortEq) source part name)

/-- Independently reconstruct the actual prefix before its guard
    acceptance. All three clause families use original raw addresses. -/
noncomputable def scopedSource (sortEq : DecidableEq J.Obj) : ScopedSource whole part.visible (Before(part)) sortEq :=
  assemble whole part.visible (Before(part)) sortEq (domains (sortEq := sortEq) source part)
    part.Indices part.Cells (indices (sortEq := sortEq) source part) (cells (sortEq := sortEq) source part)

set_option hygiene false in
local notation "Scope(" p ")" => scopedSource source p sortEq
set_option hygiene false in
local notation "Named(" p ")" => (Scope(p)).checked

private theorem cast_actual {A : Type _} (Family : A → Type _) (values : ∀ input, Family input)
    {first next : A} (moves : first = next) : cast (congrArg Family moves) (values first) = values next := by
  cases moves
  rfl

theorem scoped_raw_domain (op : (Before(part)).signature.Operation) :
    (Embed(part)).domains ((Scope(part)).raw.arguments ((Before(part)).rawOperation op)) =
      body.arguments (header.rawOperation (Operation(part) op)) := by
  have shape : (Scope(part)).raw.arguments ((Before(part)).rawOperation op) = (domains (sortEq := sortEq) source part op).body :=
    cast_actual (fun choice => Domains (J := J) (At(part)) ((At(part)).rawLayout ((Before(part)).rawOperation choice)))
      (fun choice => (domains (sortEq := sortEq) source part choice).body) ((Before(part)).typed_raw_inverse op)
  exact (congrArg (Embed(part)).domains shape).trans (Classical.choose_spec (recover_domain (sortEq := sortEq) source part op)).1

theorem scoped_raw_index {i d} (name : part.Indices i d) :
    (Embed(part)).equation ((Scope(part)).raw.index name) = body.index name.val :=
  (Classical.choose_spec (recover_index (sortEq := sortEq) source part name)).1

theorem scoped_raw_cell (name : part.Cells) :
    (Embed(part)).cell ((Scope(part)).raw.identity name) = body.identity name.val :=
  (Classical.choose_spec (recover_cell (sortEq := sortEq) source part name)).1

theorem domain_exact (op : (Before(part)).signature.Operation) :
    OperationReindex.context header.signature (Expand(part)) ((Named(part)).domains.context op) =
      source.scope.domains.context (Operation(part) op) :=
  (Classical.choose_spec (recover_domain (sortEq := sortEq) source part op)).2

theorem index_exact {i d} (name : part.Indices i d) :
    OperationReindex.equation header.signature (Expand(part)) (HeaderInclusion.observation ((Named(part)).indices ⟨i,d,name⟩)) =
      HeaderInclusion.observation (source.scope.indices ⟨i,d,name.val⟩) :=
  (Classical.choose_spec (recover_index (sortEq := sortEq) source part name)).2

noncomputable def selectedCell (sortEq : DecidableEq J.Obj) (name : part.Cells) : HeaderInclusion.CellData (Before(part)).signature :=
  HeaderInclusion.cellData (((scopedSource source part sortEq).raw.identity name).lower (Before(part)))
    ((scopedSource source part sortEq).checked.cells name) ((scopedSource source part sortEq).size name)

theorem cell_exact (name : part.Cells) :
    HeaderInclusion.reindexCell header.signature (Expand(part)) (selectedCell source part sortEq name) =
      HeaderInclusion.cellData ((body.identity name.val).lower header) (source.scope.cells name.val) (source.dimensions name.val) :=
  (Classical.choose_spec (recover_cell (sortEq := sortEq) source part name)).2

section Inclusions

variable {smaller larger : Selection header body}
  (inclusion : ∀ address, smaller.keeps address → larger.keeps address)

def liftRoot (root : {name : Root // smaller.visible name}) : {name : Root // larger.visible name} :=
  ⟨root.val, Selection.inherited inclusion root⟩

def liftIndex {i d} (name : smaller.Indices i d) : larger.Indices i d :=
  ⟨name.val, inclusion (.index name.val) name.property⟩

def liftCell (name : smaller.Cells) : larger.Cells :=
  ⟨name.val, inclusion (.cell name.val) name.property⟩

set_option hygiene false in
local notation "Lift" => liftRoot inclusion

include C in
theorem domain_overlap (op : (Before(smaller)).signature.Operation) :
    ((Named(larger)).domains.context (OperationReindex.operation (Before(larger)).signature Lift op)) =
      OperationReindex.context (Before(larger)).signature Lift ((Named(smaller)).domains.context op) := by
  apply NestedTyping.context_inj (C := C) header.signature (Expand(larger)) (fun eq => Subtype.ext eq)
  erw [OperationReindex.context_compose]
  exact (domain_exact source larger (OperationReindex.operation (Before(larger)).signature Lift op)).trans (domain_exact source smaller op).symm

include C in
theorem index_overlap {i d} (name : smaller.Indices i d) :
    HeaderInclusion.observation ((Named(larger)).indices ⟨i,d,liftIndex inclusion name⟩) =
      OperationReindex.equation (Before(larger)).signature Lift (HeaderInclusion.observation ((Named(smaller)).indices ⟨i,d,name⟩)) := by
  apply NestedTyping.equation_inj (C := C) header.signature (Expand(larger)) (fun eq => Subtype.ext eq)
  erw [OperationReindex.equation_compose]
  exact (index_exact source larger (liftIndex inclusion name)).trans (index_exact source smaller name).symm

include C in
theorem cell_overlap (name : smaller.Cells) :
    selectedCell source larger sortEq (liftCell inclusion name) =
      HeaderInclusion.reindexCell (Before(larger)).signature Lift (selectedCell source smaller sortEq name) := by
  apply NestedTyping.cell_inj (C := C) header.signature (Expand(larger)) (fun eq => Subtype.ext eq)
  erw [NestedTyping.cell_compose]
  exact (cell_exact source larger (liftCell inclusion name)).trans (cell_exact source smaller name).symm

end Inclusions

/-- The adaptive obligation for just one retained address in a
    generated source. The arguments of a root range over its actual
    external choices. A cell carries two distinct signed checks. -/
def Obligation (C : DiagramChain.{m,m,m,m} S J) (sortEq : DecidableEq J.Obj) :
    (address : Address body) → part.keeps address → Prop
  | .root root, _ =>
    ∀ op : (Before(part)).signature.Operation, op.1.val = root →
      PrefixReads (C := C) (Named(part)).domains ((Named(part)).domains.context op)
  | .index (i := i) (d := d) name, retained =>
    let law := HeaderInclusion.observation ((Named(part)).indices ⟨i,d,⟨name,retained⟩⟩)
    law.result.Licensed (Named(part)).domains C (Writer ((Named(part)).domains.context law.op))
  | .cell name, retained =>
    let data := selectedCell source part sortEq ⟨name,retained⟩
    ∀ side, (data.2.2.endpoint side).Licensed (Named(part)).domains C (Writer ((Named(part)).domains.context data.2.1))

/-- All adaptive checks of a reconstructed scope are equivalent to
    the corresponding individual declaration obligations. -/
theorem conditions_iff (C : DiagramChain.{m,m,m,m} S J) (sortEq : DecidableEq J.Obj) :
    AdaptiveGuards.Scoped.Conditions (Named(part)).directShape C ↔
      ∀ address (retained : part.keeps address), Obligation source part C sortEq address retained := by
  constructor
  · intro guards address retained
    cases address with
    | root _ => exact fun op _ => guards.1 op
    | index name => exact guards.2.1 ⟨_,_,⟨name,retained⟩⟩
    | cell name => exact fun side => guards.2.2.2 (⟨name,retained⟩,side)
  · intro supplied
    refine ⟨?_, ?_, (Scope(part)).size, ?_⟩
    · intro op
      exact supplied (.root op.1.val) op.1.property op rfl
    · rintro ⟨i,d,name⟩
      exact supplied (.index name.val) name.property
    · rintro ⟨name,side⟩
      exact supplied (.cell name.val) name.property side

section Widening

variable {smaller larger : Selection header body}
  (includes : ∀ address, smaller.keeps address → larger.keeps address)

set_option hygiene false in
local notation "Lift" => liftRoot includes

include sortEq in
set_option maxHeartbeats 2000000 in
theorem obligation_widen {address : Address body} (retained : smaller.keeps address)
    (checked : Obligation source smaller C sortEq address retained) :
    Obligation source larger C sortEq address (includes address retained) := by
  cases address with
  | root root =>
    intro op sameRoot
    let earlier : (Before(smaller)).signature.Operation :=
      ⟨⟨op.1.val, sameRoot.symm ▸ retained⟩, op.2⟩
    let translated := OperationReindex.operation (Before(larger)).signature Lift earlier
    have shape : translated = op := by
      rcases op with ⟨⟨label, term⟩, choice⟩
      rfl
    have license := AdaptiveGuards.prefixes_reindex (Before(larger)).signature Lift (Named(smaller)).domains
      (Named(larger)).domains (domain_overlap (C := C) source includes) ((Named(smaller)).domains.context earlier)
      (checked earlier sameRoot)
    let checks (context : Context (Before(larger)).signature ((Before(larger)).signature.head translated).inputs) :=
      PrefixReads (C := C) (Named(larger)).domains context
    exact Eq.mp (congrArg (fun op => PrefixReads (C := C) (Named(larger)).domains ((Named(larger)).domains.context op)) shape)
      (Eq.mpr (congrArg checks (domain_overlap (C := C) source includes earlier)) license)
  | @index i d name =>
    let original : smaller.Indices i d := ⟨name,retained⟩
    let law := HeaderInclusion.observation ((Named(smaller)).indices ⟨i,d,original⟩)
    let licensed (observed : Signature.Equation (Before(larger)).signature i d) :=
      observed.result.Licensed (Named(larger)).domains C (Writer ((Named(larger)).domains.context observed.op))
    have moved := AdaptiveGuards.equation_reindex (Before(larger)).signature Lift (Named(smaller)).domains
      (Named(larger)).domains (domain_overlap (C := C) source includes) law checked
    exact Eq.mpr (congrArg licensed (index_overlap (C := C) source includes original)) moved
  | cell name =>
    intro side
    let original : smaller.Cells := ⟨name,retained⟩
    let data := selectedCell source smaller sortEq original
    let law := data.2.2.equation side
    let licensed (observed : HeaderInclusion.CellData (Before(larger)).signature) :=
      (observed.2.2.endpoint side).Licensed (Named(larger)).domains C (Writer ((Named(larger)).domains.context observed.2.1))
    have moved := AdaptiveGuards.equation_reindex (Before(larger)).signature Lift (Named(smaller)).domains
      (Named(larger)).domains (domain_overlap (C := C) source includes) law (checked side)
    exact Eq.mpr (congrArg licensed (cell_overlap (C := C) source includes original)) moved

end Widening

section WellFounded

set_option hygiene false in
local notation "Early(" address ")" => Selection.before header body address
set_option hygiene false in
local notation "Late(" address ")" => Selection.after header body address
set_option hygiene false in
local notation "Guarded(" part ")" => AdaptiveGuards.Scoped.Conditions (Named(part)).directShape C
set_option hygiene false in
local notation "Compiled(" part ")" => AdaptiveSequential.Compiled C sorts sortEq (Scope(part)).raw

/-- The independently reconstructed source becomes a real adaptive
    compiler result once its local obligations hold. -/
noncomputable def accept (C : DiagramChain.{m,m,m,m} S J) (sortEq : DecidableEq J.Obj)
    (guards : Guarded(part)) : Compiled(part) :=
  ⟨Before(part), (Scope(part)).named, (Scope(part)).lowered, (Scope(part)).checked, guards⟩

theorem replays (guards : Guarded(part)) :
    AdaptiveSequential.check (Scope(part)).raw C sorts sortEq = some (accept source part C sortEq guards) :=
  AdaptiveSequential.check_replay (Scope(part)).raw _

theorem earlier_closed {earlier later : Address body} (depends : Strict header body earlier later) :
    ∀ key, (Late(earlier)).keeps key → (Early(later)).keeps key := by
  intro key contained
  rcases contained with rfl | already
  · exact depends
  · exact Relation.TransGen.trans already depends

/-- A fresh declaration supplies only its own guards in its actual
    principal prefix. Its proper dependency prefix can already be used. -/
def Fresh (C : DiagramChain.{m,m,m,m} S J) (sortEq : DecidableEq J.Obj) (address : Address body) : Prop :=
  Obligation source (Late(address)) C sortEq address (.inl rfl)

/-- The only local premise needed by the recursion is the fresh guard
    rule over the compiled proper dependencies. The raw bodies and their
    scopes are already determined by the independently scoped source. -/
abbrev FreshRule (C : DiagramChain.{m,m,m,m} S J) (sortEq : DecidableEq J.Obj) :=
  ∀ address, Compiled(Early(address)) → Fresh source C sortEq address

private theorem earlier_from (address : Address body)
    (previous : ∀ key, Strict header body key address → Guarded(Late(key))) : Guarded(Early(address)) := by
  apply (conditions_iff source (Early(address)) C sortEq).mpr
  intro key before
  have fresh := (conditions_iff source (Late(key)) C sortEq).mp (previous key before) key (.inl rfl)
  exact obligation_widen source (earlier_closed before) (.inl rfl) fresh

theorem after_conditions (descends : WellFounded (Needs header body)) (each : FreshRule source C sortEq)
    (address : Address body) : Guarded(Late(address)) := by
  apply (WellFounded.transGen descends).induction address
  intro address previous
  apply (conditions_iff source (Late(address)) C sortEq).mpr
  intro key retained
  rcases retained with rfl | before
  · exact each key (accept source (Early(key)) C sortEq (earlier_from source key previous))
  · have guards := (conditions_iff source (Late(key)) C sortEq).mp (previous key before) key (.inl rfl)
    have included : ∀ name, (Late(key)).keeps name → (Late(address)).keeps name :=
      Selection.after_contained (.inr before)
    exact obligation_widen source (C := C) included (.inl rfl) guards

theorem before_conditions (descends : WellFounded (Needs header body)) (each : FreshRule source C sortEq)
    (address : Address body) : Guarded(Early(address)) :=
  earlier_from source address (fun key _ => after_conditions source descends each key)

noncomputable def afterCompiler (descends : WellFounded (Needs header body)) (each : FreshRule source C sortEq)
    (address : Address body) : Compiled(Late(address)) :=
  accept source (Late(address)) C sortEq (after_conditions source descends each address)

noncomputable def beforeCompiler (descends : WellFounded (Needs header body)) (each : FreshRule source C sortEq)
    (address : Address body) : Compiled(Early(address)) :=
  accept source (Early(address)) C sortEq (before_conditions source descends each address)

theorem after_replays (descends : WellFounded (Needs header body)) (each : FreshRule source C sortEq) (address : Address body) :
    AdaptiveSequential.check (Scope(Late(address))).raw C sorts sortEq = some (afterCompiler source descends each address) :=
  replays source (Late(address)) (after_conditions source descends each address)

theorem before_replays (descends : WellFounded (Needs header body)) (each : FreshRule source C sortEq) (address : Address body) :
    AdaptiveSequential.check (Scope(Early(address))).raw C sorts sortEq = some (beforeCompiler source descends each address) :=
  replays source (Early(address)) (before_conditions source descends each address)

end WellFounded

section WholeLimit

open AdaptiveSequential.WellFoundedSchedule (Source RawLink Limit Past Schedule)

set_option hygiene false in
local notation "Late(" address ")" => Selection.after header body address

/-- The extra terminal point assembles all actually compiled principal
    prefixes. All other points follow the strict raw dependency order. -/
def stageOrder (header : Table.Checked sorts whole) (body : Body (J := J) whole) : Option (Address body) → Option (Address body) → Prop
  | some earlier, some later => Strict header body earlier later
  | some _, none => True
  | none, _ => False

theorem stageOrder_wf (header : Table.Checked sorts whole) (body : Body (J := J) whole) (descends : WellFounded (Needs header body)) : WellFounded (stageOrder header body) := by
  have below : ∀ address, Acc (stageOrder header body) (some address) := by
    intro address
    apply (WellFounded.transGen descends).induction address
    intro address previous
    constructor
    intro pred decreases
    cases pred with
    | none => exact False.elim decreases
    | some pred => exact previous pred decreases
  constructor
  intro endpoint
  cases endpoint with
  | some address => exact below address
  | none =>
    constructor
    intro pred decreases
    cases pred with
    | none => exact False.elim decreases
    | some pred => exact below pred

/-- The sources for the entire schedule are written before any guard
    certification. The terminal entry is the original whole body. -/
noncomputable def stageSources (sortEq : DecidableEq J.Obj) : Option (Address body) → Source J SortLabel VarLabel Token
  | none => ⟨Root, Label, whole, body⟩
  | some address => ⟨{root : Root // (Late(address)).visible root},
      {name : Label // StableName (whole := whole) (Late(address)).visible name},
      At(Late(address)), (Scope(Late(address))).raw⟩

noncomputable def rawLink (sortEq : DecidableEq J.Obj) (address : Address body) :
    RawLink (target := stageSources source sortEq none) header (stageSources source sortEq (some address)) where
  visible := (Late(address)).visible
  raw := (Scope(Late(address))).raw
  source_exact := rfl
  indexAddress name := name.val
  cellAddress name := name.val
  rawDomain := scoped_raw_domain source (Late(address))
  rawIndex := scoped_raw_index source (Late(address))
  rawCell := scoped_raw_cell source (Late(address))

/-- The terminal adaptive limit consumes the actual predecessor
    results of the general well-founded scheduler. Each address is
    covered by its own principal scope. -/
noncomputable def terminal (past : Past (stageOrder header body) (stageSources source sortEq) none C sorts sortEq) :
    Limit (stageOrder header body) (stageSources source sortEq) past := by
  refine Limit.of_raw_links header (fun address => ⟨some address, True.intro⟩)
    (rawLink source sortEq) ?_ ?_ ?_
  · intro root
    exact ⟨.root root, .inl rfl⟩
  · intro i d name
    exact ⟨.index name, ⟨name,.inl rfl⟩, rfl⟩
  · intro name
    exact ⟨.cell name, ⟨name,.inl rfl⟩, rfl⟩

/-- A declaration-driven schedule. No arbitrary instruction function
    is needed: each nonterminal check comes from the proper dependency
    prefix and one fresh rule, while the whole source is the actual limit. -/
noncomputable def generatedSchedule (descends : WellFounded (Needs header body)) (each : FreshRule source C sortEq) :
    Schedule (stageOrder header body) (stageSources source sortEq) C sorts sortEq where
  descends := stageOrder_wf header body descends
  instruction key past :=
    match key with
    | some address => .input (afterCompiler source descends each address)
    | none => .limit (terminal source past)

/-- The actual whole adaptive compiler succeeds on the independently
    written source with only scope, raw dependency well-foundedness,
    and fresh guard obligations at the generated stages. -/
theorem whole_replays (descends : WellFounded (Needs header body)) (each : FreshRule source C sortEq) :
    AdaptiveSequential.check body C sorts sortEq = some ((generatedSchedule source descends each).compile none) :=
  (generatedSchedule source descends each).compiler_replay none

end WholeLimit

end ScopedDependencyAssembly

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.RawPrefixRecovery
