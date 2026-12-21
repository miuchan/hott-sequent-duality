import CubicalSignatureOrdinalRawCompiler
import CubicalSignatureAdaptivePrincipalWindows
import CubicalFiniteHornSaturation

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.OrdinalPrincipalCompiler

open Signature LedgerIteration
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open FiniteRawScope (BinderLayouts WrittenLayouts)
open RawPrefixRecovery.GeneratedPrefixes (Address)
open RawPrefixRecovery
open RawPrefixRecovery.ScopedDependencyAssembly (Needs ScopedRaw Selection)
open AppendConstruction

universe m

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Root Label : Type m}
  {table : Table SortLabel VarLabel Token Root Label}

private def listLayout {A : Type m} (layout : ConstructorOperands.Layout A) : List A :=
  List.ofFn layout.slot

private theorem list_layout_complete {A : Type m} (layout : ConstructorOperands.Layout A) (entry : A) :
    entry ∈ listLayout layout :=
  List.mem_ofFn.mpr ⟨layout.number entry,layout.slot_number entry⟩

/-- The selected external branch retains an exact enumeration of its
written slots, including nested product positions. -/
def writtenSlots {Scope : Type m} {raw : Written SortLabel VarLabel Token Scope} :
    BinderLayouts raw → (earlier : Layout.{m}) → ConstructorOperands.Layout earlier.Slot →
      (choice : raw.Choice) → ConstructorOperands.Layout (raw.layout earlier choice).Slot
  | .result, _, slots, _ => slots
  | .product fields tail, earlier, slots, choice =>
    writtenSlots tail (.extend earlier _) (slots.merge fields) choice
  | .external _ branches, earlier, slots, choice => writtenSlots (branches choice.1) earlier slots choice.2

section RawSupport

variable (table)

private def resolvedSlots (layouts : ∀ root, BinderLayouts (table.declare root)) (op : table.RawOperation) :
    List (table.rawLayout op).Slot :=
  listLayout (writtenSlots (layouts op.1) .empty ConstructorOperands.Layout.empty op.2)

private theorem resolved_slots_complete (layouts : ∀ root, BinderLayouts (table.declare root))
    (op : table.RawOperation) (slot : (table.rawLayout op).Slot) :
    slot ∈ resolvedSlots table layouts op :=
  list_layout_complete _ slot

private def atReference (name : Table.HeadName (RootLabel := Label) (Token := Token))
    (read : table.RawReference name → List Root) : List Root :=
  match found : table.rawLookup name with
  | none => []
  | some actual => read ⟨actual,found⟩

private theorem mem_at_reference (name : Table.HeadName (RootLabel := Label) (Token := Token))
    (read : table.RawReference name → List Root) (root : Root) :
    root ∈ atReference table name read ↔ ∃ selected, root ∈ read selected := by
  unfold atReference
  split
  · rename_i found
    constructor
    · intro nowhere
      cases nowhere
    · rintro ⟨selected,_⟩
      have impossible := selected.property.symm.trans found
      cases impossible
  · rename_i actual found
    constructor
    · intro retained
      exact ⟨⟨actual,found⟩,retained⟩
    · rintro ⟨selected,retained⟩
      have same : selected = ⟨actual,found⟩ :=
        Subtype.ext (Option.some.inj (selected.property.symm.trans found))
      exact same ▸ retained

variable (layouts : ∀ root, BinderLayouts (table.declare root))

/-- Read the actual root tag at each call, then visit every operand
in the exact written slot layout of its resolved external choice. -/
def termSupport : Term (J := J) table → List Root
  | .var _ => []
  | .restrict _ _ _ child => termSupport child
  | .project _ _ _ child => termSupport child
  | .call name children => atReference table name fun selected =>
      selected.val.1 :: (resolvedSlots table layouts selected.val).flatMap
        (fun slot => termSupport (children selected slot))
termination_by structural written => written

theorem term_support_exact (written : Term (J := J) table) (root : Root) :
    root ∈ termSupport table layouts written ↔ DependencyProvenance.term root written := by
  induction written with
  | var _ => simp [termSupport,DependencyProvenance.term]
  | restrict _ _ _ child ih => simpa only [termSupport,DependencyProvenance.term] using ih
  | project _ _ _ child ih => simpa only [termSupport,DependencyProvenance.term] using ih
  | @call name children ih =>
    rw [termSupport,mem_at_reference,DependencyProvenance.term]
    apply exists_congr
    intro selected
    rw [List.mem_cons,List.mem_flatMap]
    refine or_congr eq_comm ?_
    constructor
    · rintro ⟨slot,_,found⟩
      exact ⟨slot,(ih selected slot).mp found⟩
    · rintro ⟨slot,found⟩
      exact ⟨slot,resolved_slots_complete table layouts selected.val slot,(ih selected slot).mpr found⟩

private def leftSlot {A B : Type m} : A ⊕ B → Option A
  | .inl address => some address
  | .inr _ => none

private def rightSlot {A B : Type m} : A ⊕ B → Option B
  | .inl _ => none
  | .inr address => some address

/-- Dependency search visits every present written dependent field
in its original telescope prefix. -/
def domainSupport : ∀ {layout}, Domains (J := J) table layout → List layout.Slot → List Root
  | _, .empty, _ => []
  | _, .extend prior _ fields, positions =>
    domainSupport prior (positions.filterMap leftSlot) ++
      (positions.filterMap rightSlot).flatMap (fun slot =>
        match fields slot with
        | none => []
        | some field => termSupport table layouts field.expected)

theorem domain_support_exact {layout} (written : Domains (J := J) table layout)
    (positions : List layout.Slot) (complete : ∀ slot, slot ∈ positions) (root : Root) :
    root ∈ domainSupport table layouts written positions ↔ DependencyProvenance.domains root written := by
  induction written with
  | empty => simp [domainSupport,DependencyProvenance.domains]
  | extend prior names fields ih =>
    have previous (address : _) : address ∈ positions.filterMap leftSlot :=
      List.mem_filterMap.mpr ⟨.inl address,complete _,rfl⟩
    rw [domainSupport,List.mem_append,DependencyProvenance.domains,ih _ previous,List.mem_flatMap]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨slot,_,recorded⟩
      refine ⟨slot,?_⟩
      cases exactField : fields slot with
      | none => simp only [exactField,List.not_mem_nil] at recorded
      | some field =>
        have reads : root ∈ termSupport table layouts field.expected := by simpa only [exactField] using recorded
        exact (term_support_exact table layouts field.expected root).mp reads
    · rintro ⟨slot,recorded⟩
      have available : slot ∈ positions.filterMap rightSlot :=
        List.mem_filterMap.mpr ⟨.inr slot,complete _,rfl⟩
      refine ⟨slot,available,?_⟩
      cases exactField : fields slot with
      | none =>
        rw [exactField] at recorded
        exact False.elim recorded
      | some field =>
        rw [exactField] at recorded
        exact (term_support_exact table layouts field.expected root).mpr recorded

def indexSupport {i d} (written : Equation (J := J) table i d) : List Root :=
  atReference table written.subject fun ref => ref.val.1 :: termSupport table layouts (written.rhs ref)

theorem index_support_exact {i d} (written : Equation (J := J) table i d) (root : Root) :
    root ∈ indexSupport table layouts written ↔ DependencyProvenance.rawEquation root written := by
  unfold indexSupport DependencyProvenance.rawEquation
  rw [mem_at_reference]
  exact exists_congr fun _ => (List.mem_cons).trans (or_congr eq_comm (term_support_exact table layouts _ _))

/-- Each signed endpoint keeps its own raw call and operand support. -/
def endpointSupport (written : Cell (J := J) table) (side : Bool) : List Root :=
  atReference table written.subject fun ref => ref.val.1 :: termSupport table layouts (written.endpoint ref side)

theorem endpoint_support_exact (written : Cell (J := J) table) (root : Root) (side : Bool) :
    root ∈ endpointSupport table layouts written side ↔ DependencyProvenance.rawCellEndpoint root written side := by
  unfold endpointSupport DependencyProvenance.rawCellEndpoint
  rw [mem_at_reference]
  exact exists_congr fun _ => (List.mem_cons).trans (or_congr eq_comm (term_support_exact table layouts _ _))

end RawSupport

section Direct

variable (body : Body (J := J) table) (written : WrittenLayouts body)

private def constructorSupport (root : Root) : List Root :=
  (listLayout (written.binders root).choices).flatMap fun choice =>
    let op : table.RawOperation := ⟨root,choice⟩
    domainSupport table written.binders (body.arguments op) (resolvedSlots table written.binders op)

/-- Immediate dependencies are collected before any checking of the
source body. A cell uses both independently written endpoint choices. -/
def directSupport : Address body → List (Address body)
  | .root root => (constructorSupport body written root).map Address.root
  | .index law => (indexSupport table written.binders (body.index law)).map Address.root
  | .cell cell => ((endpointSupport table written.binders (body.identity cell) false) ++
    (endpointSupport table written.binders (body.identity cell) true)).map Address.root

variable {sorts : Names SortLabel J.Obj} (header : Table.Checked sorts table)

private theorem constructor_support_reads (root selected : Root) :
    selected ∈ constructorSupport body written root ↔
      ∃ op : header.signature.Operation, op.1 = root ∧
        DependencyProvenance.domains selected (body.arguments (header.rawOperation op)) := by
  unfold constructorSupport
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨choice,_,found⟩
    let raw : table.RawOperation := ⟨root,choice⟩
    have typedRoot : (header.typedOperation raw).1 = root := rfl
    refine ⟨header.typedOperation raw,typedRoot,?_⟩
    rw [header.raw_typed_inverse raw]
    exact (domain_support_exact table written.binders _ _ (resolved_slots_complete table written.binders raw) selected).mp found
  · rintro ⟨op,exactRoot,required⟩
    let raw := header.rawOperation op
    have rawRoot : raw.1 = root := exactRoot
    let choice : (table.declare root).Choice := cast (congrArg (fun name => (table.declare name).Choice) rawRoot) raw.2
    have exactRaw : (⟨root,choice⟩ : table.RawOperation) = raw :=
      Sigma.ext rawRoot.symm (cast_heq _ _)
    exact ⟨choice,list_layout_complete _ _,
      exactRaw.symm ▸ (domain_support_exact table written.binders _ _
        (resolved_slots_complete table written.binders raw) selected).mpr required⟩

/-- The computed graph is precisely the graph of the actual scoped
raw dependencies, with no approximation of call targets or slots. -/
theorem direct_support_exact (parent child : Address body) :
    child ∈ directSupport body written parent ↔ Needs header body child parent := by
  constructor
  · intro recorded
    cases parent with
    | root parent =>
      rcases List.mem_map.mp recorded with ⟨root,visible,rfl⟩
      obtain ⟨op,same,uses⟩ := (constructor_support_reads body written header parent root).mp visible
      exact same ▸ Needs.domain op uses
    | index law =>
      rcases List.mem_map.mp recorded with ⟨root,visible,rfl⟩
      exact Needs.index law ((index_support_exact table written.binders (body.index law) root).mp visible)
    | cell cell =>
      rcases List.mem_map.mp recorded with ⟨root,visible,rfl⟩
      rcases List.mem_append.mp visible with lower | upper
      · exact Needs.cell cell false ((endpoint_support_exact table written.binders (body.identity cell) root false).mp lower)
      · exact Needs.cell cell true ((endpoint_support_exact table written.binders (body.identity cell) root true).mp upper)
  · intro actual
    cases actual with
    | domain op uses =>
      exact List.mem_map.mpr ⟨_,(constructor_support_reads body written header op.1 _).mpr ⟨op,rfl,uses⟩,rfl⟩
    | index law uses =>
      exact List.mem_map.mpr ⟨_,(index_support_exact table written.binders (body.index law) _).mpr uses,rfl⟩
    | cell cell side uses =>
      have reads := (endpoint_support_exact table written.binders (body.identity cell) _ side).mpr uses
      cases side
      · exact List.mem_map.mpr ⟨_,List.mem_append_left _ reads,rfl⟩
      · exact List.mem_map.mpr ⟨_,List.mem_append_right _ reads,rfl⟩

end Direct

section Ordinal

open OrdinalRawCompiler (Header Source Position)

variable {roots : Nat} {layout : Header SortLabel VarLabel Token Label roots}
  (source : Source (J := J) layout)

abbrev Key := Position.{m} roots ⊕ (Position.{m} source.indexCount ⊕ Position.{m} source.cellCount)

/-- Remember the original ordinal declaration, distinguishing two
identical equations or cells with different written addresses. -/
def encode : Address source.body → Key source
  | .root root => .inl root
  | .index name => .inr (.inl name.val)
  | .cell name => .inr (.inr name)

def decode : Key source → Address source.body
  | .inl root => .root root
  | .inr (.inl position) => .index (source.indexAddress position).2.2
  | .inr (.inr name) => .cell name

theorem decode_encode (address : Address source.body) : decode source (encode source address) = address := by
  rcases address with root | ⟨position,atSort,atDimension⟩ | cell
  · rfl
  · cases atSort
    cases atDimension
    rfl
  · rfl

theorem encode_decode (key : Key source) : encode source (decode source key) = key := by
  rcases key with root | index | cell <;> rfl

def keys : List (Key source) :=
  ((listLayout (ConstructorOperands.Layout.ordinal roots)).map Sum.inl) ++
    ((listLayout (ConstructorOperands.Layout.ordinal source.indexCount)).map (fun index => .inr (.inl index))) ++
    ((listLayout (ConstructorOperands.Layout.ordinal source.cellCount)).map (fun cell => .inr (.inr cell)))

theorem keys_complete (key : Key source) : key ∈ keys source := by
  rcases key with root | index | cell
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨root,list_layout_complete _ root,rfl⟩))
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨index,list_layout_complete _ index,rfl⟩))
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨cell,list_layout_complete _ cell,rfl⟩)

def rule (parent child : Key source) : FiniteHornSaturation.Rule (Key source) :=
  ⟨[parent],child⟩

/-- Every original declaration generates a unary Horn rule for each
of its computed direct dependency addresses. -/
def rules : List (FiniteHornSaturation.Rule (Key source)) :=
  (keys source).flatMap fun parent =>
    (directSupport source.body source.layouts (decode source parent)).map
      (fun child => rule source parent (encode source child))

private def membershipClosure : FiniteHornSaturation.Closure (Key source) where
  known entries goal := goal ∈ entries
  decide entries goal := inferInstanceAs (Decidable (goal ∈ entries))
  literal := id
  cut assumed found := assumed _ found

/-- The principal dependency closure is an executable finite list.
Cycles are handled by the same finite Horn saturation. -/
def computed (start : Key source) : List (Key source) :=
  (FiniteHornSaturation.saturate (membershipClosure source) [start] (rules source)).facts

variable {sorts : Names SortLabel J.Obj} (header : Table.Checked sorts layout.table)

private theorem reads_rule (parent : Key source) (child : Address source.body)
    (edge : Needs header source.body child (decode source parent)) :
    rule source parent (encode source child) ∈ rules source :=
  List.mem_flatMap.mpr ⟨parent,keys_complete source parent,List.mem_map.mpr
    ⟨child,(direct_support_exact source.body source.layouts header _ _).mpr edge,rfl⟩⟩

/-- This is the independently checked selection induced by the
computable window. Its closure property uses the actual scoped graph. -/
def computedWindow (start : Key source) : Selection header source.body where
  keeps address := encode source address ∈ computed source start
  closed {lower upper} edge keepsUpper := by
    let sat := FiniteHornSaturation.saturate (membershipClosure source) [start] (rules source)
    let actual := rule source (encode source upper) (encode source lower)
    have atParent := decode_encode source upper
    have recorded := reads_rule source header (encode source upper) lower (atParent.symm ▸ edge)
    have holds : FiniteHornSaturation.Ready (membershipClosure source) sat.facts actual := by
      intro premise present
      have same := List.mem_singleton.mp present
      exact same.symm ▸ keepsUpper
    exact sat.closed actual recorded holds

/-- The finite executable result has exactly the same retained
addresses as the actual least principal closure. -/
theorem computed_exact (start : Key source) (address : Address source.body) :
    encode source address ∈ computed source start ↔
      (AdaptivePrincipalWindows.principal (header := header) (decode source start)).keeps address := by
  let principal := AdaptivePrincipalWindows.principal (header := header) (decode source start)
  constructor
  · intro listed
    let sat := FiniteHornSaturation.saturate (membershipClosure source) [start] (rules source)
    have proof : FiniteHornSaturation.Derives (membershipClosure source) [start] (rules source)
        (encode source address) := sat.derivations _ listed
    have sound {key : Key source}
        (computedProof : FiniteHornSaturation.Derives (membershipClosure source) [start] (rules source) key) :
        principal.keeps (decode source key) := by
      induction computedProof with
      | original present =>
        have same := List.mem_singleton.mp present
        exact same.symm ▸ AdaptivePrincipalWindows.principal_self (decode source start)
      | forward current included _ ih =>
        obtain ⟨parent,_,listedRule⟩ := List.mem_flatMap.mp included
        obtain ⟨child,recorded,equal⟩ := List.mem_map.mp listedRule
        subst current
        have lower := (direct_support_exact source.body source.layouts header (decode source parent) child).mp recorded
        exact (decode_encode source child).symm ▸ principal.closed lower (ih parent (List.mem_singleton_self _))
      | background facts _ found ih =>
        exact ih _ found
    exact (decode_encode source address) ▸ sound proof
  · intro kept
    let sat := FiniteHornSaturation.saturate (membershipClosure source) [start] (rules source)
    have retained : (computedWindow source header start).keeps (decode source start) := by
      change encode source (decode source start) ∈ sat.facts
      rw [encode_decode]
      exact sat.retains _ (List.mem_singleton_self _)
    exact AdaptivePrincipalWindows.principal_least retained address kept

private theorem selection_ext {first next : Selection header source.body}
    (same : ∀ address, first.keeps address ↔ next.keeps address) : first = next := by
  cases first
  cases next
  have keeps := funext (fun address => propext (same address))
  cases keeps
  rfl

theorem computed_selection (start : Key source) :
    computedWindow source header start =
      AdaptivePrincipalWindows.principal (header := header) (decode source start) :=
  selection_ext source header (computed_exact source header start)

section Execute

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sortEq : DecidableEq J.Obj} (arrows : ∀ i k, DecidableEq (J.Hom i k))
  (accepted : AdaptiveSequential.Compiled C sorts sortEq source.body)
  (run : source.compile C sorts sortEq arrows = some accepted)

private noncomputable def recoveredScope : ScopedRaw accepted.headers source.body :=
  Classical.choice ((ScopedDependencyAssembly.scoped_raw_iff accepted.headers source.body sortEq).mpr
    ⟨accepted.named,accepted.read,accepted.scope,
      accepted.named.scope_replay sortEq Assembly.classical Assembly.classical_complete accepted.scope,
      accepted.guards.2.2.1⟩)

include run in
private theorem accepts_ordinary :
    AdaptiveSequential.check source.body C sorts sortEq = some accepted :=
  (source.compile_exact C sorts sortEq arrows).symm.trans run

include run in
private theorem recovered_guards (start : Key source) :
    AdaptiveGuards.Scoped.Conditions
      (ScopedDependencyAssembly.scopedSource (recoveredScope source accepted)
        (computedWindow source accepted.headers start) sortEq).checked.directShape C :=
  ScopedDependencyAssembly.conditions_restrict (recoveredScope source accepted) C sortEq
    (computedWindow source accepted.headers start)
    ((ScopedDependencyAssembly.whole_check_conditions (recoveredScope source accepted) C sortEq).mp
      (Option.isSome_of_eq_some (accepts_ordinary source arrows accepted run)))

/-- A successful executable ordinal run produces actual checked
prefixes whose retained addresses were computed from the raw syntax. -/
noncomputable def checkedWindow (start : Key source) :
    PrefixLimits.Prefix (C := C) accepted.headers source.body :=
  AdaptiveFiniteWindows.asPrefix accepted.headers source.body (recoveredScope source accepted)
    (computedWindow source accepted.headers start) (recovered_guards source arrows accepted run start)

theorem checked_window_cover : PrefixLimits.Cover accepted.headers source.body (checkedWindow source arrows accepted run) := by
  refine AdaptiveFiniteWindows.actual_cover accepted.headers source.body (recoveredScope source accepted)
    (computedWindow source accepted.headers) (recovered_guards source arrows accepted run) ?_
  intro address
  refine ⟨encode source address,?_⟩
  apply (computed_exact source accepted.headers _ _).mpr
  rw [decode_encode]
  exact AdaptivePrincipalWindows.principal_self address

/-- Assembling these computed restrictions reproduces the executable
compiler's original full certificate, including its original guards. -/
theorem computed_cover_replay :
    PrefixLimits.compile (sortEq := sortEq) (checked_window_cover source arrows accepted run) = accepted :=
  Option.some.inj ((PrefixLimits.compiler_exact (checked_window_cover source arrows accepted run)).symm.trans
    (accepts_ordinary source arrows accepted run))

private theorem prefix_selection_eq {first next : Selection accepted.headers source.body}
    (same : first = next)
    (one : AdaptiveGuards.Scoped.Conditions
      (ScopedDependencyAssembly.scopedSource (recoveredScope source accepted) first sortEq).checked.directShape C)
    (two : AdaptiveGuards.Scoped.Conditions
      (ScopedDependencyAssembly.scopedSource (recoveredScope source accepted) next sortEq).checked.directShape C) :
    AdaptiveFiniteWindows.asPrefix accepted.headers source.body (recoveredScope source accepted) first one =
      AdaptiveFiniteWindows.asPrefix accepted.headers source.body (recoveredScope source accepted) next two := by
  cases same
  rfl

/-- The computed and abstract principal windows give literally the
same checked prefix, including every signed cell and index address. -/
theorem checked_window_is_principal (start : Key source) :
    checkedWindow source arrows accepted run start =
      AdaptivePrincipalWindows.prefixAt (recoveredScope source accepted)
        (AdaptivePrincipalWindows.checks_of_whole (recoveredScope source accepted)
          (Option.isSome_of_eq_some (accepts_ordinary source arrows accepted run)))
        (decode source start) :=
  prefix_selection_eq source accepted (computed_selection source accepted.headers start) _ _

end Execute

end Ordinal

namespace Example

open OrdinalRawCompiler (Position Header Source ordinalNames)
open BoundSides (CubeSub)

private abbrev ExampleSort := UnboundedProfile.sorts

private def unnamed {A : Type} : Names Unit A where
  lookup _ := none
  denotes _ _ := False
  exact _ _ := by simp

private def header : Header Unit Unit (ULift Nat) (ULift Nat) 5 where
  names := ordinalNames 5
  declarations root := if root.down.val = 3 then
    .external 2 (ordinalNames 2) fun _ =>
      .product 1 unnamed (fun _ => .literal () 0) (.result unnamed (.literal () 0))
    else .result unnamed (.literal () (if root.down.val = 4 then 1 else 0))

private abbrev tag (n : Fin 5) : Position 5 := ULift.up n
private abbrev named (n : Nat) : Table.HeadName (RootLabel := ULift Nat) (Token := ULift Nat) := (ULift.up n,[])

private def nullary (n : Nat) (op : header.table.RawOperation)
    (found : header.table.rawLookup (named n) = some op) (empty : (header.table.rawLayout op).Slot → False) :
    Term (J := ExampleSort) header.table :=
  .call (named n) fun ref slot => by
    have same : ref.val = op := Option.some.inj (ref.property.symm.trans found)
    exact (empty (same ▸ slot)).elim

private def p0 : Term (J := ExampleSort) header.table := nullary 0 ⟨tag 0,PUnit.unit⟩ rfl PEmpty.elim
private def p1 : Term (J := ExampleSort) header.table := nullary 1 ⟨tag 1,PUnit.unit⟩ rfl PEmpty.elim
private def p2 : Term (J := ExampleSort) header.table := nullary 2 ⟨tag 2,PUnit.unit⟩ rfl PEmpty.elim

private def domainIndex : Index (J := ExampleSort) header.table :=
  ⟨(),0,⟨(),0,(),CubeSub.identity⟩,p2⟩

private theorem result_layout {raw : Written Unit Unit (ULift Nat) PEmpty}
    (choice : raw.Choice) {names : Names Unit (PEmpty : Type)} {shape : Shape Unit Unit}
    (written : raw = .result names shape) : raw.layout .empty choice = .empty := by
  cases written
  rfl

private def inputContexts (op : header.table.RawOperation) :
    Domains (J := ExampleSort) header.table (header.table.rawLayout op) := by
  rcases op with ⟨root,choice⟩
  rcases root with ⟨⟨n,bounds⟩⟩
  if product : n = 3 then
    subst n
    exact .extend .empty unnamed fun _ => if choice.1.down.val = 1 then some domainIndex else none
  else
    have noSlots : header.table.rawLayout ⟨⟨⟨n,bounds⟩⟩,choice⟩ = .empty := by
      apply result_layout choice (names := unnamed) (shape := .literal () (if n = 4 then 1 else 0))
      change ((header.declarations (ULift.up (⟨n,bounds⟩ : Fin 5))).written) = _
      simp only [header,product,ite_false,OrdinalRawCompiler.Profile.written]
    exact noSlots.symm ▸ Domains.empty

private def application : Term (J := ExampleSort) header.table :=
  .call (ULift.up 3,[ULift.up 0]) fun _ _ => p0

private def fixture : Source (J := ExampleSort) header where
  arguments := inputContexts
  indexCount := 1
  indexed _ := ⟨(),0,⟨named 0,⟨(),0,(),CubeSub.identity⟩,fun _ => unnamed,fun _ => p1⟩⟩
  cellCount := 1
  cells _ := ⟨named 4,0,fun _ => unnamed,fun _ side => if side then p1 else application⟩

private def cellAddress : Key fixture := .inr (.inr (ULift.up ⟨0,by decide⟩))
private def lawAddress : Key fixture := .inr (.inl (ULift.up ⟨0,by decide⟩))

-- The endpoints differ in support. The branch-one guard adds point two.
#guard (endpointSupport header.table fixture.layouts.binders (fixture.cells (ULift.up ⟨0,by decide⟩)) false).map
    (fun root => root.down.val) == [4,3,0]
#guard (endpointSupport header.table fixture.layouts.binders (fixture.cells (ULift.up ⟨0,by decide⟩)) true).map
    (fun root => root.down.val) == [4,1]
#guard !(computed fixture cellAddress).contains lawAddress
#guard (computed fixture cellAddress).contains (.inl (tag 2))

private def sorts : Names Unit ExampleSort.Obj where
  lookup _ := some ()
  denotes _ sort := () = sort
  exact _ _ := ⟨Option.some.inj,congrArg some⟩

#guard (fixture.compile UnboundedProfile.chain sorts (inferInstanceAs (DecidableEq Unit))
    (fun _ _ => inferInstanceAs (DecidableEq Unit))).isSome

end Example

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.OrdinalPrincipalCompiler
