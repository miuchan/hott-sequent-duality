import CubicalSignatureNumericSortCompiler

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrintedRawCompiler.NumericWrittenBody

open BoundSides (CubeSub)
open LedgerIteration
open OrdinalRawCompiler (Position)
open NumericSortCompiler

universe m

/-- Finite enumeration of the written binder layers, before sorts or
    cube degrees have been resolved. -/
inductive Spine : ProfileCompiler.Layout.{m} → Type (m+1) where
  | empty : Spine .empty
  | extend {layout : ProfileCompiler.Layout.{m}} {I : Type m} :
      Spine layout → ConstructorOperands.Layout I → Spine (.extend layout I)

def Spine.slots : ∀ {layout : ProfileCompiler.Layout.{m}}, Spine layout → ConstructorOperands.Layout layout.Slot
  | _, .empty => ConstructorOperands.Layout.empty
  | _, .extend earlier positions => earlier.slots.merge positions

section RawLayout

variable {Label Var Token Root : Type m} {count : Nat}
  [DecidableEq Var] [DecidableEq Token] [DecidableEq Root]

private def profileSpine :
    (profile : Profile Label Var Token) → {scope : Type m} → (bound : Bindings Var scope) →
    {prior : ProfileCompiler.Layout.{m}} → Spine prior →
    (choice : (profile.lower bound).written.Choice) → Spine ((profile.lower bound).written.layout prior choice)
  | .result _, _, _, _, earlier, _ => earlier
  | .product n names _ tail, _, bound, _, earlier, choice =>
    profileSpine tail (bound.extend names) (.extend earlier (ConstructorOperands.Layout.ordinal n)) choice
  | .external _ _ branches, _, bound, _, earlier, choice =>
    profileSpine (branches choice.1) bound earlier choice.2

def operationSpine (header : Header Label Var Token Root count)
    (operation : header.lower.table.RawOperation) : Spine (header.lower.table.rawLayout operation) :=
  profileSpine (header.declarations operation.1) [] .empty operation.2

private def profileChoices {scope : Type m}
    (profile : Profile Label Var Token) (bound : Bindings Var scope) :
    ConstructorOperands.Layout (profile.lower bound).written.Choice :=
  match profile with
  | .result _ => ConstructorOperands.Layout.unit
  | .product _ labels _ tail => profileChoices tail (bound.extend labels)
  | .external n _ branches =>
    (ConstructorOperands.Layout.ordinal n).dependentSum fun tag => profileChoices (branches tag) bound

def operationLayout (header : Header Label Var Token Root count) :
    ConstructorOperands.Layout header.lower.table.RawOperation :=
  (ConstructorOperands.Layout.ordinal count).dependentSum fun root =>
    profileChoices (header.declarations root) ([] : Bindings Var PEmpty)

end RawLayout

/-- A written call carries independent, positional operands. Only the
    actual head lookup determines which written slots they fill. -/
inductive Text (Label Var Token Root : Type m) : Type (m+1) where
  | var (name : Var)
  | restrict (d e : Nat) (face : CubeSub d e) (body : Text Label Var Token Root)
  | project (name : NumericSortCompiler.Table.ArrowName Label) (body : Text Label Var Token Root)
  | call (name : ProfileCompiler.Table.HeadName (Token := Token) (RootLabel := Root))
      (count : Nat) (operands : Position.{m} count → Text Label Var Token Root)

section Terms

variable {Label Var Token Root : Type m} {count : Nat}
  [DecidableEq Label] [DecidableEq Var] [DecidableEq Token] [DecidableEq Root]
  (raw : NumericSortCompiler.Table Label) (header : Header Label Var Token Root count)

private abbrev Native (bounded : raw.InBounds) (laws : (raw.restore bounded).Laws) :=
  Term (J := (raw.restore bounded).category laws) header.lower.table

variable {raw header}
  {bounded : raw.InBounds} {laws : (raw.restore bounded).Laws}

omit [DecidableEq Label] in
private theorem reference_eq {name} (first next : header.lower.table.RawReference name) : first = next :=
  Subtype.ext (Option.some.inj (first.property.symm.trans next.property))

/-- The callback of the ordinary raw call is determined by the unique
    actual reference. It is populated at its unchanged slot type. -/
private def applied {name} (selected : header.lower.table.RawReference name)
    (children : (header.lower.table.rawLayout selected.val).Slot → Native raw header bounded laws) :
    Native raw header bounded laws :=
  .call name fun next slot => children (cast
    (congrArg (fun r : header.lower.table.RawReference name => (header.lower.table.rawLayout r.val).Slot)
      (reference_eq next selected)) slot)

private def operand {name n} (selected : header.lower.table.RawReference name)
    (same : n = (operationSpine header selected.val).slots.size) (index : Fin (operationSpine header selected.val).slots.size) :
    Position.{m} n :=
  ULift.up (Fin.cast same.symm index)

variable (raw header bounded laws)

/-- Execute structural reading of the term, including every written
    operand at the position of the generated slot layout. -/
def readTerm : Text Label Var Token Root → Option (Native raw header bounded laws)
  | .var name => some (.var name)
  | .restrict d e face body => (readTerm body).map (.restrict d e face)
  | .project name body =>
    match raw.readArrow name with
    | none => none
    | some selected => (readTerm body).map (.project selected.origin selected.target selected.arrow)
  | .call name n children =>
    match (header.lower.table.rawLookup name).attach with
    | none => none
    | some selected =>
      let slots := (operationSpine header selected.val).slots
      if same : n = slots.size then
        (ConstructorOperands.Finite.tables slots.size (fun index =>
          readTerm (children (operand selected same index)))).map fun compiled =>
          applied selected (slots.restore compiled)
      else none
termination_by structural term => term

/-- Declarative reading records actual head selection, an exact count
    and a derivation at every slot of the selected written profile. -/
inductive Reads : Text Label Var Token Root → Native raw header bounded laws → Prop where
  | var (name : Var) : Reads (.var name) (.var name)
  | restrict {d e} (face : CubeSub d e) {body translated} :
      Reads body translated → Reads (.restrict d e face body) (.restrict d e face translated)
  | project {name body translated} (selected : raw.ReadArrow) :
      raw.readArrow name = some selected → Reads body translated →
      Reads (.project name body) (.project selected.origin selected.target selected.arrow translated)
  | call {name n children} (selected : header.lower.table.RawReference name)
      (count : n = (operationSpine header selected.val).slots.size)
      (arguments : Fin (operationSpine header selected.val).slots.size → Native raw header bounded laws) :
      (∀ i, Reads (children (operand selected count i)) (arguments i)) →
      Reads (.call name n children) (applied selected ((operationSpine header selected.val).slots.restore arguments))

theorem readTerm_replay {written translated} (reading : Reads raw header bounded laws written translated) :
    readTerm raw header bounded laws written = some translated := by
  induction reading with
  | var name => rfl
  | restrict _ _ ih => simp only [readTerm, ih, Option.map_some]
  | project selected found _ ih => simp only [readTerm, found, ih, Option.map_some]
  | call selected count arguments _ ih =>
    rw [readTerm, Option.attach_eq_some _ selected]
    change (if same : _ then _ else _) = _
    rw [dite_eq_left count]
    have accepted := (ConstructorOperands.Finite.tables_eq_some _ _ arguments).mpr ih
    rw [accepted]
    rfl

theorem readTerm_reads {written translated}
    (found : readTerm raw header bounded laws written = some translated) :
    Reads raw header bounded laws written translated := by
  induction written generalizing translated with
  | var name =>
    have exact := Option.some.inj found
    cases exact
    exact .var _
  | restrict d e face body ih =>
    rw [readTerm, Option.map_eq_some_iff] at found
    obtain ⟨earlier, read, rfl⟩ := found
    exact .restrict face (ih read)
  | project name body ih =>
    rw [readTerm] at found
    cases chosen : raw.readArrow name with
    | none => rw [chosen] at found; cases found
    | some selected =>
      rw [chosen, Option.map_eq_some_iff] at found
      obtain ⟨earlier, read, rfl⟩ := found
      exact .project selected chosen (ih read)
  | call name n operands ih =>
    rw [readTerm] at found
    cases lookup : (header.lower.table.rawLookup name).attach with
    | none => rw [lookup] at found; cases found
    | some selected =>
      rw [lookup] at found
      dsimp only at found
      split at found
      · rename_i size
        obtain ⟨arguments, each, rfl⟩ := Option.map_eq_some_iff.mp found
        exact .call selected size arguments (fun i => ih _ ((ConstructorOperands.Finite.tables_eq_some _ _ arguments).mp each i))
      · cases found

theorem readTerm_iff {written translated} :
    readTerm raw header bounded laws written = some translated ↔ Reads raw header bounded laws written translated :=
  ⟨readTerm_reads raw header bounded laws, readTerm_replay raw header bounded laws⟩

end Terms

def readBindings {Var A : Type m} (slots : ConstructorOperands.Layout A) :
    List (Var × Nat) → Option (Bindings Var A)
  | [] => some []
  | (name, number) :: tail =>
    if valid : number < slots.size then
      (readBindings slots tail).map ((name, slots.slot ⟨number, valid⟩) :: ·)
    else none

theorem readBindings_iff {Var A : Type m} (slots : ConstructorOperands.Layout A) (written : List (Var × Nat)) :
    (readBindings slots written).isSome ↔ ∀ binding ∈ written, binding.2 < slots.size := by
  induction written with
  | nil => simp [readBindings]
  | cons binding rest ih =>
    rcases binding with ⟨name, position⟩
    by_cases valid : position < slots.size
    · simpa [readBindings, valid] using ih
    · simp [readBindings, valid]

structure ObservationText (Label : Type m) where
  arrow : NumericSortCompiler.Table.ArrowName Label
  before : Nat
  after : Nat
  face : CubeSub before after

structure FieldText (Label Var Token Root : Type m) where
  observe : ObservationText Label
  expected : Text Label Var Token Root

inductive DomainText (Label Var Token Root : Type m) : ProfileCompiler.Layout.{m} → Type (m+1) where
  | empty : DomainText Label Var Token Root .empty
  | extend {layout : ProfileCompiler.Layout.{m}} {I : Type m} :
      DomainText Label Var Token Root layout → List (Var × Nat) →
      (I → Option (FieldText Label Var Token Root)) → DomainText Label Var Token Root (.extend layout I)

structure IndexText (Label Var Token Root : Type m) where
  subject : ProfileCompiler.Table.HeadName (Token := Token) (RootLabel := Root)
  observe : ObservationText Label
  bindings : List (Var × Nat)
  rhs : Text Label Var Token Root

structure CellText (Label Var Token Root : Type m) where
  subject : ProfileCompiler.Table.HeadName (Token := Token) (RootLabel := Root)
  dimension : Nat
  bindings : List (Var × Nat)
  endpoint : Bool → Text Label Var Token Root

section Clauses

variable {Label Var Token Root : Type m} {count : Nat}
  [DecidableEq Label] [DecidableEq Var] [DecidableEq Token] [DecidableEq Root]
  (raw : NumericSortCompiler.Table Label) (header : Header Label Var Token Root count)
  (bounded : raw.InBounds) (laws : (raw.restore bounded).Laws)

set_option hygiene false in
local notation "Sorts" => (raw.restore bounded).category laws

def readObservation (written : ObservationText Label) :
    Option ((i : raw.Obj) × Observation Sorts i written.after) :=
  (raw.readArrow written.arrow).map fun found => ⟨found.target,
    ⟨found.origin, written.before, found.arrow, written.face⟩⟩

def readField (written : FieldText Label Var Token Root) :
    Option (Index (J := Sorts) header.lower.table) :=
  match readObservation raw bounded laws written.observe with
  | none => none
  | some ⟨sort, observation⟩ =>
    (readTerm raw header bounded laws written.expected).map fun code =>
      ⟨sort, written.observe.after, observation, code⟩

private def optionalField : Option (FieldText Label Var Token Root) →
    Option (Option (Index (J := Sorts) header.lower.table))
  | none => some none
  | some written => (readField raw header bounded laws written).map some

def readDomain : ∀ {layout : ProfileCompiler.Layout.{m}}, Spine layout → DomainText Label Var Token Root layout →
    Option (Domain (J := Sorts) header layout)
  | _, .empty, .empty => some .empty
  | _, .extend earlier positions, .extend written names fields =>
    match readBindings earlier.slots names with
    | none => none
    | some bindings => do
      let preceding ← readDomain earlier written
      let translated ← ConstructorOperands.Finite.tables positions.size
        (fun i => optionalField raw header bounded laws (fields (positions.slot i)))
      pure (.extend preceding bindings (positions.restore translated))

private def bindingsAt {name} (selected : header.lower.table.RawReference name)
    (actual : Bindings Var (header.lower.table.rawLayout selected.val).Slot)
    (reference : header.lower.table.RawReference name) :
    Bindings Var (header.lower.table.rawLayout reference.val).Slot :=
  cast (congrArg (fun r : header.lower.table.RawReference name =>
    Bindings Var (header.lower.table.rawLayout r.val).Slot) (reference_eq selected reference)) actual

abbrev Indexed := (i : raw.Obj) × (d : Nat) × IndexClause (J := Sorts) header i d

def readIndexed (written : IndexText Label Var Token Root) : Option (Indexed raw header bounded laws) :=
  match (header.lower.table.rawLookup written.subject).attach with
  | none => none
  | some selected =>
    match readObservation raw bounded laws written.observe with
    | none => none
    | some ⟨sort, observation⟩ =>
      match readBindings (operationSpine header selected.val).slots written.bindings with
      | none => none
      | some names =>
        (readTerm raw header bounded laws written.rhs).map fun code => ⟨sort, written.observe.after,
          ⟨written.subject, observation, bindingsAt header selected names, fun _ => code⟩⟩

def readCell (written : CellText Label Var Token Root) : Option (CellClause (J := Sorts) header) :=
  match (header.lower.table.rawLookup written.subject).attach with
  | none => none
  | some selected =>
    match readBindings (operationSpine header selected.val).slots written.bindings with
    | none => none
    | some names => do
      let first ← readTerm raw header bounded laws (written.endpoint false)
      let next ← readTerm raw header bounded laws (written.endpoint true)
      pure ⟨written.subject, written.dimension, bindingsAt header selected names,
        fun _ side => if side then next else first⟩

theorem readCell_endpoints {written : CellText Label Var Token Root}
    {accepted : CellClause (J := Sorts) header}
    (found : readCell raw header bounded laws written = some accepted) :
    ∀ reference : header.lower.table.RawReference accepted.subject, ∀ side,
      Reads raw header bounded laws (written.endpoint side) (accepted.endpoint reference side) := by
  unfold readCell at found
  cases selected : (header.lower.table.rawLookup written.subject).attach with
  | none => rw [selected] at found; cases found
  | some selectedOp =>
    rw [selected] at found
    cases names : readBindings (operationSpine header selectedOp.val).slots written.bindings with
    | none => simp only [names] at found; cases found
    | some bindings =>
      simp only [names] at found
      obtain ⟨low, lowRead, tail⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨high, highRead, compiled⟩ := Option.bind_eq_some_iff.mp tail
      change some _ = some accepted at compiled
      cases Option.some.inj compiled
      intro _ side
      cases side
      · exact readTerm_reads raw header bounded laws lowRead
      · exact readTerm_reads raw header bounded laws highRead

theorem readIndexed_rhs {written : IndexText Label Var Token Root}
    {accepted : Indexed raw header bounded laws}
    (found : readIndexed raw header bounded laws written = some accepted) :
    ∀ reference : header.lower.table.RawReference accepted.2.2.subject,
      Reads raw header bounded laws written.rhs (accepted.2.2.rhs reference) := by
  unfold readIndexed at found
  cases selected : (header.lower.table.rawLookup written.subject).attach with
  | none => rw [selected] at found; cases found
  | some selectedOp =>
    rw [selected] at found
    cases view : readObservation raw bounded laws written.observe with
    | none => rw [view] at found; cases found
    | some projection =>
      rcases projection with ⟨sort, observe⟩
      rw [view] at found
      cases names : readBindings (operationSpine header selectedOp.val).slots written.bindings with
      | none => simp only [names] at found; cases found
      | some bindings =>
        simp only [names, Option.map_eq_some_iff] at found
        obtain ⟨code, reading, rfl⟩ := found
        exact fun _ => readTerm_reads raw header bounded laws reading

end Clauses

section Body

variable {Label Var Token Root : Type m} {count : Nat}
  [DecidableEq Label] [DecidableEq Var] [DecidableEq Token] [DecidableEq Root]
  (header : Header Label Var Token Root count)

structure ModuleText (header : Header Label Var Token Root count) where
  arguments : ∀ operation : header.lower.table.RawOperation,
    DomainText Label Var Token Root (header.lower.table.rawLayout operation)
  indexCount : Nat
  indexed : Position.{m} indexCount → IndexText Label Var Token Root
  cellCount : Nat
  cells : Position.{m} cellCount → CellText Label Var Token Root

namespace ModuleText

variable {header} (written : ModuleText header) (raw : NumericSortCompiler.Table Label)
  (bounded : raw.InBounds) (laws : (raw.restore bounded).Laws)

set_option hygiene false in
local notation "Sorts" => (raw.restore bounded).category laws

/-- Every clause is read by the generated finite enumeration, before
    the ordinary checker type-checks it and derives its guards. -/
def resolve : Option (Source (J := Sorts) header) := do
  let operations := operationLayout header
  let domains ← ConstructorOperands.Finite.tables operations.size fun i =>
    readDomain raw header bounded laws (operationSpine header (operations.slot i)) (written.arguments (operations.slot i))
  let indexed ← ConstructorOperands.Finite.tables written.indexCount fun i =>
    readIndexed raw header bounded laws (written.indexed (ULift.up i))
  let cells ← ConstructorOperands.Finite.tables written.cellCount fun i =>
    readCell raw header bounded laws (written.cells (ULift.up i))
  return ⟨operations.restore domains, written.indexCount, fun i => indexed i.down, written.cellCount, fun i => cells i.down⟩

private theorem tables_iff {n : Nat} {Data : Fin n → Type (m+1)} (attempt : ∀ i, Option (Data i)) :
    (ConstructorOperands.Finite.tables n attempt).isSome ↔ ∀ i, (attempt i).isSome := by
  constructor
  · intro found i
    let chosen := (ConstructorOperands.Finite.tables n attempt).get found
    exact Option.isSome_of_eq_some ((ConstructorOperands.Finite.tables_eq_some n attempt chosen).mp
      (Option.some_get found).symm i)
  · intro found
    let chosen := fun i => (attempt i).get (found i)
    exact Option.isSome_of_eq_some ((ConstructorOperands.Finite.tables_eq_some n attempt chosen).mpr
      (fun i => (Option.some_get (found i)).symm))

/-- Resolution visits exactly the declared operations and the written
    occurrences of indexed and cell laws. No enumeration is supplied. -/
theorem resolve_iff :
    (written.resolve raw bounded laws).isSome ↔
      (∀ operation, (readDomain raw header bounded laws (operationSpine header operation)
        (written.arguments operation)).isSome) ∧
      (∀ address, (readIndexed raw header bounded laws (written.indexed address)).isSome) ∧
      (∀ address, (readCell raw header bounded laws (written.cells address)).isSome) := by
  let operations := operationLayout header
  let domainReads := fun i => readDomain raw header bounded laws (operationSpine header (operations.slot i))
    (written.arguments (operations.slot i))
  let indexReads := fun i => readIndexed raw header bounded laws (written.indexed (ULift.up i))
  let cellReads := fun i => readCell raw header bounded laws (written.cells (ULift.up i))
  let domains := ConstructorOperands.Finite.tables operations.size domainReads
  let indices := ConstructorOperands.Finite.tables written.indexCount indexReads
  let cells := ConstructorOperands.Finite.tables written.cellCount cellReads
  have dom := (tables_iff domainReads).trans
    (show (∀ i, (domainReads i).isSome) ↔ ∀ op, (readDomain raw header bounded laws (operationSpine header op)
      (written.arguments op)).isSome from
      ⟨fun each op => operations.slot_number op ▸ each (operations.number op), fun each i => each (operations.slot i)⟩)
  have idx := (tables_iff indexReads).trans
    (show (∀ i, (indexReads i).isSome) ↔ ∀ addr, (readIndexed raw header bounded laws (written.indexed addr)).isSome from
      ⟨fun each addr => each addr.down, fun each i => each (ULift.up i)⟩)
  have endp := (tables_iff cellReads).trans
    (show (∀ i, (cellReads i).isSome) ↔ ∀ addr, (readCell raw header bounded laws (written.cells addr)).isSome from
      ⟨fun each addr => each addr.down, fun each i => each (ULift.up i)⟩)
  refine Iff.trans ?_ (and_congr dom (and_congr idx endp))
  change ((domains.bind fun ds => indices.bind fun is => cells.bind fun cs =>
    some (⟨operations.restore ds, written.indexCount, fun i => is i.down,
      written.cellCount, fun i => cs i.down⟩ : Source (J := Sorts) header))).isSome ↔
      domains.isSome ∧ indices.isSome ∧ cells.isSome
  cases domains <;> cases indices <;> cases cells <;> simp

theorem resolve_replay
    (domains : ∀ op, Domain (J := Sorts) header (header.lower.table.rawLayout op))
    (indices : Position.{m} written.indexCount → Indexed raw header bounded laws)
    (cells : Position.{m} written.cellCount → CellClause (J := Sorts) header)
    (readDomains : ∀ op, readDomain raw header bounded laws (operationSpine header op) (written.arguments op) = some (domains op))
    (readIndices : ∀ address, readIndexed raw header bounded laws (written.indexed address) = some (indices address))
    (readCells : ∀ address, readCell raw header bounded laws (written.cells address) = some (cells address)) :
    written.resolve raw bounded laws =
      some ⟨domains, written.indexCount, indices, written.cellCount, cells⟩ := by
  unfold resolve
  let operations := operationLayout header
  have dom := (ConstructorOperands.Finite.tables_eq_some operations.size
    (fun i => readDomain raw header bounded laws (operationSpine header (operations.slot i)) (written.arguments (operations.slot i)))
    (fun i => domains (operations.slot i))).mpr (fun i => readDomains (operations.slot i))
  have idx := (ConstructorOperands.Finite.tables_eq_some written.indexCount
    (fun i => readIndexed raw header bounded laws (written.indexed (ULift.up i)))
    (fun i => indices (ULift.up i))).mpr (fun i => readIndices (ULift.up i))
  have endp := (ConstructorOperands.Finite.tables_eq_some written.cellCount
    (fun i => readCell raw header bounded laws (written.cells (ULift.up i)))
    (fun i => cells (ULift.up i))).mpr (fun i => readCells (ULift.up i))
  change (ConstructorOperands.Finite.tables operations.size
    (fun i => readDomain raw header bounded laws (operationSpine header (operations.slot i)) (written.arguments (operations.slot i)))).bind _ = _
  rw [dom, Option.bind_some]
  change (ConstructorOperands.Finite.tables written.indexCount
    (fun i => readIndexed raw header bounded laws (written.indexed (ULift.up i)))).bind _ = _
  rw [idx, Option.bind_some]
  change (ConstructorOperands.Finite.tables written.cellCount
    (fun i => readCell raw header bounded laws (written.cells (ULift.up i)))).bind _ = _
  rw [endp, Option.bind_some, operations.restore_lookup]
  rfl

def compile {S : DirectedStages.{m}}
    (chain : ∀ bounded laws, DiagramChain.{m,m,m,m} S ((raw.restore bounded).category laws)) :
    Option (raw.Resolved (fun bounded laws => written.resolve raw bounded laws) chain) :=
  raw.compileResolved (header := header) (fun bounded laws => written.resolve raw bounded laws) chain

theorem compile_exact {S : DirectedStages.{m}}
    (chain : ∀ bounded laws, DiagramChain.{m,m,m,m} S ((raw.restore bounded).category laws))
    {source : Source (J := Sorts) header} (resolved : written.resolve raw bounded laws = some source) :
    written.compile raw chain =
      (AppendConstruction.AdaptiveSequential.check source.lower.body (chain bounded laws)
        (raw.restore bounded).sortReader (raw.restore bounded).sortEquality).map
        (fun checked => ⟨bounded, laws, source, resolved, checked⟩) :=
  raw.compileResolved_exact (header := header) _ chain bounded laws source resolved

theorem compile_iff {S : DirectedStages.{m}}
    (chain : ∀ bounded laws, DiagramChain.{m,m,m,m} S ((raw.restore bounded).category laws)) :
    (written.compile raw chain).isSome ↔
      ∃ bounded : raw.InBounds, ∃ laws : (raw.restore bounded).Laws,
        ∃ source, written.resolve raw bounded laws = some source ∧
          (AppendConstruction.AdaptiveSequential.check source.lower.body (chain bounded laws)
            (raw.restore bounded).sortReader (raw.restore bounded).sortEquality).isSome :=
  raw.compileResolved_iff (fun bounded laws => written.resolve raw bounded laws) chain

end ModuleText
end Body

namespace Example

open ConstructorCharts

private def sorting : NumericSortCompiler.Table String where
  count := 2
  labels i := if i.down.val = 0 then "base" else "target"
  homCount _ _ := 2
  identity _ := 0
  compose _ _ _ first next := (first + next) % 2

private def unitDiagram (J : SortCategory.{0,0}) : Diagram.{0,0,0} J where
  carrier _ := {
    At _ := Unit
    restrict value _ := value
    identity _ := rfl
    compose _ _ _ := rfl
    congruent := by intros; rfl }
  arrow _ := ⟨fun value => value, fun _ _ => rfl⟩
  identity _ := rfl
  compose _ _ _ := rfl

private def chain (bounded : sorting.InBounds) (laws : (sorting.restore bounded).Laws) :
    DiagramChain DirectedStages.natural ((sorting.restore bounded).category laws) where
  stage _ := unitDiagram _
  advance _ := ⟨fun _ => ⟨fun value => value, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  identity _ := rfl
  compose _ _ _ := rfl

private def header : Header String String String String 2 where
  labels i := if i.down.val = 0 then "combine" else "edge"
  declarations i :=
    .product 2 (fun slot => if slot.down.val = 0 then "left" else "right")
      (fun _ => .literal "base" 0)
      (.result (.literal (if i.down.val = 0 then "base" else "target") i.down.val))

private def lawText : IndexText String String String String where
  subject := ("combine", [])
  observe := ⟨⟨"base", "base", 0⟩, 0, 0, Fin.elim0⟩
  bindings := [("left", 0), ("right", 1)]
  rhs := .var "right"

private def application (arity : Nat) : Text String String String String :=
  .call ("combine", []) arity (fun position => .var (if position.down.val = 0 then "right" else "left"))

private def endpoint (arity : Option Nat) (side : Bool) : Text String String String String :=
  .project ⟨"base", "target", 1⟩ <|
    match arity, side with
    | some n, true => application n
    | _, true => .var "right"
    | _, false => .var "left"

private def body (arity : Option Nat) : ModuleText header where
  arguments _ := .extend .empty [] (fun _ => none)
  indexCount := 1
  indexed _ := lawText
  cellCount := 1
  cells _ := ⟨("edge", []), 0, [("left", 0), ("right", 1)], endpoint arity⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Only the positive endpoint changes. A missing operand is
    detected at the written call to the selected binary constructor. -/
theorem rejects_endpoint_with_missing_operand : (body (some 1)).compile sorting chain = none := by rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- A correctly sized written operand vector resolves at the exact raw
    slots, even before any guards or type-checking is attempted. -/
theorem resolves_binary_argument_vector :
    (sorting.form.map (fun good =>
      (readTerm sorting header good.1.down good.2.down (application 2)).isSome)).getD false := by decide

end Example

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrintedRawCompiler.NumericWrittenBody
