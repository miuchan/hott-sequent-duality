import CubicalSignaturePrintedDependentAppend
import CubicalSignatureFiniteRelativeChains

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrintedRawCompiler.PrintedDependentChains

open LedgerIteration
open DeclarativeRaw.Named (Names)
open OrdinalRawCompiler (Position)
open PrintedHeaderAppend (oldPosition newPosition)
open PrintedDependentAppend (rootSum rootSum_old rootSum_new)
open NumericWrittenBody.SparseWrittenDomains (TextModule)
open AppendConstruction
open FiniteRawScope

universe m

section View

variable {Label Var Token Root A : Type m} {n : Nat}
  [DecidableEq Var] [DecidableEq Token] [DecidableEq Root]
  (header : Header Label Var Token Root n) (table : ProfileCompiler.Table Label Var Token A Root)

/-- The ordinal presentation and the actual runtime header share
    every declaration and all optional name reads. Runtime roots
    may be a nested sum from earlier accepted appends. -/
structure View where
  root : Position.{m} n → A
  declaration : ∀ address, header.lower.table.declare address = table.declare (root address)
  lookup : ∀ name, table.names.lookup name = (header.lower.table.names.lookup name).map root

namespace View

def initial : View header header.lower.table :=
  ⟨id, fun _ => rfl, fun _ => (congrFun Option.map_id _).symm⟩

variable (view : View header table)

theorem table_eq :
    header.lower.table = HeaderInclusion.table (target := table) header.lower.table.names view.root := by
  change ProfileCompiler.Table.mk header.lower.table.names _ =
    ProfileCompiler.Table.mk header.lower.table.names _
  exact congrArg (ProfileCompiler.Table.mk header.lower.table.names) (funext view.declaration)

def inclusion : RawInclusion header.lower.table table :=
  RawInclusion.retagSource (view.table_eq header table).symm
    (HeaderInclusion.rawInclusion header.lower.table.names view.root id view.lookup)

theorem raw_lookup (name : ProfileCompiler.Table.HeadName (RootLabel := Root) (Token := Token)) :
    table.rawLookup name = (header.lower.table.rawLookup name).map (view.inclusion header table).apply := by
  have spell := RawInclusion.retag_name (view.table_eq header table).symm
    (HeaderInclusion.rawInclusion header.lower.table.names view.root id view.lookup)
  exact (congrArg table.rawLookup (congrFun spell name)).symm.trans ((view.inclusion header table).lookup name)

variable {Fresh : Type m} {k : Nat} [DecidableEq Fresh] (next : Header Label Var Token Fresh k)

/-- Extend the existing printed view without reprinting or checking
    any older declaration. Exact qualification is nested by block. -/
def append : View (PrintedHeaderAppend.append header next) (ProfileCompiler.Table.append table next.lower.table) where
  root address := Sum.map view.root id (rootSum n k address)
  declaration address := by
    rcases (PrintedBodyAppend.ordinalPartition n k).choose address with ⟨old,rfl⟩ | ⟨later,rfl⟩
    · rw [rootSum_old]
      exact (congrArg (fun p => (p.lower ([] : Bindings Var PEmpty)).written)
        (PrintedHeaderAppend.old_profile header next old)).trans (view.declaration old)
    · rw [rootSum_new]
      exact congrArg (fun p => (p.lower ([] : Bindings Var PEmpty)).written)
        (PrintedHeaderAppend.new_profile header next later)
  lookup name := by
    cases name with
    | inl printed =>
      change (table.names.lookup printed).map Sum.inl = _
      rw [view.lookup, PrintedHeaderAppend.old_lookup header next printed, Option.map_map, Option.map_map]
      exact congrArg (fun decode => (header.lower.table.names.lookup printed).map decode)
        (funext fun root => (congrArg (Sum.map view.root id) (rootSum_old root)).symm)
    | inr printed =>
      change (next.lower.table.names.lookup printed).map Sum.inr = _
      rw [PrintedHeaderAppend.new_lookup header next printed, Option.map_map]
      exact congrArg (fun decode => (next.lower.table.names.lookup printed).map decode)
        (funext fun root => (congrArg (Sum.map view.root id) (rootSum_new root)).symm)

end View
end View

section State

variable {Label Var Token : Type m} {S : DirectedStages.{m}} [DecidableEq Label] [DecidableEq Var] [DecidableEq Token]
  (raw : NumericSortCompiler.Table Label) (bounded : raw.InBounds) (laws : (raw.restore bounded).Laws)
  (C : DiagramChain.{m,m,m,m} S ((raw.restore bounded).category laws))

set_option hygiene false in
local notation "Sorting" => raw.restore bounded
set_option hygiene false in
local notation "Category" => (Sorting).category laws
set_option hygiene false in
local notation "StageType" => AdaptiveSequential.Stage (VarLabel := Var) (Token := Token) C (Sorting).sortReader (Sorting).sortEquality

/-- Runtime knowledge is an accepted original body and its finite
    layouts, plus a printed view for the next independent source. -/
structure State (Root : Type m) [DecidableEq Root] where
  Address : Type m
  table : ProfileCompiler.Table Label Var Token Address Root
  body : Body (J := Category) table
  compiled : AdaptiveSequential.Compiled C (Sorting).sortReader (Sorting).sortEquality body
  layouts : WrittenLayouts body
  count : Nat
  header : Header Label Var Token Root count
  view : View header table

namespace State

variable {Root : Type m} [DecidableEq Root]
  (current : State (Var := Var) (Token := Token) raw bounded laws C Root)

def stage : StageType :=
  ⟨current.Address, Root, current.table, current.body, current.compiled⟩

variable {Fresh : Type m} {k : Nat} [DecidableEq Fresh] (next : Header Label Var Token Fresh k)

set_option hygiene false in
local notation "NextHeader" => PrintedHeaderAppend.append current.header next
set_option hygiene false in
local notation "Source" => PrintedRawCompiler.Source (J := Category) (NextHeader)

def resolve (written : TextModule (Label := Label) (Var := Var) (Token := Token) (Root := Root ⊕ Fresh)) :
    Option (Source) :=
  PrintedDependentAppend.resolveFresh current.header next raw bounded laws written

/-- All fresh clauses are interpreted in the accumulated printed
    scope. Actual append table coordinates are produced by its
    extended exact view. -/
def added (parsed : Source) : Additions (J := Category) current.table next.lower.table where
  arguments op :=
    let ordinal := PrintedHeaderAppend.newInclusion current.header next
    let relative := (current.view.append current.header current.table next).inclusion _ _
    let read := relative.domains (parsed.lower.body.arguments (ordinal.apply op))
    cast (congrArg (Domains (J := Category) (ProfileCompiler.Table.append current.table next.lower.table))
      (ordinal.layout op)) read
  IndexLaw := parsed.lower.body.IndexLaw
  index name := ((current.view.append current.header current.table next).inclusion _ _).equation (parsed.lower.body.index name)
  Identity := parsed.lower.body.Identity
  identity name := ((current.view.append current.header current.table next).inclusion _ _).cell (parsed.lower.body.identity name)

def addedLayouts (parsed : Source) :
    RelativeCompilation.AddedLayouts (earlier := current.stage raw bounded laws C)
      (current.added raw bounded laws C next parsed) where
  roots := ConstructorOperands.Layout.ordinal k
  binders root := (next.lower.declarations root).layouts
  indices := parsed.lower.indexCover
  cells := AdaptiveGuards.ArityLayout.cover (ConstructorOperands.Layout.ordinal parsed.cellCount)

set_option hygiene false in
local notation "OldStage" => current.stage raw bounded laws C
set_option hygiene false in
local notation "Accepted(" parsed ")" => RelativeCompilation.Accepted (earlier := OldStage) (current.added raw bounded laws C next parsed)

def advance (parsed : Source) (accepted : Accepted(parsed)) :
    State (Var := Var) (Token := Token) raw bounded laws C (Root ⊕ Fresh) where
  Address := current.Address ⊕ Position.{m} k
  table := ProfileCompiler.Table.append current.table next.lower.table
  body := Body.append _ _ current.body (current.added raw bounded laws C next parsed)
  compiled := accepted
  layouts := (current.addedLayouts raw bounded laws C next parsed).append current.layouts
  count := current.count + k
  header := NextHeader
  view := current.view.append current.header current.table next

theorem advance_stage (parsed : Source) (accepted : Accepted(parsed)) :
    (current.advance raw bounded laws C next parsed accepted).stage raw bounded laws C =
      RelativeCompilation.Accepted.stage accepted :=
  rfl


variable (written : TextModule (Label := Label) (Var := Var) (Token := Token) (Root := Root ⊕ Fresh))

/-- A fresh parsed source and the actual compiler result for the
    corresponding additive body. -/
structure AcceptedNext where
  parsed : Source
  selected : current.resolve raw bounded laws C next written = some parsed
  compiled : Accepted(parsed)

set_option hygiene false in
local notation "Step" => AcceptedNext raw bounded laws C current next written

def executeNext : Option (Step) :=
  (current.resolve raw bounded laws C next written).attach.bind fun parsed =>
    (RelativeCompilation.execute (earlier := OldStage) (Sorting).arrowEquality current.layouts
      (current.addedLayouts raw bounded laws C next parsed.val)).map fun output =>
        ⟨parsed.val, parsed.property, output⟩

/-- Reference this exact source pass through the ordinary staged
    semantics and its added-only guards. -/
noncomputable def stagedNext : Option (Step) :=
  (current.resolve raw bounded laws C next written).attach.bind fun parsed =>
    (RelativeCompilation.stagedAppend (earlier := OldStage) (current.added raw bounded laws C next parsed.val)).map
      fun output => ⟨parsed.val, parsed.property, output⟩

theorem executeNext_exact :
    current.executeNext raw bounded laws C next written = current.stagedNext raw bounded laws C next written := by
  unfold executeNext stagedNext
  apply congrArg (Option.bind ((current.resolve raw bounded laws C next written).attach))
  funext parsed
  exact congrArg (Option.map (fun output => (⟨parsed.val, parsed.property, output⟩ : Step)))
    ((RelativeCompilation.execute_exact (earlier := OldStage) (Sorting).arrowEquality current.layouts
      (current.addedLayouts raw bounded laws C next parsed.val)).trans
      (RelativeCompilation.stagedAppend_exact (earlier := OldStage)
        (current.added raw bounded laws C next parsed.val)).symm)

end State
end State


section Initial

variable {Label Var Token Root : Type m} {n : Nat} {S : DirectedStages.{m}}
  [DecidableEq Label] [DecidableEq Var] [DecidableEq Token] [DecidableEq Root]
  (header : Header Label Var Token Root n) (raw : NumericSortCompiler.Table Label)
  (chain : ∀ bounded laws, DiagramChain.{m,m,m,m} S ((raw.restore bounded).category laws))
  {written : TextModule (Label := Label) (Var := Var) (Token := Token) (Root := Root)}
  (accepted : raw.Resolved (written.resolve header raw) chain)

/-- Start the reusable printed runtime directly from a successful
    old sparse compiler package. -/
def fromSparse : State (Var := Var) (Token := Token) raw accepted.bounded accepted.law
    (chain accepted.bounded accepted.law) Root where
  Address := Position n
  table := header.lower.table
  body := accepted.source.lower.body
  compiled := accepted.compiled
  layouts := accepted.source.lower.layouts
  count := n
  header := header
  view := View.initial header

end Initial

/-- The tail of a written script depends only on the qualified name
    type chosen by its declarations, before any source is accepted. -/
inductive Script (Label Var Token : Type m) : Type m → Type (m+1) where
  | stop {Root : Type m} : Script Label Var Token Root
  | extend {Root Fresh : Type m} {count : Nat} (freshEq : DecidableEq Fresh)
      (header : Header Label Var Token Fresh count)
      (body : TextModule (Label := Label) (Var := Var) (Token := Token) (Root := Root ⊕ Fresh))
      (tail : Script Label Var Token (Root ⊕ Fresh)) : Script Label Var Token Root

namespace Script

variable {Label Var Token : Type m}

def final : ∀ {Root : Type m}, Script Label Var Token Root → Type m
  | Root, .stop => Root
  | _, .extend _ _ _ tail => tail.final

def finalEq : ∀ {Root : Type m}, DecidableEq Root → (script : Script Label Var Token Root) → DecidableEq script.final
  | _, decideRoot, .stop => decideRoot
  | _, decideRoot, .extend decideFresh _ _ tail =>
    letI := decideRoot
    letI := decideFresh
    tail.finalEq inferInstance

def length : ∀ {Root : Type m}, Script Label Var Token Root → Nat
  | _, .stop => 0
  | _, .extend _ _ _ tail => tail.length + 1

section Compiler

variable {S : DirectedStages.{m}} [DecidableEq Label] [DecidableEq Var] [DecidableEq Token]
  (raw : NumericSortCompiler.Table Label) (bounded : raw.InBounds) (laws : (raw.restore bounded).Laws)
  (C : DiagramChain.{m,m,m,m} S ((raw.restore bounded).category laws))

set_option hygiene false in
local notation "StateOf" => State (Var := Var) (Token := Token) raw bounded laws C

abbrev Driver :=
  ∀ {Root Fresh : Type m} [DecidableEq Root] [DecidableEq Fresh] {count : Nat}
    (current : StateOf Root) (header : Header Label Var Token Fresh count)
    (written : TextModule (Label := Label) (Var := Var) (Token := Token) (Root := Root ⊕ Fresh)),
    Option (State.AcceptedNext raw bounded laws C current header written)

abbrev Outcome {Root : Type m} [DecidableEq Root] (current : StateOf Root)
    (script : Script Label Var Token Root) :=
  letI := script.finalEq inferInstance
  {accepted : (terminal : StateOf script.final) ×
    RelativeCompilation.History (current.stage raw bounded laws C) (terminal.stage raw bounded laws C) //
      accepted.2.length = script.length}

/-- Use a successful result as the next input, preserving all of its
    actual accepted certificate, layouts and printed name map. -/
def run (driver : Driver (Var := Var) (Token := Token) raw bounded laws C) :
    ∀ {Root : Type m} [DecidableEq Root] (current : StateOf Root) (script : Script Label Var Token Root),
      Option (Outcome raw bounded laws C current script)
  | _, _, current, .stop => some ⟨⟨current, .stop⟩, rfl⟩
  | _, _, current, .extend freshEq header written tail => do
    let _ := freshEq
    let selected ← driver current header written
    let intermediate := current.advance raw bounded laws C header selected.parsed selected.compiled
    let ⟨⟨terminal, history⟩, length⟩ ← run driver intermediate tail
    return ⟨⟨terminal, .prepend (current.addedLayouts raw bounded laws C header selected.parsed) selected.compiled history⟩,
      congrArg (· + 1) length⟩

def execute {Root : Type m} [DecidableEq Root] (current : StateOf Root) (script : Script Label Var Token Root) :
    Option (Outcome raw bounded laws C current script) :=
  run raw bounded laws C (fun current header written => current.executeNext raw bounded laws C header written) current script

noncomputable def staged {Root : Type m} [DecidableEq Root] (current : StateOf Root) (script : Script Label Var Token Root) :
    Option (Outcome raw bounded laws C current script) :=
  run raw bounded laws C (fun current header written => current.stagedNext raw bounded laws C header written) current script

theorem execute_exact {Root : Type m} [DecidableEq Root] (current : StateOf Root) (script : Script Label Var Token Root) :
    execute raw bounded laws C current script = staged raw bounded laws C current script := by
  unfold execute staged
  refine congrArg (fun driver => run raw bounded laws C driver current script) ?_
  funext _ _ _ _ _ state header written
  exact state.executeNext_exact raw bounded laws C header written

theorem original_equation {Root : Type m} [DecidableEq Root] (current : StateOf Root)
    (script : Script Label Var Token Root) (finished : Outcome raw bounded laws C current script)
    {i d} (law : (current.stage raw bounded laws C).written.Law i d) :
    letI := script.finalEq inferInstance
    ∃ retained : (finished.val.1.stage raw bounded laws C).written.Law i d,
      (finished.val.1.stage raw bounded laws C).written.equation retained =
        finished.val.2.semantic.widenEquation ((current.stage raw bounded laws C).written.equation law) :=
  finished.val.2.inherited_equation law

theorem original_context {Root : Type m} [DecidableEq Root] (current : StateOf Root)
    (script : Script Label Var Token Root) (finished : Outcome raw bounded laws C current script)
    (op : (current.stage raw bounded laws C).signature.Operation) :
    letI := script.finalEq inferInstance
    let target := finished.val.1.stage raw bounded laws C
    let history := finished.val.2.semantic
    target.written.domains.context (history.embedOperation op) =
      cast (congrArg (Signature.Context target.signature) (congrArg (fun head => head.inputs) (history.head_embed op)))
        (history.widenContext ((current.stage raw bounded laws C).written.domains.context op)) :=
  finished.val.2.semantic.inherited_context op

theorem original_guard {Root : Type m} [DecidableEq Root] (current : StateOf Root)
    (script : Script Label Var Token Root) (finished : Outcome raw bounded laws C current script)
    {arity : Arity ((raw.restore bounded).category laws)}
    (context : Signature.Context (current.stage raw bounded laws C).signature arity)
    {i d} (value : Signature.Code (current.stage raw bounded laws C).signature arity.scope i d)
    (licensed : value.Licensed (current.stage raw bounded laws C).written.domains C (AdaptiveGuards.Writer context)) :
    letI := script.finalEq inferInstance
    let target := finished.val.1.stage raw bounded laws C
    let history := finished.val.2.semantic
    (history.widenCode value).Licensed target.written.domains C (AdaptiveGuards.Writer (history.widenContext context)) :=
  finished.val.2.semantic.transport_licensed context value licensed

/-- The actual successful nonempty history computes the relative
    completion over the original rows, with the strict comparison
    between successive and one-shot strategies. -/
theorem free_comparison {Root : Type m} [DecidableEq Root] (current : StateOf Root)
    (script : Script Label Var Token Root) (finished : Outcome raw bounded laws C current script)
    {X : Diagram.{m,m,m} ((raw.restore bounded).category laws)}
    (seed : (current.stage raw bounded laws C).Rows X) (positive : 0 < script.length) :
    Nonempty (AdaptiveSequential.Chain.Comparison seed finished.val.2.semantic) :=
  finished.val.2.free_comparison_nonempty seed (by rw [finished.property]; exact positive)

end Compiler
end Script

namespace Example

open ConstructorCharts NumericWrittenBody

private def sorting : NumericSortCompiler.Table String where
  count := 1
  labels _ := "one"
  homCount _ _ := 1
  identity _ := 0
  compose _ _ _ _ _ := 0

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

private def fixtureHeader (name : String) (dimension : Nat) : Header String String String String 1 where
  labels _ := name
  declarations _ := .result (.literal "one" dimension)

private def call {Root : Type} (name : Root) : Text String String String Root :=
  .call (name, []) 0 (fun position => position.down.elim0)

private def initial : TextModule (Label := String) (Var := String) (Token := String) (Root := String) where
  overrides := []
  indexCount := 1
  indexed _ := ⟨("base", []), ⟨⟨"one", "one", 0⟩, 0, 0, Fin.elim0⟩, [], call "base"⟩
  cellCount := 0
  cells position := position.down.elim0

private def middle :
    TextModule (Label := String) (Var := String) (Token := String) (Root := String ⊕ String) where
  overrides := []
  indexCount := 1
  indexed _ := ⟨(.inr "middle", []), ⟨⟨"one", "one", 0⟩, 0, 0, Fin.elim0⟩, [], call (.inl "base")⟩
  cellCount := 0
  cells position := position.down.elim0

private def last (endpointName : String) :
    TextModule (Label := String) (Var := String) (Token := String) (Root := (String ⊕ String) ⊕ String) where
  overrides := []
  indexCount := 0
  indexed position := position.down.elim0
  cellCount := 1
  cells _ := ⟨(.inr "path", []), 0, [], fun side =>
    call (.inl (if side then .inr endpointName else .inl "base"))⟩

private def script (endpointName : String) : Script String String String String :=
  .extend (inferInstanceAs (DecidableEq String)) (fixtureHeader "middle" 0) middle
    (.extend (inferInstanceAs (DecidableEq String)) (fixtureHeader "path" 1) (last endpointName) .stop)

/-- Run the actual script starting from the accepted base. The result
    reads the terminal history length only on successful compilation. -/
def stages (endpointName : String) : Option Nat :=
  ((initial.compile (fixtureHeader "base" 0) sorting chain).bind fun accepted =>
    (Script.execute sorting accepted.bounded accepted.law (chain accepted.bounded accepted.law)
      (fromSparse (fixtureHeader "base" 0) sorting chain accepted) (script endpointName)).map
      fun terminal => terminal.val.2.length)

theorem reads_middle_at_second_append :
    (((ProfileCompiler.Table.append (fixtureHeader "base" 0).lower.table (fixtureHeader "middle" 0).lower.table).append
      (fixtureHeader "path" 1).lower.table).rawLookup ((Sum.inl (.inr "middle") : (String ⊕ String) ⊕ String), [])).map
      (fun selected => selected.1) = some (Sum.inl (Sum.inr (ULift.up 0))) :=
  rfl

theorem rejects_wrong_qualification :
    ((ProfileCompiler.Table.append (fixtureHeader "base" 0).lower.table (fixtureHeader "middle" 0).lower.table).append
      (fixtureHeader "path" 1).lower.table).rawLookup ((Sum.inl (.inl "middle") : (String ⊕ String) ⊕ String), []) = none :=
  rfl

#guard stages "middle" == some 2
#guard (stages "missing").isNone

end Example

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrintedRawCompiler.PrintedDependentChains
