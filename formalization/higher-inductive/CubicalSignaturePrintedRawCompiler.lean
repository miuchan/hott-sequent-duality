import CubicalSignatureOrdinalRawCompiler

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrintedRawCompiler

open DeclarativeRaw.Named (Names)
open LedgerIteration
open OrdinalRawCompiler (Position)

universe m

/-- A written list of names, in descending lexical precedence. -/
abbrev Bindings (Symbol Address : Type m) := List (Symbol × Address)

namespace Bindings

variable {Symbol Address : Type m} (symbol : Symbol)

def lookup [DecidableEq Symbol] : Bindings Symbol Address → Option Address
  | [] => none
  | (name, address) :: remaining =>
    if symbol = name then some address else lookup remaining

/-- A binding is visible precisely when it is the first matching
    name. Reusing a name never identifies its two distinct addresses. -/
def Resolves (address : Address) : Bindings Symbol Address → Prop
  | [] => False
  | (name, here) :: remaining =>
    (symbol = name ∧ here = address) ∨ (symbol ≠ name ∧ Resolves address remaining)

theorem lookup_iff [DecidableEq Symbol] (entries : Bindings Symbol Address) (address : Address) :
    lookup symbol entries = some address ↔ Resolves symbol address entries := by
  induction entries with
  | nil => simp [lookup, Resolves]
  | cons current remaining ih =>
    rcases current with ⟨name, here⟩
    by_cases same : symbol = name
    · simp [lookup, Resolves, same]
    · simp [lookup, Resolves, same, ih]

def reader [DecidableEq Symbol] (entries : Bindings Symbol Address) : Names Symbol Address :=
  ⟨fun symbol address => Resolves symbol address entries, fun symbol => lookup symbol entries,
    fun symbol address => lookup_iff symbol entries address⟩


def numbered {count : Nat} (labels : Position.{m} count → Symbol)
    (address : Position.{m} count → Address) : Bindings Symbol Address :=
  List.ofFn fun i => (labels (ULift.up i), address (ULift.up i))

/-- A new product binder is searched before the earlier telescope.
    Earlier addresses are still embedded even when a spelling shadows
    one of them. -/
def extend {count : Nat} (previous : Bindings Symbol Address)
    (labels : Position.{m} count → Symbol) : Bindings Symbol (Address ⊕ Position.{m} count) :=
  numbered labels Sum.inr ++ previous.map (fun (symbol, address) => (symbol, Sum.inl address))

end Bindings

/-- Printed declaration syntax does not supply the previous lexical
    scope or have any checked data on sort, argument, or branch names. -/
inductive Profile (SortLabel Var Token : Type m) : Type (m+1) where
  | result (shape : Shape SortLabel Var)
  | product (count : Nat) (labels : Position.{m} count → Var)
      (fields : Position.{m} count → Shape SortLabel Var) (tail : Profile SortLabel Var Token)
  | external (count : Nat) (labels : Position.{m} count → Token)
      (branches : Position.{m} count → Profile SortLabel Var Token)

namespace Profile

variable {SortLabel Var Token : Type m}
variable [DecidableEq Var] [DecidableEq Token]

/-- Field profiles see only the earlier domain. Each external
    branch starts from the inherited scope with no new arguments. -/
def lower : Profile SortLabel Var Token → {scope : Type m} →
    Bindings Var scope → OrdinalRawCompiler.Profile SortLabel Var Token scope
  | .result shape, _, earlier => .result earlier.reader shape
  | .product count labels fields tail, _, earlier =>
    .product count earlier.reader fields (tail.lower (earlier.extend labels))
  | .external count labels branches, _, earlier =>
    .external count (Bindings.numbered labels id).reader (fun branch => (branches branch).lower earlier)

end Profile

structure Header (SortLabel Var Token Root : Type m) (count : Nat) where
  labels : Position.{m} count → Root
  declarations : Position.{m} count → Profile SortLabel Var Token

namespace Header

variable {SortLabel Var Token Root : Type m} {count : Nat}
variable [DecidableEq Var] [DecidableEq Token] [DecidableEq Root]

def lower (written : Header SortLabel Var Token Root count) :
    OrdinalRawCompiler.Header SortLabel Var Token Root count :=
  ⟨(Bindings.numbered written.labels id).reader, fun address => (written.declarations address).lower []⟩

end Header

section Body

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}}
  {SortLabel Var Token Root : Type m} {count : Nat}
  [DecidableEq Var] [DecidableEq Token] [DecidableEq Root]
  {header : Header SortLabel Var Token Root count}

local notation "Table" => header.lower.table

/-- A raw dependent domain lists the printed bindings of its actual
    prior slots. No exact reader is part of the input. -/
inductive Domain (header : Header SortLabel Var Token Root count) :
    ProfileCompiler.Layout.{m} → Type (m+1) where
  | empty : Domain header .empty
  | extend {layout : ProfileCompiler.Layout.{m}} {I : Type m}
      (earlier : Domain header layout) (bindings : Bindings Var layout.Slot)
      (fields : I → Option (Index (J := J) header.lower.table)) :
      Domain header (.extend layout I)

def Domain.lower : ∀ {layout}, Domain (J := J) header layout → Domains (J := J) Table layout
  | _, .empty => .empty
  | _, .extend earlier bindings fields => .extend earlier.lower bindings.reader fields

private abbrev HeadName (Token Root : Type m) := ProfileCompiler.Table.HeadName (Token := Token) (RootLabel := Root)

structure IndexClause (header : Header SortLabel Var Token Root count) (i : J.Obj) (d : Nat) where
  subject : HeadName Token Root
  observe : Observation J i d
  bindings : ∀ reference : header.lower.table.RawReference subject,
    Bindings Var (header.lower.table.rawLayout reference.val).Slot
  rhs : header.lower.table.RawReference subject → Term (J := J) header.lower.table

def IndexClause.lower {i d} (raw : IndexClause (J := J) header i d) : Equation Table i d :=
  ⟨raw.subject, raw.observe, fun reference => (raw.bindings reference).reader, raw.rhs⟩

structure CellClause (header : Header SortLabel Var Token Root count) where
  subject : HeadName Token Root
  dimension : Nat
  bindings : ∀ reference : header.lower.table.RawReference subject,
    Bindings Var (header.lower.table.rawLayout reference.val).Slot
  endpoint : header.lower.table.RawReference subject → Bool → Term (J := J) header.lower.table

def CellClause.lower (raw : CellClause (J := J) header) : Cell (J := J) Table :=
  ⟨raw.subject, raw.dimension, fun reference => (raw.bindings reference).reader, raw.endpoint⟩

structure Source (header : Header SortLabel Var Token Root count) where
  arguments : ∀ operation : header.lower.table.RawOperation,
    Domain (J := J) header (header.lower.table.rawLayout operation)
  indexCount : Nat
  indexed : Position.{m} indexCount → (i : J.Obj) × (d : Nat) × IndexClause header i d
  cellCount : Nat
  cells : Position.{m} cellCount → CellClause (J := J) header

namespace Source

variable (raw : Source (J := J) header)

def lower : OrdinalRawCompiler.Source (J := J) header.lower where
  arguments operation := (raw.arguments operation).lower
  indexCount := raw.indexCount
  indexed address := ⟨(raw.indexed address).1, (raw.indexed address).2.1, (raw.indexed address).2.2.lower⟩
  cellCount := raw.cellCount
  cells address := (raw.cells address).lower

theorem index_exact (address : Position.{m} raw.indexCount) :
    raw.lower.body.index (raw.lower.indexAddress address).2.2 = (raw.indexed address).2.2.lower :=
  rfl

theorem cell_exact (address : Position.{m} raw.cellCount) :
    raw.lower.body.identity address = (raw.cells address).lower :=
  rfl

/-- All readers are generated before profile/type/guard checks; their
    written targets remain raw ordinal addresses throughout. -/
def compile (C : DiagramChain.{m,m,m,m} S J) (sorts : Names SortLabel J.Obj)
    (sortEq : DecidableEq J.Obj) (arrowEq : ∀ i k, DecidableEq (J.Hom i k)) :
    Option (AppendConstruction.AdaptiveSequential.Compiled C sorts sortEq raw.lower.body) :=
  raw.lower.compile C sorts sortEq arrowEq

theorem compile_exact (C : DiagramChain.{m,m,m,m} S J) (sorts : Names SortLabel J.Obj)
    (sortEq : DecidableEq J.Obj) (arrowEq : ∀ i k, DecidableEq (J.Hom i k)) :
    raw.compile C sorts sortEq arrowEq =
      AppendConstruction.AdaptiveSequential.check raw.lower.body C sorts sortEq :=
  raw.lower.compile_exact C sorts sortEq arrowEq

end Source
end Body

/-- A finite written sorting category. Composition and identities
    are ordinal tables; categorical laws are checked at every tuple. -/
structure SortTable (Label : Type m) where
  count : Nat
  labels : Position.{m} count → Label
  homCount : Position.{m} count → Position.{m} count → Nat
  identity : ∀ i, Position.{m} (homCount i i)
  compose : ∀ {i j k}, Position.{m} (homCount i j) → Position.{m} (homCount j k) → Position.{m} (homCount i k)

namespace SortTable

variable {Label : Type m} (table : SortTable Label)

abbrev Obj := Position.{m} table.count
abbrev Hom (i j : table.Obj) := Position.{m} (table.homCount i j)

def Laws : Prop :=
  (∀ (i j : table.Obj) (f : table.Hom i j), table.compose (table.identity i) f = f) ∧
  (∀ (i j : table.Obj) (f : table.Hom i j), table.compose f (table.identity j) = f) ∧
  (∀ (i j k l : table.Obj) (f : table.Hom i j) (g : table.Hom j k) (h : table.Hom k l),
    table.compose (table.compose f g) h = table.compose f (table.compose g h))

private instance finiteUniversal {n : Nat} {P : Position.{m} n → Prop}
    [each : ∀ point, Decidable (P point)] : Decidable (∀ point, P point) :=
  match ConstructorOperands.Finite.all n (fun i => P (ULift.up i)) (fun i => each (ULift.up i)) with
  | .isTrue all => .isTrue fun ⟨i⟩ => all i
  | .isFalse fail => .isFalse fun all => fail (fun i => all (ULift.up i))

def validate : Decidable table.Laws := by
  unfold Laws
  infer_instance

def check : Option (PLift table.Laws) :=
  match table.validate with
  | .isTrue valid => some ⟨valid⟩
  | .isFalse _ => none

theorem check_iff : table.check.isSome ↔ table.Laws := by
  unfold check
  split <;> simp_all

def category (formed : table.Laws) : SortCategory.{m,m} where
  Obj := table.Obj
  Hom := table.Hom
  id := table.identity
  thenDo := table.compose
  id_then := formed.1 _ _
  then_id := formed.2.1 _ _
  assoc := formed.2.2 _ _ _ _

def sortReader [DecidableEq Label] : Names Label table.Obj :=
  (Bindings.numbered table.labels id).reader

def sortEquality : DecidableEq table.Obj :=
  inferInstanceAs (DecidableEq (Position table.count))

def arrowEquality (i j : table.Obj) : DecidableEq (table.Hom i j) :=
  inferInstanceAs (DecidableEq (Position (table.homCount i j)))

section Full

variable {S : DirectedStages.{m}} {Var Token Root : Type m} {count : Nat}
  [DecidableEq Label] [DecidableEq Var] [DecidableEq Token] [DecidableEq Root]
  {header : Header Label Var Token Root count}

variable (written : ∀ formed, Source (J := table.category formed) header)
  (chain : ∀ formed, DiagramChain.{m,m,m,m} S (table.category formed))

abbrev Output :=
  (formed : PLift table.Laws) ×
    AppendConstruction.AdaptiveSequential.Compiled (chain formed.down) table.sortReader table.sortEquality
      (written formed.down).lower.body

/-- Validate the sorting tables, then run the full printed signature
    checker with generated sort lookup and comparisons on raw arrows. -/
def compile : Option (Output table written chain) :=
  table.check.bind fun formed =>
    ((written formed.down).compile (chain formed.down) table.sortReader table.sortEquality
      table.arrowEquality).map fun body => ⟨formed, body⟩

/-- Once the sort table passes, the returned compiled data is exactly
    that of the actual adaptive checker on the original addressed body. -/
theorem compile_exact (formed : table.Laws) :
    table.compile written chain =
      (AppendConstruction.AdaptiveSequential.check (written formed).lower.body (chain formed)
        table.sortReader table.sortEquality).map (fun result => ⟨⟨formed⟩, result⟩) := by
  unfold compile
  have accepted : table.check = some ⟨formed⟩ := by
    cases verified : table.validate with
    | isTrue valid => rw [check, verified]
    | isFalse invalid => exact (invalid formed).elim
  rw [accepted, Option.bind_some]
  exact congrArg (Option.map (fun result => (⟨⟨formed⟩, result⟩ : Output table written chain)))
    ((written formed).compile_exact (chain formed) table.sortReader table.sortEquality table.arrowEquality)

theorem compile_rejects_invalid (invalid : ¬ table.Laws) :
    table.compile written chain = none := by
  unfold compile
  have malformed : table.check = none := by
    cases verified : table.validate with
    | isTrue valid => exact (invalid valid).elim
    | isFalse invalid => rw [check, verified]
  rw [malformed]
  rfl

end Full
end SortTable

namespace Example

open ConstructorCharts

private def sorting (composeCorrectly : Bool) : SortTable String where
  count := 2
  labels i := if i.down.val = 0 then "source" else "target"
  homCount _ _ := 2
  identity _ := ULift.up 0
  compose first next := if composeCorrectly then ULift.up (first.down + next.down) else ULift.up 0

private def fixedDiagram (J : SortCategory.{0,0}) : Diagram.{0,0,0} J where
  carrier _ := {
    At _ := Unit
    restrict value _ := value
    identity _ := rfl
    compose _ _ _ := rfl
    congruent := by intros; rfl }
  arrow _ := ⟨fun value => value, fun _ _ => rfl⟩
  identity _ := rfl
  compose _ _ _ := rfl

private def fixedChain (J : SortCategory.{0,0}) : DiagramChain DirectedStages.natural J where
  stage _ := fixedDiagram J
  advance _ := ⟨fun _ => ⟨fun value => value, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  identity _ := rfl
  compose _ _ _ := rfl

private def lawHeader : Header String String String String 2 where
  labels root := if root.down.val = 0 then "point" else "line"
  declarations root := .result (.literal
    (if root.down.val = 0 then "source" else "target") (if root.down.val = 0 then 0 else 1))

private def lawDomain {J : SortCategory.{0,0}} (op : lawHeader.lower.table.RawOperation) :
    Domain (J := J) lawHeader (lawHeader.lower.table.rawLayout op) :=
  .empty

private def writtenLaws (mode : Bool) (formed : (sorting mode).Laws) :
    Source (J := (sorting mode).category formed) lawHeader where
  arguments := lawDomain
  indexCount := 1
  indexed _ := ⟨ULift.up (1 : Fin 2), 0, {
    subject := ("point", [])
    observe := ⟨ULift.up (0 : Fin 2), 0, ULift.up (1 : Fin 2), Fin.elim0⟩
    bindings _ := []
    rhs _ := .project (ULift.up (0 : Fin 2)) (ULift.up (1 : Fin 2)) (ULift.up (1 : Fin 2))
      (.call ("point", []) (fun _ _ => .var "unused")) }⟩
  cellCount := 1
  cells _ := {
    subject := ("line", [])
    dimension := 0
    bindings _ := []
    endpoint _ _ := .project (ULift.up (0 : Fin 2)) (ULift.up (1 : Fin 2)) (ULift.up (1 : Fin 2))
      (.call ("point", []) (fun _ _ => .var "unused")) }

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- The generated compiler accepts an actual indexed observation and
    a path whose two written endpoints use the nonidentity arrow. -/
theorem accepts_named_laws :
    ((sorting true).compile (writtenLaws true) (fun formed => fixedChain ((sorting true).category formed))).isSome := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem rejects_invalid_composition :
    (sorting false).compile (writtenLaws false) (fun formed => fixedChain ((sorting false).category formed)) = none := by
  rfl

private def shadowHeader : Header String String String String 1 where
  labels _ := "constructor"
  declarations _ :=
    .external 2 (fun branch => if branch.down.val = 0 then "first" else "later") fun branch =>
      .product 1 (fun _ => "field") (fun _ => .literal "source" 0) <|
      .product 1 (fun _ => "field") (fun _ => .literal "target" (branch.down.val + 1)) <|
      .result (.fromArgument "field" 1)

private def shadowBody (formed : (sorting true).Laws) :
    Source (J := (sorting true).category formed) shadowHeader where
  arguments _ := .extend (.extend .empty [] (fun _ => none)) [] (fun _ => none)
  indexCount := 0
  indexed address := address.down.elim0
  cellCount := 0
  cells address := address.down.elim0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- The later named binder shadows the first without merging their
    addresses. The written branch names select the two checked heads
    with result in the sort and degree of the later binder. -/
theorem dependent_shadowing :
    (((sorting true).compile shadowBody (fun formed => fixedChain ((sorting true).category formed))).map
      fun checked => ["first", "later"].map fun branch =>
        (checked.2.headers.names.lookup ("constructor", [branch])).map fun op =>
          ((checked.2.headers.signature.head op).sort.down.val,
            (checked.2.headers.signature.head op).cube)) = some [some (1,2), some (1,3)] := by
  rfl

end Example

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrintedRawCompiler
