import CubicalSignatureFiniteWrittenLayouts

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.OrdinalRawCompiler

open DeclarativeRaw.Named (Names)
open LedgerIteration FiniteRawScope
open ConstructorOperands (Layout)
open AdaptiveGuards.ArityLayout (cover)

universe m

abbrev Position (count : Nat) : Type m := ULift.{m,0} (Fin count)

/-- In finite written profiles the binder's cardinality is part of
    the declaration. The source carries no enumeration witness. -/
inductive Profile (SortLabel VarLabel Token : Type m) : Type m → Type (m+1) where
  | result {Scope : Type m} (names : Names VarLabel Scope) (shape : Shape SortLabel VarLabel) :
      Profile SortLabel VarLabel Token Scope
  | product {Scope : Type m} (count : Nat) (names : Names VarLabel Scope)
      (fields : Position.{m} count → Shape SortLabel VarLabel)
      (tail : Profile SortLabel VarLabel Token (Scope ⊕ Position.{m} count)) :
      Profile SortLabel VarLabel Token Scope
  | external {Scope : Type m} (count : Nat) (names : Names Token (Position.{m} count))
      (branches : Position.{m} count → Profile SortLabel VarLabel Token Scope) :
      Profile SortLabel VarLabel Token Scope

namespace Profile

variable {SortLabel VarLabel Token : Type m}

def written : ∀ {Scope}, Profile SortLabel VarLabel Token Scope → Written SortLabel VarLabel Token Scope
  | _, .result names shape => .result names shape
  | _, .product count names fields tail => .product (Position count) names fields tail.written
  | _, .external count names branches => .external (Position count) names (fun choice => (branches choice).written)

def layouts : ∀ {Scope} (source : Profile SortLabel VarLabel Token Scope), BinderLayouts source.written
  | _, .result _ _ => .result
  | _, .product count _ _ tail => .product (Layout.ordinal count) tail.layouts
  | _, .external count _ branches => .external (Layout.ordinal count) (fun choice => (branches choice).layouts)

end Profile

/-- Constructor roots are ordinal addresses. Their printed name
    reader and their untyped declaration profiles precede checking. -/
structure Header (SortLabel VarLabel Token RootLabel : Type m) (roots : Nat) where
  names : Names RootLabel (Position.{m} roots)
  declarations : Position.{m} roots → Profile SortLabel VarLabel Token PEmpty

namespace Header

variable {SortLabel VarLabel Token RootLabel : Type m} {roots : Nat}

def table (header : Header SortLabel VarLabel Token RootLabel roots) :
    Table SortLabel VarLabel Token (Position.{m} roots) RootLabel :=
  ⟨header.names, fun root => (header.declarations root).written⟩

end Header

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}}
  {SortLabel VarLabel Token RootLabel : Type m} {roots : Nat}
  {header : Header SortLabel VarLabel Token RootLabel roots}

/-- An indexed law carries its own written target profile. Two
    identical laws at different positions retain separate addresses. -/
abbrev IndexedClause (header : Header SortLabel VarLabel Token RootLabel roots) :=
  (sort : J.Obj) × (degree : Nat) × Equation header.table sort degree

structure Source (header : Header SortLabel VarLabel Token RootLabel roots) where
  arguments : ∀ operation : header.table.RawOperation, Domains (J := J) header.table (header.table.rawLayout operation)
  indexCount : Nat
  indexed : Position.{m} indexCount → IndexedClause (J := J) header
  cellCount : Nat
  cells : Position.{m} cellCount → Cell (J := J) header.table

namespace Source

variable (source : Source (J := J) header)

abbrev Index (sort : J.Obj) (degree : Nat) :=
  {position : Position.{m} source.indexCount //
    (source.indexed position).1 = sort ∧ (source.indexed position).2.1 = degree}

def indexAt {sort : J.Obj} {degree : Nat} (address : source.Index sort degree) :
    Equation header.table sort degree :=
  let clause := source.indexed address.val
  let sortType := congrArg (fun i => Equation header.table i clause.2.1) address.property.1
  let degreeType := congrArg (Equation header.table sort) address.property.2
  cast (sortType.trans degreeType) clause.2.2

def body : Body (J := J) header.table where
  arguments := source.arguments
  IndexLaw := source.Index
  index name := source.indexAt name
  Identity := Position.{m} source.cellCount
  identity := source.cells

def indexAddress (position : Position.{m} source.indexCount) :
    (sort : J.Obj) × (degree : Nat) × source.body.IndexLaw sort degree :=
  ⟨(source.indexed position).1, (source.indexed position).2.1, ⟨position, rfl, rfl⟩⟩

theorem indexAddress_exact (address : (sort : J.Obj) × (degree : Nat) × source.body.IndexLaw sort degree) :
    source.indexAddress address.2.2.val = address := by
  rcases address with ⟨_, _, ⟨position, sort, degree⟩⟩
  cases sort
  cases degree
  rfl

theorem index_preserved (position : Position.{m} source.indexCount) :
    source.body.index (source.indexAddress position).2.2 = (source.indexed position).2.2 :=
  rfl

theorem cell_preserved (position : Position.{m} source.cellCount) :
    source.body.identity position = source.cells position :=
  rfl

def indexCover : FiniteNamedCompiler.Cover ((sort : J.Obj) × (degree : Nat) × source.body.IndexLaw sort degree) where
  entries := List.ofFn fun i => source.indexAddress (ULift.up i)
  covers address := List.mem_ofFn.mpr ⟨address.2.2.val.down, source.indexAddress_exact address⟩

/-- All enumerations for header roots, nested branch and slot
    families, and both kinds of laws are generated from the source. -/
def layouts : WrittenLayouts source.body where
  roots := Layout.ordinal roots
  binders root := (header.declarations root).layouts
  indices := source.indexCover
  cells := cover (Layout.ordinal source.cellCount)

/-- Execute the finite independent-source compiler, including signed
    cell checks and local guard derivation, with the generated lists. -/
def compile (C : DiagramChain.{m,m,m,m} S J) (sorts : Names SortLabel J.Obj)
    (sortEq : DecidableEq J.Obj) (arrows : ∀ i k, DecidableEq (J.Hom i k)) :
    Option (AppendConstruction.AdaptiveSequential.Compiled C sorts sortEq source.body) :=
  source.layouts.compile C sorts sortEq arrows

/-- Agreement includes rejection and the literal compiled body,
    scope and guards of the ordinary adaptive compiler. -/
theorem compile_exact (C : DiagramChain.{m,m,m,m} S J) (sorts : Names SortLabel J.Obj)
    (sortEq : DecidableEq J.Obj) (arrows : ∀ i k, DecidableEq (J.Hom i k)) :
    source.compile C sorts sortEq arrows =
      AppendConstruction.AdaptiveSequential.check source.body C sorts sortEq :=
  source.layouts.compile_exact C sorts sortEq arrows

end Source

section OrdinalNames

/-- The printed ordinal itself names a declaration. Out-of-range
    labels are rejected without a caller-supplied name table. -/
def ordinalNames (count : Nat) : Names (ULift.{m,0} Nat) (Position.{m} count) where
  lookup name := if bound : name.down < count then some ⟨⟨name.down, bound⟩⟩ else none
  denotes name position := name.down = position.down.val
  exact name position := by
    change (if bound : name.down < count then some (ULift.up (⟨name.down, bound⟩ : Fin count)) else none) =
      some position ↔ name.down = position.down.val
    split
    · rename_i bound
      constructor
      · intro same
        exact congrArg (fun value : Position count => value.down.val) (Option.some.inj same)
      · intro same
        exact congrArg some (congrArg ULift.up (Fin.ext same))
    · rename_i impossible
      constructor
      · intro same
        cases same
      · intro same
        exact (impossible (same.symm ▸ position.down.isLt)).elim

end OrdinalNames

namespace Example

open ConstructorCharts

private abbrev sorts := UnboundedProfile.sorts
private abbrev chain := UnboundedProfile.chain

private def namesForSort : Names Unit sorts.Obj where
  lookup _ := some ()
  denotes _ sort := () = sort
  exact _ _ := ⟨Option.some.inj, congrArg some⟩

private def unused {A : Type} : Names Unit A where
  lookup _ := none
  denotes _ _ := False
  exact _ _ := by simp

private def sortEq : DecidableEq sorts.Obj := inferInstanceAs (DecidableEq Unit)
private def arrowEq (a b : sorts.Obj) : DecidableEq (sorts.Hom a b) := inferInstanceAs (DecidableEq Unit)

private def fixtureHeader : Header Unit Unit Unit (ULift Nat) 3 where
  names := ordinalNames 3
  declarations root := .result unused (.literal () (if root.down.val = 2 then 1 else 0))

private def pointName (number : Nat) : Table.HeadName (RootLabel := ULift Nat) (Token := Unit) :=
  (ULift.up number, [])

private def point (number : Nat) : Term (J := sorts) fixtureHeader.table :=
  .call (pointName number) (fun _ address => address.elim)

private def zeroLaw : Equation (J := sorts) fixtureHeader.table () 0 where
  subject := pointName 0
  observe := ⟨(), 0, (), Fin.elim0⟩
  names _ := unused
  rhs _ := point 0

private def connectingCell (right : Nat) : Cell (J := sorts) fixtureHeader.table where
  subject := pointName 2
  dimension := 0
  names _ := unused
  endpoint _ side := point (if side then right else 0)

private def source (right : Nat) : Source (J := sorts) fixtureHeader where
  arguments _ := .empty
  indexCount := 1
  indexed _ := ⟨(), 0, zeroLaw⟩
  cellCount := 1
  cells _ := connectingCell right

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- The point equation and the path between the two named point
    constructors both reach the actual executable success branch. -/
theorem accepts_two_points_and_path :
    ((source 1).compile chain namesForSort sortEq arrowEq).isSome := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- Replacing only the positive endpoint by the 1-dimensional
    constructor requires a 0-cube and is rejected by that same run. -/
theorem rejects_wrong_endpoint :
    (source 2).compile chain namesForSort sortEq arrowEq = none := by rfl

private def earlier : Names Unit ((PEmpty : Type) ⊕ Position 1) where
  lookup _ := some (.inr (ULift.up 0))
  denotes _ picked := Sum.inr (ULift.up 0) = picked
  exact _ _ := ⟨Option.some.inj, congrArg some⟩

private def dependentHeader : Header Unit Unit (ULift Nat) (ULift Nat) 1 where
  names := ordinalNames 1
  declarations _ := .external 2 (ordinalNames 2) fun branch =>
    .product 1 unused (fun _ => .literal () branch.down.val)
      (.result earlier (.fromArgument () 1))

private def dependentSource : Source (J := sorts) dependentHeader where
  arguments _ := .extend .empty unused (fun _ => none)
  indexCount := 0
  indexed position := position.down.elim0
  cellCount := 0
  cells position := position.down.elim0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- The selected external branch supplies a different retained
    degree. Its result is computed by the same written reference to
    the earlier argument, after exact finite checking of the source. -/
theorem reads_dependent_branch_profiles :
    (dependentSource.compile chain namesForSort sortEq arrowEq).map (fun accepted =>
      [0, 1].map fun branch =>
        ((accepted.headers.names.lookup (ULift.up 0, [ULift.up branch])).map fun head =>
          (accepted.headers.signature.head head).cube)) =
      some [some 1, some 2] := by rfl

end Example

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.OrdinalRawCompiler
