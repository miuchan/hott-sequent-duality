import CubicalSignatureFiniteDeclarations

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.FiniteDeclarations

open ConstructorOperands HeadResolution
open RawBoundary (LawReader)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sortNames : Names J.Obj} {written : DeclarationCompiler.Table.{m}}

private def unrestricted (sig : Signature J) : (arity : Arity J) → Signature.Context sig arity
  | .empty => .empty
  | .extend prior _ _ _ => .extend (unrestricted sig prior) (fun _ => none)

private theorem no_guard (sig : Signature J) (arity : Arity J) : (unrestricted sig arity).Guard → False := by
  induction arity with
  | empty => exact PEmpty.elim
  | extend prior I sorts cubes old =>
    rintro (previous | added)
    · exact old previous
    · cases added.property

namespace Module

variable (compiled : Module sortNames written)

def unrestrictedDomains : Signature.Domains compiled.signature.lower where
  context op := unrestricted compiled.signature.lower (compiled.signature.lower.head op).inputs

/-- In this subclass the only source premises for expressions are
    their named, sorted recursive readings. -/
theorem license {scope : DemandScope.{m,m,m} J} {i d}
    (code : Signature.Code compiled.signature.lower scope i d)
    (known : DemandTest (compiled.signature.lower.profile C) scope → Prop) :
    code.Licensed compiled.unrestrictedDomains C known := by
  induction code with
  | var x => exact .var x
  | restrict sub _ child => exact .restrict sub child
  | project arrow _ child => exact .project arrow child
  | apply op args children => exact .apply op args children (fun guard => (no_guard _ _ guard).elim)

variable (decideSort : DecidableEq J.Obj)

/-- The boundary compiler resolves lexical positions by the generated
    layout. A nested constructor obtains its operand certificate by
    checking every retained position of the actual resolved operation. -/
def lawReader : LawReader (C := C) compiled.unrestrictedDomains compiled.registry where
  variables op := (compiled.positions op).names
  supplier _ :=
    { decideSort := decideSort
      call := fun op _ attempts =>
        match (compiled.positions op).all (fun address => (attempts address).isSome) (fun _ => inferInstance) with
        | .isFalse _ => none
        | .isTrue operands => some ⟨operands, fun guard => (no_guard _ _ guard).elim⟩ }

theorem lawReader_complete (op : compiled.signature.lower.Operation) :
    let reader := compiled.lawReader (C := C) decideSort
    RawBoundary.Supplier.Complete (reader.variables op) compiled.unrestrictedDomains
      (RawBoundary.Available (C := C) compiled.unrestrictedDomains op) (reader.supplier op) := by
  dsimp only [lawReader]
  intro invoked raw attempts evidence
  obtain ⟨proof⟩ := evidence
  dsimp only [RawBoundary.Supplier.call]
  cases (compiled.positions invoked).all (fun slot => (attempts slot).isSome) (fun _ => inferInstance) with
  | isTrue accepted => exact ⟨_, rfl⟩
  | isFalse denied => exact (denied proof.operands).elim

end Module

section LawTable

variable (compiled : Module sortNames written)

/-- A written index equation retains its explicitly declared result. -/
structure IndexLaw where
  sort : J.Obj
  cube : Nat
  statement : RawBoundary.IndexEquation compiled.registry sort cube

structure CellLaw where
  dimension : Nat
  statement : RawBoundary.Identity compiled.registry dimension

structure LawTable where
  indices : Nat
  index : Fin indices → IndexLaw compiled
  cells : Nat
  cell : Fin cells → CellLaw compiled

namespace LawTable

variable {compiled} (laws : LawTable compiled)

def raw : RawBoundary.Presentation compiled.registry where
  IndexLaw i d := ULift.{m,0} {slot : Fin laws.indices // (laws.index slot).sort = i ∧ (laws.index slot).cube = d}
  index position := by
    obtain ⟨slot, sort, cube⟩ := position.down
    cases sort
    cases cube
    exact (laws.index slot).statement
  Cell := ULift.{m,0} (Fin laws.cells)
  dimension cell := (laws.cell cell.down).dimension
  boundary cell := (laws.cell cell.down).statement

variable (decideSort : DecidableEq J.Obj)

abbrev Evidence := laws.raw.Certified compiled.unrestrictedDomains (compiled.lawReader (C := C) decideSort)

/-- All law declarations are checked with the actual operation registry
    and the generated lexical and operand readers. -/
def check : Option (laws.Evidence (C := C) decideSort) := do
  let domains := compiled.unrestrictedDomains
  let reader := compiled.lawReader (C := C) decideSort
  let indices ← Finite.tables laws.indices fun slot => (laws.index slot).statement.check domains reader
  let cells ← Finite.tables laws.cells fun slot => (laws.cell slot).statement.check domains reader
  let liftIndex : ∀ {i d} (slot : laws.raw.IndexLaw i d), RawBoundary.IndexEquation.Certified
      domains reader (laws.raw.index slot) := by
    intro i d slot
    rcases slot with ⟨⟨k, agrees, dimension⟩⟩
    cases agrees
    cases dimension
    exact indices k
  return ⟨liftIndex, fun cell => cells cell.down⟩

private theorem finite_success {n : Nat} {A : Fin n → Type (m+1)}
    (attempts : ∀ i, Option (A i)) :
    (∃ accepted, Finite.tables n attempts = some accepted) ↔ ∀ i, (attempts i).isSome := by
  constructor
  · rintro ⟨table, valid⟩ slot
    exact Option.isSome_of_eq_some ((Finite.tables_eq_some _ _ _).mp valid slot)
  · intro valid
    let entries := fun slot => (attempts slot).get (valid slot)
    exact ⟨entries, (Finite.tables_eq_some _ _ _).mpr fun slot => (Option.some_get (valid slot)).symm⟩

/-- Compiling the entire law table succeeds exactly when every written
    index law and identity declaration passes its own source judgement. -/
theorem check_success_iff :
    (∃ accepted, laws.check (C := C) decideSort = some accepted) ↔
      (∀ slot, ((laws.index slot).statement.check compiled.unrestrictedDomains (compiled.lawReader (C := C) decideSort)).isSome) ∧
      (∀ slot, ((laws.cell slot).statement.check compiled.unrestrictedDomains (compiled.lawReader (C := C) decideSort)).isSome) := by
  unfold check
  constructor
  · rintro ⟨accepted, parsed⟩
    obtain ⟨indices, checked, rest⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨cells, checkedCells, _⟩ := Option.bind_eq_some_iff.mp rest
    exact ⟨(finite_success _).mp ⟨indices, checked⟩, (finite_success _).mp ⟨cells, checkedCells⟩⟩
  · rintro ⟨indices, cells⟩
    obtain ⟨indexed, wrote⟩ := (finite_success _).mpr indices
    obtain ⟨higher, wroteCells⟩ := (finite_success _).mpr cells
    dsimp only
    rw [wrote, wroteCells]
    exact ⟨_, rfl⟩

/-- The source premises for the entire table require exact sort and
    cube checks and recursive source readings, including both written
    endpoints. The generated unguarded domains supply licensing. -/
def WellFormed : Prop :=
  let reader := compiled.lawReader (C := C) decideSort
  (∀ slot,
    let entry := laws.index slot
    ∃ op : RawBoundary.Resolved compiled.registry entry.statement.head entry.statement.tape,
      ∃ code : Signature.Code compiled.signature.lower (compiled.signature.lower.head op.val).inputs.scope entry.sort entry.cube,
        RawBoundary.Reads (reader.variables op.val) (entry.statement.result op) code) ∧
  (∀ slot,
    let entry := laws.cell slot
    ∃ op : RawBoundary.Resolved compiled.registry entry.statement.head entry.statement.tape,
      (compiled.signature.lower.head op.val).cube = entry.dimension + 1 ∧
      ∀ side, ∃ code : Signature.Code compiled.signature.lower (compiled.signature.lower.head op.val).inputs.scope
          (compiled.signature.lower.head op.val).sort entry.dimension,
        RawBoundary.Reads (reader.variables op.val) (entry.statement.endpoint side op) code)

private theorem some_iff_exists {A : Type (m+1)} (attempt : Option A) :
    attempt.isSome ↔ ∃ x, attempt = some x := by
  cases attempt <;> simp

theorem check_iff :
    (∃ accepted, laws.check (C := C) decideSort = some accepted) ↔ laws.WellFormed (C := C) decideSort := by
  unfold WellFormed
  refine (laws.check_success_iff (C := C) decideSort).trans ?_
  constructor
  · rintro ⟨indices, cells⟩
    constructor
    · intro slot
      obtain ⟨head, code, read, _⟩ := ((laws.index slot).statement.check_iff _ _ (compiled.lawReader_complete (C := C) decideSort)).mp
        ((some_iff_exists _).mp (indices slot))
      exact ⟨head, code, read⟩
    · intro slot
      obtain ⟨head, dimension, endpoints⟩ := ((laws.cell slot).statement.check_iff _ _
        (compiled.lawReader_complete (C := C) decideSort)).mp ((some_iff_exists _).mp (cells slot))
      exact ⟨head, dimension, fun side => by obtain ⟨code, read, _⟩ := endpoints side; exact ⟨code, read⟩⟩
  · rintro ⟨indices, cells⟩
    constructor
    · intro slot
      obtain ⟨head, code, read⟩ := indices slot
      exact (some_iff_exists _).mpr (((laws.index slot).statement.check_iff _ _
        (compiled.lawReader_complete (C := C) decideSort)).mpr ⟨head, code, read, compiled.license code _⟩)
    · intro slot
      obtain ⟨head, dimension, endpoints⟩ := cells slot
      exact (some_iff_exists _).mpr (((laws.cell slot).statement.check_iff _ _
        (compiled.lawReader_complete (C := C) decideSort)).mpr ⟨head, dimension, fun side => by
          obtain ⟨code, read⟩ := endpoints side
          exact ⟨code, read, compiled.license code _⟩⟩)

end LawTable
end LawTable

section WholeSource

variable (sortNames written) (support : ∀ root, FiniteBinders (written.declare root))
  (decideSort : DecidableEq J.Obj) (laws : (compiled : Module sortNames written) → LawTable compiled)

/-- Both passes use data from the same written declarations.
    A bad constructor table prevents any body or boundary checks. -/
def checkSource : Option ((heads : Module sortNames written) × (laws heads).Evidence (C := C) decideSort) := do
  let heads ← checkModule sortNames written support
  let body ← (laws heads).check (C := C) decideSort
  return ⟨heads, body⟩

theorem checkSource_iff :
    (∃ checked, checkSource (C := C) sortNames written support decideSort laws = some checked) ↔
      ∃ heads, checkModule sortNames written support = some heads ∧ (laws heads).WellFormed (C := C) decideSort := by
  unfold checkSource
  constructor
  · rintro ⟨checked, parsed⟩
    obtain ⟨heads, declarations, rest⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨body, lawsRead, _⟩ := Option.bind_eq_some_iff.mp rest
    exact ⟨heads, declarations, ((laws heads).check_iff (C := C) decideSort).mp ⟨body, lawsRead⟩⟩
  · rintro ⟨heads, declarations, wellFormed⟩
    obtain ⟨body, lawsRead⟩ := ((laws heads).check_iff (C := C) decideSort).mpr wellFormed
    exact ⟨⟨heads, body⟩, Option.bind_eq_some_iff.mpr ⟨heads, declarations,
      Option.bind_eq_some_iff.mpr ⟨body, lawsRead, rfl⟩⟩⟩

end WholeSource

namespace Examples

open DeclarationCompiler (Written)

private def sortReader : Names UnboundedProfile.sorts.Obj where
  read token := if token = 42 then some () else none
  denotes token _ := token = 42
  exact_read token sort := by cases sort; by_cases same : token = 42 <;> simp [same]

private def sortDecision : DecidableEq UnboundedProfile.sorts.Obj := show DecidableEq Unit from inferInstance

private def unary : Written.{0} := .small 42 0 (.result 42 0)

private def alternative (selected : ULift (Fin 2)) : Written.{0} :=
  if selected.down.val = 0 then .product (ULift (Fin 2)) (fun _ => 42) (fun _ => 0) (.result 42 1)
  else unary

private def branching : Written.{0} := .external (ULift (Fin 2)) (Layout.ordinal 2).names alternative

private def source : DeclarationCompiler.Table.{0} where
  count := 2
  name := Fin.cases 7 (fun _ => 11)
  declare := Fin.cases unary (fun _ => branching)

private def alternativeFinite (selected : ULift (Fin 2)) : FiniteBinders (alternative selected) := by
  unfold alternative
  split
  · exact .product (Layout.ordinal 2) .result
  · exact .small .result

private def supported (root : Fin source.count) : FiniteBinders (source.declare root) :=
  Fin.cases (motive := fun root : Fin 2 => FiniteBinders (source.declare root)) (.small .result)
    (fun _ => .external (Layout.ordinal 2) alternativeFinite) root

private def laws (branch variableToken : Nat) (heads : Module sortReader source) : LawTable heads where
  indices := 0
  index := Fin.elim0
  cells := 1
  cell _ := ⟨0, ⟨11, [branch], fun side _ => .call 7 [] (fun _ _ => .var (if side then 1 else variableToken))⟩⟩

private def result (branch variableToken : Nat) :=
  checkSource (C := UnboundedProfile.chain) sortReader source supported sortDecision (laws branch variableToken)

private theorem positive : (result 0 0).isSome := by decide

private abbrev accepted := (result 0 0).get positive

private abbrev namedCell : (laws 0 0 accepted.1).raw.Cell := ULift.up ⟨0, by change 0 < 1; decide⟩

/-- The first branch is a two-slot identity constructor. Its actual
    endpoints are nested calls of the ordinary unary constructor. -/
theorem nested_law_checked : (result 0 0).isSome ∧
    (accepted.1.positions (accepted.2.lower.cell namedCell)).size = 2 :=
  ⟨positive, rfl⟩

/-- Changing only the tape chooses a point branch, so the identity law
    is refused. A nonexistent variable position in a nested operand is
    likewise refused by the generated lexical and operand readers. -/
theorem invalid_sources_rejected : result 1 0 = none ∧ result 0 2 = none :=
  ⟨rfl, rfl⟩

theorem canonical_written_nested_endpoint (base : Diagram UnboundedProfile.sorts) (side : Bool)
    (row : (accepted.2.lower.model UnboundedProfile.chain base).Row (accepted.2.lower.cell namedCell)) :
    let cert := accepted.2.cells namedCell
    let reader := accepted.1.lawReader (C := UnboundedProfile.chain) sortDecision
    let endpoint := (cert.endpoints side).code
    RawBoundary.Reads (reader.variables cert.operation.val)
      (((laws 0 0 accepted.1).raw.boundary namedCell).endpoint side cert.operation) endpoint ∧
    DemandTerm.Eval (accepted.2.lower.model UnboundedProfile.chain base)
      (fun slot => (accepted.2.lower.model UnboundedProfile.chain base).input row slot) (endpoint.lower UnboundedProfile.chain)
      (Presheaf.restrict _ ((accepted.2.lower.model UnboundedProfile.chain base).output row) (cert.lower.face side)) :=
  accepted.2.canonical_written_endpoint base namedCell side row

end Examples

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.FiniteDeclarations
