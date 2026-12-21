import CubicalSignatureGuardTransitivity
import CubicalSignatureSymmetricGuards

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.TransitiveGuards

open ConstructorOperands HeadResolution
open ComputedGuards (SignatureDomains Symbols Support)
open FiniteDeclarations (Module LawTable)
open RawComputedDomains (Source ScopedSource)

universe m

section Compiler

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sortNames : Names J.Obj} {header : DeclarationCompiler.Table.{m}}
  {heads : Module sortNames header} (declared : SignatureDomains heads) (symbols : Symbols heads.signature)

abbrev Known {arity} {ctx : Signature.Context heads.signature.lower arity} (support : Support ctx)
    (test : DemandTest (heads.signature.lower.profile C) arity.scope) :=
  GuardTransitivity.Known support.tests test

def decides {arity} {ctx : Signature.Context heads.signature.lower arity} (support : Support ctx)
    (test : DemandTest (heads.signature.lower.profile C) arity.scope) : Decidable (Known support test) :=
  GuardTransitivity.decideKnown support.tests
    (DemandComparison.decideTest heads.positions support.positions symbols.operations symbols.sorts symbols.arrows) test

theorem known_entails {arity} {ctx : Signature.Context heads.signature.lower arity} (support : Support ctx)
    {test : DemandTest (heads.signature.lower.profile C) arity.scope} (available : Known support test) :
    DemandTest.Entails (declared.domains.templates C) (RawBoundary.DecodedTyping.InPrefix (C := C) ctx) test :=
  GuardTransitivity.entails_of support.tests (fun premise present => (support.mem_tests premise).mp present) available

/-- At a computed index use precisely the equality paths from the
    earlier declared prefix. -/
def ContextTyped : ∀ {arity} {ctx : Signature.Context heads.signature.lower arity}, Support ctx → Prop
  | _, _, .empty => True
  | _, _, .extend (fibres := fields) prior _ =>
    ContextTyped prior ∧ ∀ slot : {slot // (fields slot).isSome},
      ((fields slot.val).get slot.property).expected.Licensed declared.domains C (Known prior)

def checkContext : ∀ {arity} {ctx : Signature.Context heads.signature.lower arity} (support : Support ctx),
    Decidable (ContextTyped (C := C) declared support)
  | _, _, .empty => .isTrue trivial
  | _, _, .extend (fibres := fields) prior group =>
    letI _base := checkContext prior
    letI _fields : Decidable (∀ slot : {slot // (fields slot).isSome},
        ((fields slot.val).get slot.property).expected.Licensed declared.domains C (Known prior)) :=
      match group.all (fun tag => ∀ guarded : (fields tag).isSome,
        ((fields tag).get guarded).expected.Licensed declared.domains C (Known prior))
        (fun tag => if guarded : (fields tag).isSome then
          match ComputedGuards.license declared _ (decides symbols prior) ((fields tag).get guarded).expected with
          | .isTrue good => .isTrue fun _ => good
          | .isFalse bad => .isFalse fun any => bad (any guarded)
        else .isTrue fun contradiction => (guarded contradiction).elim) with
      | .isTrue yes => .isTrue fun slot => yes slot.val slot.property
      | .isFalse no => .isFalse fun yes => no fun tag guarded => yes ⟨tag, guarded⟩
    inferInstanceAs (Decidable (_ ∧ _))

/-- A licensed computed index is total in every full model at every
    valid input of its earlier context. -/
theorem index_total {arity} {ctx : Signature.Context heads.signature.lower arity} (support : Support ctx)
    {i d} (term : Signature.Code heads.signature.lower arity.scope i d)
    (typed : term.Licensed declared.domains C (Known support))
    {Y : Diagram.{m,m,m} J}
    (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (heads.signature.lower.profile C) Y)
    (full : LedgerIteration.FullTarget records (declared.domains.templates C)) (env : arity.scope.Env Y)
    (valid : ctx.Valid records env) : ∃ result, DemandTerm.Eval records env (term.lower C) result := by
  apply DemandTerm.Licensed.evaluate full env _ (Signature.Code.Licensed.lower declared.domains typed (fun _ p => p))
  intro test guard
  apply (known_entails declared support guard).sound full env
  rintro _ ⟨label, rfl⟩
  exact ((ctx.valid_iff_checks records full.functional env).mp valid) label

abbrev Own (op : heads.signature.lower.Operation) := Known (C := C) (declared.finite op)

def supplier (caller : heads.signature.lower.Operation) :
    RawBoundary.Supplier (registry := heads.registry) (heads.positions caller).names declared.domains (Own (C := C) declared caller) where
  decideSort := symbols.sorts
  call op _ attempts :=
    match (heads.positions op).all (fun slot => (attempts slot).isSome) (fun _ => inferInstance) with
    | .isFalse _ => none
    | .isTrue defined =>
      let required := fun guard => ((declared.domains.context op).test C guard).substitutePositive
        (fun slot => ((attempts slot).get (defined slot)).code.lower C)
      match (declared.finite op).all (fun guard => Own (C := C) declared caller (required guard))
          (fun guard => decides symbols (declared.finite caller) (required guard)) with
      | .isFalse _ => none
      | .isTrue checked => some ⟨defined, checked⟩

theorem supplier_complete (caller : heads.signature.lower.Operation) :
    RawBoundary.Supplier.Complete (heads.positions caller).names declared.domains (Own (C := C) declared caller)
      (supplier (C := C) declared symbols caller) := by
  intro op raw attempts evidence
  obtain ⟨admitted⟩ := evidence
  dsimp only [supplier, RawBoundary.Supplier.call]
  cases (heads.positions op).all (fun slot => (attempts slot).isSome) (fun _ => inferInstance) with
  | isFalse missing => exact (missing admitted.operands).elim
  | isTrue defined =>
    let required := fun guard => ((declared.domains.context op).test C guard).substitutePositive
      (fun slot => ((attempts slot).get (defined slot)).code.lower C)
    change ∃ found, (match (declared.finite op).all (fun guard => Own (C := C) declared caller (required guard))
        (fun guard => decides symbols (declared.finite caller) (required guard)) with
      | .isFalse _ => none
      | .isTrue checks => some (⟨defined, checks⟩ : RawBoundary.CallEvidence _ _ _ raw attempts)) = some found
    cases (declared.finite op).all (fun guard => Own (C := C) declared caller (required guard))
        (fun guard => decides symbols (declared.finite caller) (required guard)) with
    | isFalse failed => exact (failed admitted.admitted).elim
    | isTrue checked => exact ⟨_, rfl⟩

theorem raw_check_iff (caller : heads.signature.lower.Operation) (i : J.Obj) (d : Nat)
    (raw : RawBoundary.Raw heads.registry (heads.signature.lower.head caller).inputs.scope) :
    (∃ verified, RawBoundary.check (heads.positions caller).names declared.domains (Own (C := C) declared caller)
        (supplier (C := C) declared symbols caller) raw i d = some verified) ↔
      ∃ code : Signature.Code heads.signature.lower (heads.signature.lower.head caller).inputs.scope i d,
        RawBoundary.Reads (heads.positions caller).names raw code ∧ code.Licensed declared.domains C (Own (C := C) declared caller) :=
  RawBoundary.check_iff _ _ _ _ (supplier_complete (C := C) declared symbols caller) _ _ _

private theorem widen {scope : DemandScope.{m,m,m} J} {i d}
    {code : Signature.Code heads.signature.lower scope i d}
    {first next : DemandTest (heads.signature.lower.profile C) scope → Prop}
    (checked : code.Licensed declared.domains C first) (transport : ∀ query, first query → next query) :
    code.Licensed declared.domains C next := by
  induction checked with
  | var name => exact .var name
  | restrict sub _ read => exact .restrict sub read
  | project arrow _ read => exact .project arrow read
  | apply op slots _ guards reads => exact .apply op slots reads (fun guard => transport _ (guards guard))

theorem licensed {op : heads.signature.lower.Operation} {i d}
    {code : Signature.Code heads.signature.lower (heads.signature.lower.head op).inputs.scope i d}
    (accepted : code.Licensed declared.domains C (Own (C := C) declared op)) :
    code.Licensed declared.domains C (DemandTest.Entails (declared.domains.templates C)
      (RawBoundary.Available (C := C) declared.domains op)) :=
  widen declared accepted (fun _ proof => known_entails declared (declared.finite op) proof)

section Rules

structure IndexRead {i d} (raw : RawBoundary.IndexEquation heads.registry i d) where
  op : RawBoundary.Resolved heads.registry raw.head raw.tape
  result : RawBoundary.Checked (heads.positions op.val).names declared.domains (Own (C := C) declared op.val)
    (raw.result op) i d

def checkIndex {i d} (raw : RawBoundary.IndexEquation heads.registry i d) : Option (IndexRead (C := C) declared raw) :=
  match heads.registry.check raw.head raw.tape with
  | none => none
  | some op =>
    (RawBoundary.check (heads.positions op.val).names declared.domains (Own (C := C) declared op.val)
      (supplier (C := C) declared symbols op.val) (raw.result op) i d).map (fun result => ⟨op, result⟩)

def IndexRead.lower {i d} {raw : RawBoundary.IndexEquation heads.registry i d} (read : IndexRead (C := C) declared raw) :
    Signature.Equation heads.signature.lower i d :=
  ⟨read.op.val, raw.face read.op, raw.projection read.op, read.result.code⟩

structure CellRead {d} (raw : RawBoundary.Identity heads.registry d) where
  op : RawBoundary.Resolved heads.registry raw.head raw.tape
  dimension : (heads.signature.lower.head op.val).cube = d + 1
  endpoints : ∀ side, RawBoundary.Checked (heads.positions op.val).names declared.domains (Own (C := C) declared op.val)
    (raw.endpoint side op) (heads.signature.lower.head op.val).sort d

def checkCell {d} (raw : RawBoundary.Identity heads.registry d) : Option (CellRead (C := C) declared raw) :=
  match heads.registry.check raw.head raw.tape with
  | none => none
  | some op =>
    if needed : (heads.signature.lower.head op.val).cube = d + 1 then do
      let verify := fun side => RawBoundary.check (heads.positions op.val).names declared.domains (Own (C := C) declared op.val)
        (supplier (C := C) declared symbols op.val) (raw.endpoint side op) (heads.signature.lower.head op.val).sort d
      let first ← verify false
      let next ← verify true
      return ⟨op, needed, fun | false => first | true => next⟩
    else none

def CellRead.lower {d} {raw : RawBoundary.Identity heads.registry d} (read : CellRead (C := C) declared raw) :
    Signature.IdentityConstructor heads.signature.lower read.op.val d :=
  ⟨read.dimension, fun side => (read.endpoints side).code⟩

private theorem resolved {head : Nat} {tape : List Nat} (found : RawBoundary.Resolved heads.registry head tape) :
    heads.registry.check head tape = some found := by
  unfold Registry.check
  refine Option.map_eq_some_iff.mpr ⟨⟨heads.signature.decode found.val, found.property⟩, ?_, ?_⟩
  · exact (Option.attachWith_eq_some_iff _).mpr ((heads.registry.lookup_iff _ _ _).mpr found.property)
  · exact Subtype.ext (heads.signature.encode_decode found.val)

private theorem index_found {i d} {raw : RawBoundary.IndexEquation heads.registry i d}
    (read : IndexRead (C := C) declared raw) : ∃ parsed, checkIndex (C := C) declared symbols raw = some parsed := by
  obtain ⟨accepted, found, _⟩ := RawBoundary.check_of_reads _ _ _ _
    (supplier_complete (C := C) declared symbols read.op.val) read.result.source read.result.typed
  unfold checkIndex
  rw [resolved read.op]
  change ∃ parsed, (RawBoundary.check (heads.positions read.op.val).names declared.domains (Own (C := C) declared read.op.val)
    (supplier (C := C) declared symbols read.op.val) (raw.result read.op) i d).map _ = some parsed
  rw [found]
  exact ⟨_, rfl⟩

private theorem cell_found {d} {raw : RawBoundary.Identity heads.registry d}
    (read : CellRead (C := C) declared raw) : ∃ parsed, checkCell (C := C) declared symbols raw = some parsed := by
  have verified (side : Bool) : ∃ accepted, RawBoundary.check (heads.positions read.op.val).names declared.domains
      (Own (C := C) declared read.op.val) (supplier (C := C) declared symbols read.op.val) (raw.endpoint side read.op)
        (heads.signature.lower.head read.op.val).sort d = some accepted :=
    (raw_check_iff (C := C) declared symbols read.op.val _ _ (raw.endpoint side read.op)).mpr
    ⟨(read.endpoints side).code, (read.endpoints side).source, (read.endpoints side).typed⟩
  obtain ⟨first, acceptedFirst⟩ := verified false
  obtain ⟨next, acceptedNext⟩ := verified true
  unfold checkCell
  rw [resolved read.op]
  simp only [dite_eq_left read.dimension]
  rw [acceptedFirst, acceptedNext]
  exact ⟨_, rfl⟩

end Rules

section Program

variable (written : Source (heads := heads))

structure Checked where
  resolved : ScopedSource written
  contexts : ∀ op, ContextTyped (C := C) resolved.domains (resolved.domains.finite op)
  index : ∀ slot, IndexRead (C := C) resolved.domains (written.laws.index slot).statement
  boundary : ∀ slot, CellRead (C := C) resolved.domains (written.laws.cell slot).statement

/-- Resolve the original index expressions, then check all contexts
    and all written laws using typed finite equality paths. -/
def checkSource (operationOrder : Layout heads.signature.lower.Operation) : Option (Checked (C := C) written) := do
  let resolved ← RawComputedDomains.scopeSource (C := C) symbols written operationOrder
  match operationOrder.all (fun op => ContextTyped (C := C) resolved.domains (resolved.domains.finite op))
      (fun op => checkContext resolved.domains symbols (resolved.domains.finite op)) with
  | .isFalse _ => none
  | .isTrue contexts => do
    let indices ← Finite.tables written.laws.indices fun i => checkIndex (C := C) resolved.domains symbols (written.laws.index i).statement
    let cells ← Finite.tables written.laws.cells fun i => checkCell (C := C) resolved.domains symbols (written.laws.cell i).statement
    return ⟨resolved, contexts, indices, cells⟩

private theorem collect_from {n : Nat} {Entry : Fin n → Type (m+1)}
    (attempt : ∀ i, Option (Entry i)) (available : ∀ i, ∃ found, attempt i = some found) :
    ∃ found, Finite.tables n attempt = some found := by
  have defined i : (attempt i).isSome := by
    obtain ⟨_, seen⟩ := available i
    exact Option.isSome_of_eq_some seen
  let actual := fun i => (attempt i).get (defined i)
  exact ⟨actual, (Finite.tables_eq_some n attempt actual).mpr (fun i => (Option.some_get (defined i)).symm)⟩

/-- After source scoping, the complete finite table is accepted exactly
    for the stated transitive prefix and raw-law judgements. -/
theorem checkSource_iff (operationOrder : Layout heads.signature.lower.Operation) :
    (∃ accepted, checkSource (C := C) symbols written operationOrder = some accepted) ↔
      ∃ resolved, RawComputedDomains.scopeSource (C := C) symbols written operationOrder = some resolved ∧
        (∀ op, ContextTyped (C := C) resolved.domains (resolved.domains.finite op)) ∧
        (∀ slot, Nonempty (IndexRead (C := C) resolved.domains (written.laws.index slot).statement)) ∧
        (∀ slot, Nonempty (CellRead (C := C) resolved.domains (written.laws.cell slot).statement)) := by
  constructor
  · rintro ⟨accepted, found⟩
    unfold checkSource at found
    obtain ⟨resolved, sourceRead, rest⟩ := Option.bind_eq_some_iff.mp found
    have align : accepted.resolved = resolved := by
      cases decision : operationOrder.all (fun op => ContextTyped (C := C) resolved.domains (resolved.domains.finite op))
        (fun op => checkContext resolved.domains symbols (resolved.domains.finite op)) with
      | isFalse _ =>
        rw [decision] at rest
        cases rest
      | isTrue ready =>
        rw [decision] at rest
        obtain ⟨indices, _, more⟩ := Option.bind_eq_some_iff.mp rest
        obtain ⟨cells, _, exactRead⟩ := Option.bind_eq_some_iff.mp more
        exact congrArg Checked.resolved (Option.some.inj exactRead).symm
    exact ⟨accepted.resolved, align.symm ▸ sourceRead, accepted.contexts, fun slot => ⟨accepted.index slot⟩,
      fun slot => ⟨accepted.boundary slot⟩⟩
  · rintro ⟨resolved, sourceRead, contexts, index, boundary⟩
    have indexFound (slot : Fin written.laws.indices) : ∃ parsed,
        checkIndex (C := C) resolved.domains symbols (written.laws.index slot).statement = some parsed := by
      obtain ⟨parsed⟩ := index slot
      exact index_found resolved.domains symbols parsed
    have cellFound (slot : Fin written.laws.cells) : ∃ parsed,
        checkCell (C := C) resolved.domains symbols (written.laws.cell slot).statement = some parsed := by
      obtain ⟨parsed⟩ := boundary slot
      exact cell_found resolved.domains symbols parsed
    obtain ⟨indices, readIndices⟩ := collect_from _ indexFound
    obtain ⟨cells, readCells⟩ := collect_from _ cellFound
    unfold checkSource
    rw [sourceRead]
    simp only [Option.bind_eq_bind, Option.bind]
    cases operationOrder.all (fun op => ContextTyped (C := C) resolved.domains (resolved.domains.finite op))
        (fun op => checkContext resolved.domains symbols (resolved.domains.finite op)) with
    | isFalse rejected => exact (rejected contexts).elim
    | isTrue accepted =>
      rw [readIndices, readCells]
      exact ⟨_, rfl⟩

namespace Checked

variable {written} (accepted : Checked (C := C) written)

def lower : heads.signature.lower.Presentation where
  domains := accepted.resolved.domains.domains
  IndexLaw := written.laws.raw.IndexLaw
  indexEquation law := by
    rcases law with ⟨⟨slot, sorted, indexed⟩⟩
    cases sorted
    cases indexed
    exact (accepted.index slot).lower
  Identity := written.laws.raw.Cell
  cell slot := (accepted.boundary slot.down).op.val
  dimension := written.laws.raw.dimension
  identity slot := (accepted.boundary slot.down).lower

/-- The exact accepted syntax yields guard derivations for the full
    original equation theory, without changing its defining laws. -/
theorem typed : ConsequentLaws.Typed (C := C) accepted.lower := by
  intro i d law
  cases law with
  | index law =>
    rcases law with ⟨⟨slot, sorted, indexed⟩⟩
    cases sorted
    cases indexed
    exact licensed accepted.resolved.domains (accepted.index slot).result.typed
  | endpoint cell side =>
    exact licensed accepted.resolved.domains ((accepted.boundary cell.down).endpoints side).typed

end Checked
end Program

end Compiler

namespace Examples

open BoundSides (CubeSub)
open RawComputedDomains (Support)

private def sortNames : Names UnboundedProfile.sorts.Obj where
  read token := if token = 42 then some () else none
  denotes token _ := token = 42
  exact_read token sort := by cases sort; by_cases chosen : token = 42 <;> simp [chosen]

private def binders (cube : Nat) : Nat → DeclarationCompiler.Written.{0}
  | 0 => .result 42 cube
  | n+1 => .small 42 0 (binders cube n)

private def finiteBinders (cube : Nat) : (n : Nat) → FiniteDeclarations.FiniteBinders (binders cube n)
  | 0 => .result
  | n+1 => .small (finiteBinders cube n)

private def declarations : DeclarationCompiler.Table.{0} where
  count := 2
  name root := 7 + root.val
  declare root := binders root.val (2*(root.val+1))

private def supportHead (root : Fin declarations.count) : FiniteDeclarations.FiniteBinders (declarations.declare root) :=
  finiteBinders _ _

private abbrev heads := (FiniteDeclarations.checkModule sortNames declarations supportHead).get (by decide)
private abbrev Operation := heads.signature.lower.Operation
private def rootZero : Fin declarations.count := ⟨0, by decide⟩
private def rootOne : Fin declarations.count := ⟨1, by decide⟩

private theorem oneInstance (root : Fin declarations.count) :
    (heads.signature.lower.declare (ULift.up root)).Instance = PUnit := by
  have size : root.val < 2 := root.isLt
  by_cases first : root.val = 0
  · have same : root = rootZero := Fin.ext first
    subst root
    rfl
  · have same : root = rootOne := Fin.ext (show root.val = 1 by omega)
    subst root
    rfl

private def order : Layout Operation where
  size := 2
  slot root := ⟨ULift.up root, cast (oneInstance root).symm PUnit.unit⟩
  number op := op.1.down
  slot_number op := by
    rcases op with ⟨⟨root⟩, tag⟩
    have single : Subsingleton ((heads.signature.lower.declare (ULift.up root)).Instance) :=
      (oneInstance root).symm ▸ inferInstanceAs (Subsingleton PUnit)
    exact Sigma.ext rfl (heq_of_eq (single.elim _ _))
  number_slot _ := rfl

private def decisions : Symbols heads.signature where
  sorts := show DecidableEq Unit from inferInstance
  arrows _ _ := show DecidableEq Unit from inferInstance
  operations := order.eq

private abbrev argument : Arity UnboundedProfile.sorts := (.empty : Arity UnboundedProfile.sorts).small () 0
private abbrev pair : Arity UnboundedProfile.sorts := argument.small () 0
private abbrev triple : Arity UnboundedProfile.sorts := pair.small () 0

private def ofValue {scope : DemandScope UnboundedProfile.sorts} (token : Nat) : RawBoundary.Raw heads.registry scope :=
  .project () () () (.restrict 0 0 CubeSub.identity (.var token))

private def guardOf {prior : Arity UnboundedProfile.sorts}
    (term : RawBoundary.Raw heads.registry prior.scope) : RawBoundary.RawIndex heads.registry prior () 0 :=
  ⟨(), 0, (), CubeSub.identity, term⟩

private def earlier : RawBoundary.RawContext heads.registry argument := .extend .empty (fun _ => none)
private def pairContext : RawBoundary.RawContext heads.registry pair := .extend earlier (fun _ => some (guardOf (ofValue 0)))

private def tripleContext (includeLink : Bool) : RawBoundary.RawContext heads.registry triple :=
  .extend pairContext (fun _ => if includeLink then some (guardOf (ofValue 1)) else none)

/-- This call at the first and third entries requires their equality
    via the middle entry. It occurs in an actual fourth index and
    again in the written endpoints. -/
private def bridgeCall {scope : DemandScope UnboundedProfile.sorts} : RawBoundary.Raw heads.registry scope :=
  .call 7 [] fun chosen slot => .var (if ((heads.positions chosen.val).number slot).val = 0 then 0 else 2)

private def finalContext (includeLink : Bool) : RawBoundary.RawContext heads.registry (triple.small () 0) :=
  .extend (tripleContext includeLink) (fun _ => some (guardOf bridgeCall))

private def entries (includeLink : Bool) (op : Operation) :
    (ctx : RawBoundary.RawContext heads.registry (heads.signature.lower.head op).inputs) × Support ctx := by
  rcases op with ⟨⟨root⟩, tag⟩
  have size : root.val < 2 := root.isLt
  by_cases first : root.val = 0
  · have same : root = rootZero := Fin.ext first
    subst root
    exact ⟨pairContext, .extend (.extend .empty Layout.unit) Layout.unit⟩
  · have same : root = rootOne := Fin.ext (show root.val = 1 by omega)
    subst root
    exact ⟨finalContext includeLink, .extend (.extend (.extend (.extend .empty Layout.unit) Layout.unit) Layout.unit) Layout.unit⟩

private def program (includeLink : Bool) : Source (heads := heads) where
  contexts := ⟨fun op => (entries includeLink op).1⟩
  support op := (entries includeLink op).2
  laws :=
    { indices := 0
      index := Fin.elim0
      cells := 1
      cell _ := ⟨0, ⟨8, [], fun _ _ => bridgeCall⟩⟩ }

private def compiled (includeLink : Bool) := checkSource (C := UnboundedProfile.chain) decisions (program includeLink) order

theorem transitive_source_accepts : (compiled true).isSome := by decide

theorem missing_edge_rejected : compiled false = none := rfl

private abbrev accepted := (compiled true).get transitive_source_accepts
private abbrev rawCell : (program true).laws.raw.Cell := ULift.up ⟨0, by decide⟩

theorem symmetric_reader_rejects :
    SymmetricGuards.checkCell (C := UnboundedProfile.chain) accepted.resolved.domains decisions
      ((program true).laws.raw.boundary rawCell) = none := rfl

theorem canonical_transitive_boundary (seed : Diagram UnboundedProfile.sorts) (side : Bool)
    (row : (accepted.lower.model UnboundedProfile.chain seed).Row (accepted.lower.cell rawCell)) :
    let cell := accepted.boundary rawCell.down
    let code := (cell.endpoints side).code
    RawBoundary.Reads (heads.positions cell.op.val).names (((program true).laws.raw.boundary rawCell).endpoint side cell.op) code ∧
      DemandTerm.Eval (accepted.lower.model UnboundedProfile.chain seed)
        (fun slot => (accepted.lower.model UnboundedProfile.chain seed).input row slot) (code.lower UnboundedProfile.chain)
        (Presheaf.restrict _ ((accepted.lower.model UnboundedProfile.chain seed).output row) (cell.lower.face side)) := by
  refine ⟨((accepted.boundary rawCell.down).endpoints side).source, ?_⟩
  let law := Signature.Presentation.Law.endpoint (written := accepted.lower) rawCell side
  have computation := ConsequentLaws.canonical_computes accepted.lower seed accepted.typed law row
  exact ((accepted.lower.identity rawCell).observe_endpoint UnboundedProfile.chain side
    ((accepted.lower.model UnboundedProfile.chain seed).output row)) ▸ computation

end Examples

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.TransitiveGuards
