import CubicalSignatureComputedGuards

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.RawComputedDomains

open ConstructorOperands HeadResolution
open FiniteDeclarations (Module LawTable)
open RawBoundary (RawContext RawIndex)
open ComputedGuards (Symbols SignatureDomains)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sortNames : Names J.Obj} {declarations : DeclarationCompiler.Table.{m}}
  {heads : Module sortNames declarations}

/-- Only the finite index enumerations are supplied at the raw
    telescope. The available lexical positions are computed from them. -/
inductive Support : {arity : Arity J} → RawContext heads.registry arity → Type (m+1) where
  | empty : Support .empty
  | extend {arity : Arity J} {I : Type m} {sort : I → J.Obj} {cube : I → Nat}
      {earlierSource : RawContext heads.registry arity}
      {fields : ∀ tag : I, Option (RawIndex heads.registry arity (sort tag) (cube tag))} :
      Support earlierSource → Layout I → Support (.extend earlierSource fields)

def Support.positions : ∀ {arity} {raw : RawContext heads.registry arity}, Support raw → Layout arity.scope.Variable
  | _, _, .empty => Layout.empty
  | _, _, .extend earlier group => (positions earlier).merge group

section Fields

variable {arity : Arity J} {sort : J.Obj} {cube : Nat}

def Index (raw : RawIndex heads.registry arity sort cube)
    (term : Signature.Code heads.signature.lower arity.scope raw.parent raw.indexCube) :
    Signature.IndexAt heads.signature.lower arity.scope sort cube :=
  ⟨raw.parent, raw.indexCube, raw.project, raw.restrict, term⟩

/-- An optional guard is kept at its actual slot. The source
    variable and constructor names are verified in the earlier prefix. -/
inductive FieldReads (positions : Layout arity.scope.Variable) :
    Option (RawIndex heads.registry arity sort cube) →
    Option (Signature.IndexAt heads.signature.lower arity.scope sort cube) → Prop where
  | absent : FieldReads positions none none
  | present (raw : RawIndex heads.registry arity sort cube)
      (term : Signature.Code heads.signature.lower arity.scope raw.parent raw.indexCube) :
      RawBoundary.Reads positions.names raw.expected term → FieldReads positions (some raw) (some (Index raw term))

variable (symbols : Symbols heads.signature)

private def scopeSupplier (positions : Layout arity.scope.Variable) :
    RawBoundary.Supplier (C := C) (registry := heads.registry) positions.names heads.unrestrictedDomains (fun _ => True) where
  decideSort := symbols.sorts
  call op _ attempts :=
    match (heads.positions op).all (fun slot => (attempts slot).isSome) (fun _ => inferInstance) with
    | .isFalse _ => none
    | .isTrue success => some ⟨success, fun _ => True.intro⟩

private theorem scopeSupplier_complete (positions : Layout arity.scope.Variable) :
    RawBoundary.Supplier.Complete positions.names heads.unrestrictedDomains (fun _ => True)
      (scopeSupplier (C := C) symbols positions) := by
  intro op raw attempts existsProof
  obtain ⟨verified⟩ := existsProof
  unfold scopeSupplier
  dsimp only [RawBoundary.Supplier.call]
  cases (heads.positions op).all (fun slot => (attempts slot).isSome) (fun _ => inferInstance) with
  | isFalse bad => exact (bad verified.operands).elim
  | isTrue good => exact ⟨_, rfl⟩

/-- This pass checks only the names, sorts and cubes of a raw index.
    Guard licensing uses the actual domains computed in the next pass. -/
def checkField (positions : Layout arity.scope.Variable) :
    (raw : Option (RawIndex heads.registry arity sort cube)) →
    Option {index // FieldReads positions raw index}
  | none => some ⟨none, .absent⟩
  | some raw =>
    (RawBoundary.check positions.names heads.unrestrictedDomains (fun _ => True) (scopeSupplier (C := C) symbols positions)
      raw.expected raw.parent raw.indexCube).map
      (fun verified => ⟨some (Index raw verified.code), .present raw verified.code verified.source⟩)

theorem checkField_of_read {positions : Layout arity.scope.Variable}
    {raw : Option (RawIndex heads.registry arity sort cube)} {index}
    (reading : FieldReads positions raw index) :
    ∃ accepted, checkField (C := C) symbols positions raw = some accepted ∧ accepted.val = index := by
  cases reading with
  | absent => exact ⟨_, rfl, rfl⟩
  | present raw term read =>
    obtain ⟨accepted, parsed, same⟩ := RawBoundary.check_of_reads positions.names heads.unrestrictedDomains
      (fun _ => True) (scopeSupplier (C := C) symbols positions) (scopeSupplier_complete (C := C) symbols positions)
      read (heads.license term _)
    rw [checkField, parsed]
    exact ⟨_, rfl, congrArg (fun value => some (Index raw value)) same⟩

end Fields

/-- The compiled context retains provenance for every raw guard,
    including the names in the corresponding earlier prefix. -/
inductive ReadContext : ∀ {arity} {raw : RawContext heads.registry arity}, Support raw →
    Signature.Context heads.signature.lower arity → Prop where
  | empty : ReadContext .empty .empty
  | extend {arity : Arity J} {prior : RawContext heads.registry arity}
      {I : Type m} {sort : I → J.Obj} {cube : I → Nat} {group : Layout I}
      {fields : ∀ tag : I, Option (RawIndex heads.registry arity (sort tag) (cube tag))}
      {support : Support prior} {decoded : Signature.Context heads.signature.lower arity}
      {indices : ∀ tag : I, Option (Signature.IndexAt heads.signature.lower arity.scope (sort tag) (cube tag))} :
      ReadContext support decoded →
      (∀ tag, FieldReads support.positions (fields tag) (indices tag)) →
      ReadContext (.extend (fields := fields) support group) (.extend decoded indices)

structure Scoped {arity} {raw : RawContext heads.registry arity} (support : Support raw) where
  context : Signature.Context heads.signature.lower arity
  finite : ComputedGuards.Support context
  readings : ReadContext support context

variable (symbols : Symbols heads.signature)

/-- Finite traversal of present source declarations produces the actual
    computed-index context without a supplied guard certificate table. -/
def scopeContext : ∀ {arity} {raw : RawContext heads.registry arity} (support : Support raw), Option (Scoped support)
  | _, _, .empty => some ⟨.empty, .empty, .empty⟩
  | _, _, .extend (fields := fields) before group => do
    let earlier ← scopeContext before
    let attempt := fun tag => checkField (C := C) symbols before.positions (fields tag)
    match group.all (fun tag => (attempt tag).isSome) (fun _ => inferInstance) with
    | .isFalse _ => none
    | .isTrue defined =>
      let actual := fun tag => (attempt tag).get (defined tag)
      return ⟨.extend earlier.context (fun tag => (actual tag).val), .extend earlier.finite group,
        .extend earlier.readings (fun tag => (actual tag).property)⟩

theorem scopeContext_of_read {arity} {raw : RawContext heads.registry arity} {support : Support raw}
    {decoded : Signature.Context heads.signature.lower arity} (read : ReadContext support decoded) :
    ∃ resolved, scopeContext (C := C) symbols support = some resolved ∧ resolved.context = decoded := by
  induction read with
  | empty => exact ⟨_, rfl, rfl⟩
  | @extend arity prior I sort cube group fields support decoded indices _ readAt earlier =>
    obtain ⟨earlierContext, lookedUp, priorEq⟩ := earlier
    let attempt := fun tag => checkField (C := C) symbols support.positions (fields tag)
    have defined (tag : I) : (attempt tag).isSome := by
      obtain ⟨_, found, _⟩ := checkField_of_read (C := C) symbols (readAt tag)
      exact Option.isSome_of_eq_some found
    have values (tag : I) (valid : (attempt tag).isSome) : ((attempt tag).get valid).val = indices tag := by
      obtain ⟨accepted, found, agreement⟩ := checkField_of_read (C := C) symbols (readAt tag)
      exact (congrArg Subtype.val (Option.get_of_eq_some valid found)).trans agreement
    rw [scopeContext, lookedUp]
    simp only [Option.bind_eq_bind, Option.bind, Option.pure_def]
    cases group.all (fun tag => (checkField (C := C) symbols support.positions (fields tag)).isSome) (fun _ => inferInstance) with
    | isFalse rejected => exact (rejected defined).elim
    | isTrue good =>
      refine ⟨_, rfl, ?_⟩
      exact (congrArg (fun ctx => Signature.Context.extend ctx (fun tag => ((attempt tag).get (good tag)).val)) priorEq).trans
        (congrArg (Signature.Context.extend decoded) (funext fun tag => values tag (good tag)))

theorem scopeContext_iff {arity} {raw : RawContext heads.registry arity} (support : Support raw) :
    (∃ resolved, scopeContext (C := C) symbols support = some resolved) ↔
      ∃ decoded, ReadContext support decoded := by
  constructor
  · rintro ⟨resolved, _⟩
    exact ⟨resolved.context, resolved.readings⟩
  · rintro ⟨_, read⟩
    obtain ⟨resolved, exactRead, _⟩ := scopeContext_of_read (C := C) symbols read
    exact ⟨resolved, exactRead⟩

structure Source where
  contexts : RawBoundary.RawDomains (registry := heads.registry)
  support : ∀ op, Support (contexts.context op)
  laws : LawTable heads

variable (source : Source (heads := heads))

structure ScopedSource where
  entries : ∀ op, Scoped (source.support op)

namespace ScopedSource

variable {source} (parsed : ScopedSource source)

def domains : SignatureDomains heads where
  domains := ⟨fun op => (parsed.entries op).context⟩
  finite op := (parsed.entries op).finite

end ScopedSource

variable (operationOrder : Layout heads.signature.lower.Operation)

def scopeSource : Option (ScopedSource source) :=
  let attempts := fun op => scopeContext (C := C) symbols (source.support op)
  match operationOrder.all (fun op => (attempts op).isSome) (fun _ => inferInstance) with
  | .isTrue total => some ⟨fun op => (attempts op).get (total op)⟩
  | .isFalse _ => none

theorem scopeSource_iff :
    (∃ parsed, scopeSource (C := C) symbols source operationOrder = some parsed) ↔
      ∀ op, ∃ decoded, ReadContext (source.support op) decoded := by
  constructor
  · rintro ⟨parsed, _⟩ op
    exact ⟨(parsed.entries op).context, (parsed.entries op).readings⟩
  · intro reads
    let attempts := fun op => scopeContext (C := C) symbols (source.support op)
    have defined op : (attempts op).isSome := by
      obtain ⟨parsed, checked⟩ := (scopeContext_iff (C := C) symbols (source.support op)).mpr (reads op)
      exact Option.isSome_of_eq_some checked
    unfold scopeSource
    dsimp only
    cases operationOrder.all (fun op => (attempts op).isSome) (fun _ => inferInstance) with
    | isTrue good => exact ⟨_, rfl⟩
    | isFalse rejected => exact (rejected defined).elim

theorem scopeSource_of_read (domains : Signature.Domains heads.signature.lower)
    (original : ∀ op, ReadContext (source.support op) (domains.context op)) :
    ∃ resolved, scopeSource (C := C) symbols source operationOrder = some resolved ∧ resolved.domains.domains = domains := by
  let attempts := fun op => scopeContext (C := C) symbols (source.support op)
  have defined op : (attempts op).isSome := by
    obtain ⟨resolved, found, _⟩ := scopeContext_of_read (C := C) symbols (original op)
    exact Option.isSome_of_eq_some found
  have exactIndex op (valid : (attempts op).isSome) : ((attempts op).get valid).context = domains.context op := by
    obtain ⟨resolved, found, same⟩ := scopeContext_of_read (C := C) symbols (original op)
    exact (congrArg Scoped.context (Option.get_of_eq_some valid found)).trans same
  unfold scopeSource
  dsimp only
  cases operationOrder.all (fun op => (attempts op).isSome) (fun _ => inferInstance) with
  | isFalse rejected => exact (rejected defined).elim
  | isTrue good =>
    refine ⟨_, rfl, ?_⟩
    exact congrArg (fun contexts => Signature.Domains.mk contexts) (funext fun op => exactIndex op (good op))

structure CheckedSource where
  resolved : ScopedSource source
  body : ComputedGuards.Checked (C := C) resolved.domains symbols source.laws

/-- In the second pass, the typed contexts and the original raw law
    table are checked against the domains produced by the first pass. -/
def check : Option (CheckedSource (C := C) symbols source) := do
  let resolved ← scopeSource (C := C) symbols source operationOrder
  let body ← ComputedGuards.check (C := C) resolved.domains symbols source.laws operationOrder
  return ⟨resolved, body⟩

namespace CheckedSource

variable {source symbols} (verified : CheckedSource (C := C) symbols source)

def lower : heads.signature.lower.Presentation := verified.body.lower

theorem typed : verified.lower.Typed C := verified.body.typed

end CheckedSource

/-- Source judgements for the written law table mention its original
    syntax and the declared domains, independently of any checker. -/
def LawsRead (domains : Signature.Domains heads.signature.lower) : Prop :=
  (∀ slot,
    let law := source.laws.index slot
    ∃ op : RawBoundary.Resolved heads.registry law.statement.head law.statement.tape,
      ∃ code : Signature.Code heads.signature.lower (heads.signature.lower.head op.val).inputs.scope law.sort law.cube,
        RawBoundary.Reads (heads.positions op.val).names (law.statement.result op) code ∧
          code.Licensed domains C (RawBoundary.Available (C := C) domains op.val)) ∧
  (∀ slot,
    let cell := source.laws.cell slot
    ∃ op : RawBoundary.Resolved heads.registry cell.statement.head cell.statement.tape,
      (heads.signature.lower.head op.val).cube = cell.dimension + 1 ∧
      ∀ side, ∃ code : Signature.Code heads.signature.lower (heads.signature.lower.head op.val).inputs.scope
          (heads.signature.lower.head op.val).sort cell.dimension,
        RawBoundary.Reads (heads.positions op.val).names (cell.statement.endpoint side op) code ∧
          code.Licensed domains C (RawBoundary.Available (C := C) domains op.val))

/-- A whole raw signature checks exactly when its written argument
    contexts have readings whose earlier-prefix guard judgements hold,
    and the original index equations and identity endpoints are typed
    over those domains. No scope or guard-evidence supplier is needed. -/
theorem check_iff :
    (∃ verified, check (C := C) symbols source operationOrder = some verified) ↔
      ∃ decoded : Signature.Domains heads.signature.lower,
        (∀ op, ReadContext (source.support op) (decoded.context op)) ∧
          RawBoundary.DecodedTyping.DomainsTyped (C := C) decoded ∧ LawsRead (C := C) source decoded := by
  constructor
  · rintro ⟨verified, _⟩
    refine ⟨verified.resolved.domains.domains, fun op => (verified.resolved.entries op).readings,
      verified.body.contexts, ?_, ?_⟩
    · intro slot
      let cert := verified.body.equations.indices ⟨⟨slot, rfl, rfl⟩⟩
      exact ⟨cert.operation, cert.checked.code, cert.checked.source, cert.checked.typed⟩
    · intro slot
      let cert := verified.body.equations.cells ⟨slot⟩
      exact ⟨cert.operation, cert.dimension, fun side => ⟨(cert.endpoints side).code,
        (cert.endpoints side).source, (cert.endpoints side).typed⟩⟩
  · rintro ⟨domains, reads, typed, equations⟩
    obtain ⟨resolved, found, sameDomains⟩ := scopeSource_of_read (C := C) symbols source operationOrder domains reads
    have ready : RawBoundary.DecodedTyping.DomainsTyped (C := C) resolved.domains.domains := sameDomains.symm ▸ typed
    obtain ⟨indices, cells⟩ := (show LawsRead (C := C) source resolved.domains.domains from sameDomains.symm ▸ equations)
    obtain ⟨body, validated⟩ := (ComputedGuards.check_iff (C := C) resolved.domains symbols source.laws operationOrder).mpr
      ⟨ready, fun slot => by
        obtain ⟨op, code, read, good⟩ := indices slot
        exact ⟨⟨op, ⟨code, read, good⟩⟩⟩,
      fun slot => by
        obtain ⟨op, dimension, endpoints⟩ := cells slot
        have existsAt (side : Bool) : Nonempty (RawBoundary.Checked
            (heads.positions op.val).names resolved.domains.domains (RawBoundary.Available (C := C) resolved.domains.domains op.val)
            ((source.laws.cell slot).statement.endpoint side op) (heads.signature.lower.head op.val).sort
            (source.laws.cell slot).dimension) := by
          obtain ⟨code, read, good⟩ := endpoints side
          exact ⟨⟨code, read, good⟩⟩
        obtain ⟨first⟩ := existsAt false
        obtain ⟨next⟩ := existsAt true
        exact ⟨⟨op, dimension, fun | false => first | true => next⟩⟩⟩
    exact ⟨⟨resolved, body⟩, Option.bind_eq_some_iff.mpr ⟨resolved, found,
      Option.bind_eq_some_iff.mpr ⟨body, validated, rfl⟩⟩⟩

namespace Examples

open BoundSides (CubeSub)

private def exampleSorts : Names UnboundedProfile.sorts.Obj where
  read token := if token = 42 then some () else none
  denotes token _ := token = 42
  exact_read token sort := by cases sort; by_cases same : token = 42 <;> simp [same]

private def binders (cube : Nat) : Nat → DeclarationCompiler.Written.{0}
  | 0 => .result 42 cube
  | n+1 => .small 42 0 (binders cube n)

private def finiteBinders (cube : Nat) : (n : Nat) → FiniteDeclarations.FiniteBinders (binders cube n)
  | 0 => .result
  | n+1 => .small (finiteBinders cube n)

private def writtenHeads : DeclarationCompiler.Table.{0} where
  count := 3
  name root := 7 + root.val
  declare root := binders (if root.val = 2 then 1 else 0) (root.val+1)

private def supportHeads (root : Fin writtenHeads.count) : FiniteDeclarations.FiniteBinders (writtenHeads.declare root) :=
  finiteBinders _ _

private abbrev parsed := (FiniteDeclarations.checkModule exampleSorts writtenHeads supportHeads).get (by decide)
private abbrev Operation := parsed.signature.lower.Operation

private def rootZero : Fin writtenHeads.count := ⟨0, by decide⟩
private def rootOne : Fin writtenHeads.count := ⟨1, by decide⟩
private def rootTwo : Fin writtenHeads.count := ⟨2, by decide⟩

private theorem rootInstance (root : Fin writtenHeads.count) :
    (parsed.signature.lower.declare (ULift.up root)).Instance = PUnit := by
  have size : root.val < 3 := root.isLt
  have choices : root.val = 0 ∨ root.val = 1 ∨ root.val = 2 := by omega
  rcases choices with first | next | last
  · have equal : root = rootZero := Fin.ext first
    subst root
    rfl
  · have equal : root = rootOne := Fin.ext next
    subst root
    rfl
  · have equal : root = rootTwo := Fin.ext last
    subst root
    rfl

private def order : Layout Operation where
  size := 3
  slot root := ⟨ULift.up root, cast (rootInstance root).symm PUnit.unit⟩
  number op := op.1.down
  slot_number op := by
    rcases op with ⟨⟨root⟩, name⟩
    have singleton : Subsingleton ((parsed.signature.lower.declare (ULift.up root)).Instance) :=
      (rootInstance root).symm ▸ inferInstanceAs (Subsingleton PUnit)
    exact Sigma.ext rfl (heq_of_eq (singleton.elim _ _))
  number_slot _ := rfl

private def exampleSymbols : Symbols parsed.signature where
  sorts := show DecidableEq Unit from inferInstance
  arrows _ _ := show DecidableEq Unit from inferInstance
  operations := order.eq

private abbrev argument : Arity UnboundedProfile.sorts := (.empty : Arity UnboundedProfile.sorts).small () 0
private abbrev pair : Arity UnboundedProfile.sorts := argument.small () 0

private def firstContext : RawContext parsed.registry argument := .extend .empty (fun _ => none)

/-- The second argument has the raw index expression f(x). -/
private def secondIndex : RawIndex parsed.registry argument () 0 where
  parent := ()
  indexCube := 0
  project := ()
  restrict := CubeSub.identity
  expected := .call 7 [] fun _ _ => .var 0

private def pairContext (premise : Bool) : RawContext parsed.registry pair :=
  .extend firstContext (fun _ => if premise then some secondIndex else none)

/-- The third argument reads the guarded constructor at both earlier
    variables. Its licence itself relies on the preceding raw index. -/
private def thirdIndex : RawIndex parsed.registry pair () 0 where
  parent := ()
  indexCube := 0
  project := ()
  restrict := CubeSub.identity
  expected := .call 8 [] fun chosen slot => .var ((parsed.positions chosen.val).number slot).val

private def finalContext (premise : Bool) : RawContext parsed.registry (pair.small () 0) :=
  .extend (pairContext premise) (fun _ => some thirdIndex)

private def entries (premise : Bool) (op : Operation) :
    (context : RawContext parsed.registry (parsed.signature.lower.head op).inputs) × Support context := by
  rcases op with ⟨⟨root⟩, tag⟩
  have size : root.val < 3 := root.isLt
  by_cases first : root.val = 0
  · have same : root = rootZero := Fin.ext first
    subst root
    exact ⟨firstContext, .extend .empty Layout.unit⟩
  · by_cases second : root.val = 1
    · have same : root = rootOne := Fin.ext second
      subst root
      exact ⟨pairContext true, .extend (.extend .empty Layout.unit) Layout.unit⟩
    · have same : root = rootTwo := Fin.ext (show root.val = 2 by omega)
      subst root
      exact ⟨finalContext premise, .extend (.extend (.extend .empty Layout.unit) Layout.unit) Layout.unit⟩

private def program (premise : Bool) : Source (heads := parsed) where
  contexts := ⟨fun op => (entries premise op).1⟩
  support op := (entries premise op).2
  laws :=
    { indices := 0
      index := Fin.elim0
      cells := 1
      cell _ := ⟨0, ⟨9, [], fun _ _ => .call 8 [] fun chosen slot =>
        .var ((parsed.positions chosen.val).number slot).val⟩⟩ }

private def result (premise : Bool) := check (C := UnboundedProfile.chain) exampleSymbols (program premise) order

private def scopedMissing := scopeSource (C := UnboundedProfile.chain) exampleSymbols (program false) order

theorem recursive_index_admitted : (result true).isSome := by decide

/-- The third index still parses if its prerequisite is omitted, but
    the full compiler rejects the missing earlier-scope guard. -/
theorem recursive_index_rejected : scopedMissing.isSome ∧ result false = none := ⟨by decide, rfl⟩

private abbrev missing := scopedMissing.get recursive_index_rejected.1

theorem missing_prefix_guard :
    ¬ RawBoundary.DecodedTyping.DomainsTyped (C := UnboundedProfile.chain) missing.domains.domains := by
  letI := ComputedGuards.domainsDecision (C := UnboundedProfile.chain) missing.domains exampleSymbols order
  decide

private abbrev accepted := (result true).get recursive_index_admitted
private abbrev cell : (program true).laws.raw.Cell := ULift.up ⟨0, by decide⟩

/-- Evaluating the original endpoint at a canonical row uses the
    domains actually compiled from the raw computed indices. -/
theorem canonical_written_endpoint (seed : Diagram UnboundedProfile.sorts) (side : Bool)
    (row : (accepted.lower.model UnboundedProfile.chain seed).Row (accepted.lower.cell cell)) :
    let endpoint := accepted.body.equations.cells cell
    let code := (endpoint.endpoints side).code
    RawBoundary.Reads (parsed.positions endpoint.operation.val).names
      (((program true).laws.raw.boundary cell).endpoint side endpoint.operation) code ∧
    DemandTerm.Eval (accepted.lower.model UnboundedProfile.chain seed)
      (fun slot => (accepted.lower.model UnboundedProfile.chain seed).input row slot) (code.lower UnboundedProfile.chain)
      (Presheaf.restrict _ ((accepted.lower.model UnboundedProfile.chain seed).output row) (endpoint.lower.face side)) :=
  accepted.body.equations.canonical_written_endpoint seed cell side row

end Examples

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.RawComputedDomains
