import CubicalSignatureDemandComparison

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ComputedGuards

open ConstructorOperands HeadResolution
open FiniteDeclarations (Module)
open RawBoundary (LawReader)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J}

/-- Finite support for the actual decoded, dependent telescope. The
    expressions computing the indices are arbitrary constructor code. -/
inductive Support : ∀ {arity}, Signature.Context signature.lower arity → Type (m+1) where
  | empty : Support .empty
  | extend {arity : Arity J} {base : Signature.Context signature.lower arity}
      {I : Type m} {sort : I → J.Obj} {cube : I → Nat}
      {fibres : ∀ slot : I, Option (Signature.IndexAt signature.lower arity.scope (sort slot) (cube slot))} :
      Support base → Layout I → Support (.extend base fibres)

namespace Support

def positions : ∀ {arity} {ctx : Signature.Context signature.lower arity}, Support ctx → Layout arity.scope.Variable
  | _, _, .empty => Layout.empty
  | _, _, .extend prior group => (positions prior).merge group

def any : ∀ {arity} {ctx : Signature.Context signature.lower arity}, Support ctx →
    (P : ctx.Guard → Prop) → (∀ guard, Decidable (P guard)) → Decidable (∃ guard, P guard)
  | _, _, .empty, _, _ => .isFalse fun ⟨bad, _⟩ => PEmpty.elim bad
  | _, _, .extend (base := base) (fibres := fibres) prior group, P, verify => by
    let Present := fun tag => (fibres tag).isSome = true
    let Guard := Sum base.Guard {tag // Present tag}
    let inherited : base.Guard → Guard := Sum.inl
    let introduce : (tag : _) → Present tag → Guard := fun tag valid => Sum.inr ⟨tag, valid⟩
    cases any prior (fun guard => P (inherited guard)) (fun guard => verify (inherited guard)) with
    | isTrue someEarlier => exact .isTrue (let ⟨guard, checked⟩ := someEarlier; ⟨inherited guard, checked⟩)
    | isFalse noEarlier =>
      let refineTag (tag : _) : Decidable (∃ proof : Present tag, P (introduce tag proof)) :=
        if valid : Present tag then
          match verify (introduce tag valid) with
          | .isTrue yes => .isTrue ⟨valid, yes⟩
          | .isFalse no => .isFalse fun ⟨_, contra⟩ => no contra
        else .isFalse fun ⟨proof, _⟩ => valid proof
      cases group.any _ refineTag with
      | isTrue newGuard =>
        exact .isTrue (let ⟨tag, valid, checked⟩ := newGuard; ⟨introduce tag valid, checked⟩)
      | isFalse noNew =>
        refine .isFalse ?_
        rintro ⟨guard, checked⟩
        change Guard at guard
        cases guard with
        | inl old => exact noEarlier ⟨old, checked⟩
        | inr new => exact noNew ⟨new.val, new.property, checked⟩

def all {arity} {ctx : Signature.Context signature.lower arity} (support : Support ctx)
    (P : ctx.Guard → Prop) (verify : ∀ guard, Decidable (P guard)) : Decidable (∀ guard, P guard) :=
  match support.any (fun guard => ¬ P guard) (fun guard => letI := verify guard; inferInstance) with
  | .isTrue failed => .isFalse fun checked => let ⟨guard, rejected⟩ := failed; rejected (checked guard)
  | .isFalse no => .isTrue fun guard =>
    match verify guard with
    | .isTrue checked => checked
    | .isFalse missing => (no ⟨guard, missing⟩).elim

end Support

variable {sortNames : Names J.Obj} {table : DeclarationCompiler.Table.{m}}

structure SignatureDomains (heads : Module sortNames table) where
  domains : Signature.Domains heads.signature.lower
  finite : ∀ op, Support (domains.context op)

structure Symbols (signature : InterleavedSignature J) where
  sorts : DecidableEq J.Obj
  arrows : ∀ i k, DecidableEq (J.Hom i k)
  operations : DecidableEq signature.lower.Operation

section Check

variable {heads : Module sortNames table}
  (declared : SignatureDomains heads) (symbols : Symbols heads.signature)
  {scope : DemandScope.{m,m,m} J}
  (known : DemandTest (heads.signature.lower.profile C) scope → Prop)
  (knownDec : ∀ test, Decidable (known test))

private def Premises : ∀ {i d}, Signature.Code heads.signature.lower scope i d → Prop
  | _, _, .var _ => True
  | _, _, .restrict _ body => Premises body
  | _, _, .project _ body => Premises body
  | _, _, .apply op args =>
    (∀ slot, Premises (args slot)) ∧
      ∀ guard, known (((declared.domains.context op).test C guard).substitutePositive (fun slot => (args slot).lower C))

private theorem premises_of_licensed {i d} {code : Signature.Code heads.signature.lower scope i d}
    (licensed : code.Licensed declared.domains C known) : Premises declared known code := by
  induction licensed with
  | var _ => trivial
  | restrict _ _ ih => exact ih
  | project _ _ ih => exact ih
  | apply _ _ _ checked ih => exact ⟨ih, checked⟩

private theorem licensed_of_premises {i d} (code : Signature.Code heads.signature.lower scope i d)
    (premises : Premises declared known code) : code.Licensed declared.domains C known := by
  induction code with
  | var name => exact .var name
  | restrict sub _ ih => exact .restrict sub (ih premises)
  | project arrow _ ih => exact .project arrow (ih premises)
  | apply op args ih =>
    obtain ⟨children, admitted⟩ := premises
    exact .apply op args (fun slot => ih slot (children slot)) admitted

private def decidePremises : ∀ {i d} (code : Signature.Code heads.signature.lower scope i d),
    Decidable (Premises declared known code)
  | _, _, .var _ => .isTrue trivial
  | _, _, .restrict _ body => decidePremises body
  | _, _, .project _ body => decidePremises body
  | _, _, .apply op args =>
    letI _first : Decidable (∀ slot, Premises declared known (args slot)) :=
      (heads.positions op).all _ fun slot => decidePremises (args slot)
    letI _second := (declared.finite op).all _ fun guard =>
      knownDec (((declared.domains.context op).test C guard).substitutePositive (fun slot => (args slot).lower C))
    inferInstanceAs (Decidable (_ ∧ _))

/-- Check each recursive constructor application in an intrinsic
    expression, including each exact instantiated guard. -/
def license {i d} (code : Signature.Code heads.signature.lower scope i d) :
    Decidable (code.Licensed declared.domains C known) :=
  match decidePremises declared known knownDec code with
  | .isTrue yes => .isTrue (licensed_of_premises declared known code yes)
  | .isFalse no => .isFalse fun checked => no (premises_of_licensed declared known checked)

end Check

section Contexts

variable {heads : Module sortNames table} (declared : SignatureDomains heads) (symbols : Symbols heads.signature)

/-- Decide membership in the guards of a particular earlier prefix,
    comparing the whole source test and not just its head. -/
def available {arity : Arity J} {ctx : Signature.Context heads.signature.lower arity} (support : Support ctx)
    (query : DemandTest (heads.signature.lower.profile C) arity.scope) :
    Decidable (RawBoundary.DecodedTyping.InPrefix (C := C) ctx query) :=
  letI : DecidableEq (DemandTest (heads.signature.lower.profile C) arity.scope) :=
    DemandComparison.decideTest heads.positions support.positions symbols.operations symbols.sorts symbols.arrows
  support.any _ fun guard => inferInstanceAs (Decidable (ctx.test C guard = query))

/-- The first required premise of an index expression comes from
    the preceding telescope. Each called constructor contributes its
    actual instantiated guards, which must occur in that prefix. -/
def checkContext : ∀ {arity} {ctx : Signature.Context heads.signature.lower arity}, Support ctx →
    Decidable (RawBoundary.DecodedTyping.ContextTyped (C := C) declared.domains ctx)
  | _, _, .empty => .isTrue trivial
  | _, _, .extend (base := base) (fibres := fields) prior group =>
    letI _earlier := checkContext prior
    letI _later : Decidable (∀ tag : {tag // (fields tag).isSome},
        ((fields tag.val).get tag.property).expected.Licensed declared.domains C (RawBoundary.DecodedTyping.InPrefix (C := C) base)) :=
      match group.all (fun tag => ∀ found : (fields tag).isSome,
        ((fields tag).get found).expected.Licensed declared.domains C (RawBoundary.DecodedTyping.InPrefix (C := C) base))
        (fun tag =>
          if found : (fields tag).isSome then
            match license declared _ (available symbols prior) ((fields tag).get found).expected with
            | .isTrue accepted => .isTrue fun _ => accepted
            | .isFalse missing => .isFalse fun each => missing (each found)
          else .isTrue fun yes => (found yes).elim) with
      | .isTrue checked => .isTrue fun tag => checked tag.val tag.property
      | .isFalse invalid => .isFalse fun checked => invalid fun tag found => checked ⟨tag, found⟩
    inferInstanceAs (Decidable (_ ∧ _))

end Contexts

section RawLaws

variable {heads : Module sortNames table} (declared : SignatureDomains heads) (symbols : Symbols heads.signature)

def domainsDecision (operations : Layout heads.signature.lower.Operation) :
    Decidable (RawBoundary.DecodedTyping.DomainsTyped (C := C) declared.domains) :=
  operations.all _ fun op => checkContext declared symbols (declared.finite op)

/-- Raw boundary operands and all required guards are checked in the
    exact source scope. Instantiated guards may contain constructor
    calls as well as arbitrary restrictions and projections. -/
def lawReader : LawReader (C := C) declared.domains heads.registry where
  variables op := (heads.positions op).names
  supplier scope :=
    { decideSort := symbols.sorts
      call := fun op _ attempts =>
        match (heads.positions op).all (fun slot => (attempts slot).isSome) (fun _ => inferInstance) with
        | .isFalse _ => none
        | .isTrue operands =>
          let required := fun guard => ((declared.domains.context op).test C guard).substitutePositive
            (fun slot => ((attempts slot).get (operands slot)).code.lower C)
          match (declared.finite op).all (fun guard => RawBoundary.Available (C := C) declared.domains scope (required guard))
            (fun guard => available symbols (declared.finite scope) (required guard)) with
          | .isFalse _ => none
          | .isTrue checked => some ⟨operands, checked⟩ }

theorem lawReader_complete (scope : heads.signature.lower.Operation) :
    let reader := lawReader (C := C) declared symbols
    RawBoundary.Supplier.Complete (reader.variables scope) declared.domains
      (RawBoundary.Available (C := C) declared.domains scope) (reader.supplier scope) := by
  dsimp only [lawReader]
  intro op raw attempts evidence
  obtain ⟨proof⟩ := evidence
  dsimp only [RawBoundary.Supplier.call]
  cases (heads.positions op).all (fun slot => (attempts slot).isSome) (fun _ => inferInstance) with
  | isFalse refused => exact (refused proof.operands).elim
  | isTrue operands =>
    let required := fun guard => ((declared.domains.context op).test C guard).substitutePositive
      (fun slot => ((attempts slot).get (operands slot)).code.lower C)
    change ∃ choice, (match (declared.finite op).all
        (fun guard => RawBoundary.Available (C := C) declared.domains scope (required guard))
        (fun guard => available symbols (declared.finite scope) (required guard)) with
      | .isFalse _ => none
      | .isTrue checks => some (⟨operands, checks⟩ : RawBoundary.CallEvidence _ _ _ raw attempts)) = some choice
    cases (declared.finite op).all
        (fun guard => RawBoundary.Available (C := C) declared.domains scope (required guard))
        (fun guard => available symbols (declared.finite scope) (required guard)) with
    | isFalse failed => exact (failed proof.admitted).elim
    | isTrue verified => exact ⟨_, rfl⟩

variable (laws : FiniteDeclarations.LawTable heads)

structure Checked where
  contexts : RawBoundary.DecodedTyping.DomainsTyped (C := C) declared.domains
  equations : laws.raw.Certified declared.domains (lawReader (C := C) declared symbols)

/-- Check the full constructor-domain package before reading the
    finite index and identity law table. -/
def check (operationOrder : Layout heads.signature.lower.Operation) : Option (Checked (C := C) declared symbols laws) :=
  match domainsDecision (C := C) declared symbols operationOrder with
  | .isFalse _ => none
  | .isTrue typed => do
    let reader := lawReader (C := C) declared symbols
    let indices ← Finite.tables laws.indices fun slot => (laws.index slot).statement.check declared.domains reader
    let cells ← Finite.tables laws.cells fun slot => (laws.cell slot).statement.check declared.domains reader
    let indexProof : ∀ {i d} (slot : laws.raw.IndexLaw i d), RawBoundary.IndexEquation.Certified
        declared.domains reader (laws.raw.index slot) := by
      intro i d slot
      rcases slot with ⟨⟨number, aligns, face⟩⟩
      cases aligns
      cases face
      exact indices number
    return ⟨typed, ⟨indexProof, fun cell => cells cell.down⟩⟩

namespace Checked

variable {declared symbols laws} (checked : Checked (C := C) declared symbols laws)

def lower : heads.signature.lower.Presentation := checked.equations.lower

theorem typed : checked.lower.Typed C := checked.equations.typed

end Checked

private theorem tables_found {n : Nat} {Entry : Fin n → Type (m+1)}
    (attempt : ∀ slot, Option (Entry slot)) (found : ∀ slot, ∃ accepted, attempt slot = some accepted) :
    ∃ all, Finite.tables n attempt = some all := by
  have defined (slot : Fin n) : (attempt slot).isSome := by
    obtain ⟨accepted, exactRead⟩ := found slot
    exact Option.isSome_of_eq_some exactRead
  let entries := fun slot => (attempt slot).get (defined slot)
  exact ⟨entries, (Finite.tables_eq_some _ _ _).mpr fun slot => (Option.some_get (defined slot)).symm⟩

/-- The full checker succeeds exactly on typed preceding contexts and
    source derivations of every written law. Individual law checking
    and recursive guard matching require no supplied proof table. -/
theorem check_iff (operationOrder : Layout heads.signature.lower.Operation) :
    (∃ checked, check (C := C) declared symbols laws operationOrder = some checked) ↔
      RawBoundary.DecodedTyping.DomainsTyped (C := C) declared.domains ∧
      (∀ i, Nonempty (RawBoundary.IndexEquation.Certified declared.domains (lawReader (C := C) declared symbols)
        (laws.index i).statement)) ∧
      (∀ i, Nonempty (RawBoundary.Identity.Certified declared.domains (lawReader (C := C) declared symbols)
        (laws.cell i).statement)) := by
  constructor
  · rintro ⟨checked, _⟩
    exact ⟨checked.contexts, fun i => ⟨checked.equations.indices ⟨⟨i, rfl, rfl⟩⟩⟩,
      fun i => ⟨checked.equations.cells ⟨i⟩⟩⟩
  · rintro ⟨contexts, index, cell⟩
    let reader := lawReader (C := C) declared symbols
    have indexFound (i : Fin laws.indices) : ∃ value, (laws.index i).statement.check declared.domains reader = some value := by
      obtain ⟨cert⟩ := index i
      exact ((laws.index i).statement.check_iff declared.domains reader (lawReader_complete (C := C) declared symbols)).mpr
        ⟨cert.operation, cert.checked.code, cert.checked.source, cert.checked.typed⟩
    have cellFound (i : Fin laws.cells) : ∃ value, (laws.cell i).statement.check declared.domains reader = some value := by
      obtain ⟨cert⟩ := cell i
      exact ((laws.cell i).statement.check_iff declared.domains reader (lawReader_complete (C := C) declared symbols)).mpr
        ⟨cert.operation, cert.dimension, fun side => ⟨(cert.endpoints side).code, (cert.endpoints side).source,
          (cert.endpoints side).typed⟩⟩
    obtain ⟨indexed, haveIndices⟩ := tables_found _ indexFound
    obtain ⟨cells, haveCells⟩ := tables_found _ cellFound
    unfold check
    cases domainsDecision (C := C) declared symbols operationOrder with
    | isFalse rejected => exact (rejected contexts).elim
    | isTrue checked =>
      dsimp only
      rw [haveIndices, haveCells]
      exact ⟨_, rfl⟩

end RawLaws

namespace Examples

open BoundSides (CubeSub)

private def nameSort : Names UnboundedProfile.sorts.Obj where
  read token := if token = 42 then some () else none
  denotes token _ := token = 42
  exact_read token sort := by cases sort; by_cases chosen : token = 42 <;> simp [chosen]

private def source : DeclarationCompiler.Table.{0} where
  count := 3
  name root := 7 + root.val
  declare root := .small 42 0 (if root.val = 0 then .result 42 0 else
    .small 42 0 (.result 42 (if root.val = 2 then 1 else 0)))

private def structural (root : Fin source.count) : FiniteDeclarations.FiniteBinders (source.declare root) := by
  refine .small ?_
  by_cases zero : root.val = 0
  · simp only [zero, ite_true]
    exact .result
  · simp only [zero, ite_false]
    exact .small .result

private abbrev parsed := (FiniteDeclarations.checkModule nameSort source structural).get (by decide)
private abbrev Operation := parsed.signature.lower.Operation

private def rootZero : Fin source.count := ⟨0, by decide⟩
private def rootOne : Fin source.count := ⟨1, by decide⟩
private def rootTwo : Fin source.count := ⟨2, by decide⟩

private theorem rootInstance (root : Fin source.count) :
    (parsed.signature.lower.declare (ULift.up root)).Instance = PUnit := by
  have size : root.val < 3 := root.isLt
  have choices : root.val = 0 ∨ root.val = 1 ∨ root.val = 2 := by omega
  rcases choices with first | second | third
  · have same : root = rootZero := Fin.ext first
    subst root
    rfl
  · have same : root = rootOne := Fin.ext second
    subst root
    rfl
  · have same : root = rootTwo := Fin.ext third
    subst root
    rfl

private def order : Layout Operation where
  size := 3
  slot root := ⟨ULift.up root, cast (rootInstance root).symm PUnit.unit⟩
  number op := op.1.down
  slot_number op := by
    rcases op with ⟨⟨root⟩, tag⟩
    have h : Subsingleton ((parsed.signature.lower.declare (ULift.up root)).Instance) :=
      (rootInstance root).symm ▸ (inferInstanceAs (Subsingleton PUnit))
    exact Sigma.ext rfl (heq_of_eq (h.elim _ _))
  number_slot _ := rfl

private def symbols : Symbols parsed.signature where
  sorts := show DecidableEq Unit from inferInstance
  arrows _ _ := show DecidableEq Unit from inferInstance
  operations := order.eq

private abbrev earlier : Arity UnboundedProfile.sorts := (.empty : Arity UnboundedProfile.sorts).small () 0

private def earlierContext : Signature.Context parsed.signature.lower earlier := .extend .empty (fun _ => none)

private def computed : Signature.IndexAt parsed.signature.lower earlier.scope () 0 where
  parent := ()
  indexCube := 0
  project := ()
  restrict := CubeSub.identity
  expected := by
    let operation := order.slot ⟨0, by decide⟩
    refine .apply operation ?_
    intro slot
    change Sum PEmpty PUnit at slot
    cases slot with
    | inl absent => exact PEmpty.elim absent
    | inr name => exact Signature.Code.var (scope := earlier.scope) (Sum.inr name)

/-- The second argument of the point constructor lies over the
    value of the first constructor at the earlier argument. -/
private def attached (present : Bool) : Signature.Context parsed.signature.lower (earlier.small () 0) :=
  .extend earlierContext (fun _ => if present then some computed else none)

private def scopes (cellGuard : Bool) (op : Operation) :
    (ctx : Signature.Context parsed.signature.lower (parsed.signature.lower.head op).inputs) × Support ctx := by
  rcases op with ⟨⟨root⟩, tag⟩
  have size : root.val < 3 := root.isLt
  by_cases first : root.val = 0
  · have same : root = rootZero := Fin.ext first
    subst root
    exact ⟨earlierContext, .extend .empty Layout.unit⟩
  · by_cases second : root.val = 1
    · have same : root = rootOne := Fin.ext second
      subst root
      exact ⟨attached true, .extend (.extend .empty Layout.unit) Layout.unit⟩
    · have same : root = rootTwo := Fin.ext (show root.val = 2 by omega)
      subst root
      exact ⟨attached cellGuard, .extend (.extend .empty Layout.unit) Layout.unit⟩

private def declared (cellGuard : Bool) : SignatureDomains parsed where
  domains := ⟨fun op => (scopes cellGuard op).1⟩
  finite op := (scopes cellGuard op).2

private def laws : FiniteDeclarations.LawTable parsed where
  indices := 0
  index := Fin.elim0
  cells := 1
  cell _ := ⟨0, ⟨9, [], fun _ _ =>
    .call 8 [] fun chosen slot => .var ((parsed.positions chosen.val).number slot).val⟩⟩

private def compiled (flag : Bool) := check (C := UnboundedProfile.chain) (declared flag) symbols laws order

theorem callable_guard_checked : (compiled true).isSome := by decide

theorem callable_guard_missing : compiled false = none := rfl

private abbrev result := (compiled true).get callable_guard_checked
private abbrev cell : laws.raw.Cell := ULift.up ⟨0, by decide⟩

theorem canonical_callable_endpoint (seed : Diagram UnboundedProfile.sorts) (side : Bool)
    (row : (result.lower.model UnboundedProfile.chain seed).Row (result.lower.cell cell)) :
    let declaration := result.equations.cells cell
    let code := (declaration.endpoints side).code
    RawBoundary.Reads ((lawReader (C := UnboundedProfile.chain) (declared true) symbols).variables declaration.operation.val)
      ((laws.raw.boundary cell).endpoint side declaration.operation) code ∧
    DemandTerm.Eval (result.lower.model UnboundedProfile.chain seed)
      (fun slot => (result.lower.model UnboundedProfile.chain seed).input row slot)
      (code.lower UnboundedProfile.chain)
      (Presheaf.restrict _ ((result.lower.model UnboundedProfile.chain seed).output row) (declaration.lower.face side)) :=
  result.equations.canonical_written_endpoint seed cell side row

end Examples

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ComputedGuards
