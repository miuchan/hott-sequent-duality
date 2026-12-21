import CubicalSignatureHeadResolution

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ConstructorOperands

open HeadResolution

universe m u v

/-- Finite positions can be traversed without imposing a decidability
    requirement on the actual sorts or labels. -/
structure Layout (A : Type v) where
  size : Nat
  slot : Fin size → A
  number : A → Fin size
  slot_number : ∀ entry, slot (number entry) = entry
  number_slot : ∀ atIndex, number (slot atIndex) = atIndex

namespace Layout

variable {A : Type v} (layout : Layout A) {Entry : A → Type m}

def restore (values : ∀ i, Entry (layout.slot i)) (name : A) : Entry name :=
  (layout.slot_number name) ▸ values (layout.number name)

private theorem replace_entry {B : Type v} {size : Nat} {Family : B → Type m}
    (index : Fin size → B) (values : ∀ i, Family (index i)) {first next : Fin size} (same : first = next) :
    (congrArg index same ▸ values first : Family (index next)) = values next := by
  cases same
  rfl

theorem restore_at (values : ∀ i, Entry (layout.slot i)) (i : Fin layout.size) :
    layout.restore values (layout.slot i) = values i := by
  unfold restore
  have same : layout.slot_number (layout.slot i) = congrArg layout.slot (layout.number_slot i) := Subsingleton.elim _ _
  rw [same]
  exact replace_entry layout.slot values (layout.number_slot i)

private theorem transport_value (values : ∀ name, Entry name) {first next : A} (same : first = next) :
    (same ▸ values first : Entry next) = values next := by
  cases same
  rfl

theorem restore_lookup (values : ∀ name, Entry name) :
    layout.restore (fun i => values (layout.slot i)) = values :=
  funext fun name => transport_value values (layout.slot_number name)

end Layout

namespace Finite

def tables : (n : Nat) → {Entry : Fin n → Type v} → (∀ i, Option (Entry i)) → Option (∀ i, Entry i)
  | 0, _, _ => some (fun i => i.elim0)
  | n+1, _, entry => do
    let h ← entry 0
    let t ← tables n (fun index => entry index.succ)
    return Fin.cases h t

theorem tables_eq_some (n : Nat) {Entry : Fin n → Type v} :
    ∀ (entry : ∀ i, Option (Entry i)) (output : ∀ i, Entry i),
      tables n entry = some output ↔ ∀ i, entry i = some (output i) := by
  induction n with
  | zero =>
    intro entry output
    constructor
    · rintro same index
      exact Fin.elim0 index
    · intro read
      exact congrArg some (funext fun i => i.elim0)
  | succ n next =>
    intro entry output
    constructor
    · intro read
      change (entry 0).bind _ = some output at read
      obtain ⟨head, found, more⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨tail, tails, same⟩ := Option.bind_eq_some_iff.mp more
      cases same
      intro index
      refine Fin.cases ?_ (fun i => ?_) index
      · exact found
      · exact (next _ _).mp tails i
    · intro read
      have tails := (next (fun i => entry i.succ) (fun i => output i.succ)).mpr (fun i => read i.succ)
      change (entry 0).bind _ = some output
      exact Option.bind_eq_some_iff.mpr ⟨output 0, read 0,
        Option.bind_eq_some_iff.mpr ⟨fun i => output i.succ, tails,
          congrArg some (funext fun index => Fin.cases rfl (fun _ => rfl) index)⟩⟩

def all : (n : Nat) → (P : Fin n → Prop) → (∀ i, Decidable (P i)) → Decidable (∀ i, P i)
  | 0, _, _ => .isTrue fun impossible => impossible.elim0
  | n+1, P, test =>
    match test 0, all n (fun i => P i.succ) (fun i => test i.succ) with
    | .isTrue h, .isTrue t => .isTrue fun i => Fin.cases h t i
    | .isFalse h, _ => .isFalse fun present => h (present 0)
    | _, .isFalse t => .isFalse fun present => t (fun i => present i.succ)

end Finite

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} (registry : Registry signature)
  (domains : Signature.Domains signature.lower) {Y : Diagram.{m,m,m} J}
  (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y)

/-- A host operand judgement reads a token in the particular sort and
    cube resolved by a slot. Each dependent test is decided on the actual
    tuple, and the model supplies rows as data on admitted tuples. -/
structure Kernel (Token : Type v) where
  positions : ∀ op : signature.lower.Operation, Layout (signature.lower.head op).inputs.scope.Variable
  guards : ∀ op : signature.lower.Operation, Layout ((domains.context op).Guard)
  read : ∀ {i : J.Obj} {d : Nat}, Token → Option ((Y.carrier i).At d)
  operand : ∀ {i : J.Obj} {d : Nat}, Token → (Y.carrier i).At d → Prop
  read_exact : ∀ {i : J.Obj} {d : Nat} (token : Token) (value : (Y.carrier i).At d),
    read token = some value ↔ operand token value
  test : ∀ (op : signature.lower.Operation) (env : (signature.lower.head op).inputs.scope.Env Y)
    (guard : (domains.context op).Guard), Decidable (((domains.context op).test C guard).Holds records env)
  row : ∀ (op : signature.lower.Operation) (env : (signature.lower.head op).inputs.scope.Env Y),
    (domains.context op).Valid records env → {actual : records.Row op // ∀ slot, records.input actual slot = env slot}

namespace Kernel

variable {Token : Type v} (kernel : Kernel domains records Token)
  (full : LedgerIteration.FullTarget records (domains.templates C))

abbrev Inputs (op : signature.lower.Operation) := (signature.lower.head op).inputs.scope.Env Y

def convert (op : signature.lower.Operation) (count : Nat) (slots : Fin count → Token)
    (sized : count = (kernel.positions op).size) : Option ((Inputs (Y := Y) (signature := signature) op)) :=
  let positions := kernel.positions op
  let read : (i : Fin positions.size) → Option ((Y.carrier ((signature.lower.head op).inputs.scope.sort (positions.slot i))).At
      ((signature.lower.head op).inputs.scope.cube (positions.slot i))) :=
    fun i => kernel.read (slots (Fin.cast sized.symm i))
  (Finite.tables positions.size read).map positions.restore

def OperandJudgements (op : signature.lower.Operation) (count : Nat) (slots : Fin count → Token)
    (sized : count = (kernel.positions op).size) (env : Inputs (Y := Y) (signature := signature) op) : Prop :=
  let layout := kernel.positions op
  ∀ position : Fin layout.size, kernel.operand (slots (Fin.cast sized.symm position)) (env (layout.slot position))

theorem convert_iff (op : signature.lower.Operation) (count : Nat) (slots : Fin count → Token)
    (sized : count = (kernel.positions op).size) (env : Inputs (Y := Y) (signature := signature) op) :
    convert domains records kernel op count slots sized = some env ↔
      OperandJudgements domains records kernel op count slots sized env := by
  let layout := kernel.positions op
  unfold convert
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨table, evaluated, rfl⟩ position
    have selected := (Finite.tables_eq_some layout.size _ _).mp evaluated position
    have restored := layout.restore_at
      (Entry := fun name => ((Y.carrier ((signature.lower.head op).inputs.scope.sort name)).At
        ((signature.lower.head op).inputs.scope.cube name))) table position
    exact (kernel.read_exact _ _).mp (selected.trans (congrArg some restored.symm))
  · intro admitted
    refine ⟨fun i => env (layout.slot i), (Finite.tables_eq_some layout.size _ _).mpr fun i => ?_, layout.restore_lookup env⟩
    exact (kernel.read_exact _ _).mpr (admitted i)

def GeneratedDomain (op : signature.lower.Operation) (env : (Inputs (Y := Y) (signature := signature) op)) : Prop :=
  ∀ guard, ((domains.context op).test C guard).Holds records env

theorem generated_domain_iff (full : LedgerIteration.FullTarget records (domains.templates C)) (op : signature.lower.Operation) (env : (Inputs (Y := Y) (signature := signature) op)) :
    GeneratedDomain domains records op env ↔ (domains.context op).Valid records env :=
  ((domains.context op).valid_iff_checks records full.functional env).symm

def decideDomain (op : signature.lower.Operation) (env : (Inputs (Y := Y) (signature := signature) op)) :
    Decidable (GeneratedDomain domains records op env) :=
  let layout := kernel.guards op
  match Finite.all layout.size _ (fun index => kernel.test op env (layout.slot index)) with
  | .isTrue all => .isTrue fun guard => (layout.slot_number guard) ▸ all (layout.number guard)
  | .isFalse absent => .isFalse fun all => absent (fun i => all (layout.slot i))

/-- Raw constructor input consists of the head, the external argument tape,
    and the number and tokens of retained operands. -/
structure Call (Token : Type v) where
  head : Nat
  external : List Nat
  count : Nat
  operands : Fin count → Token

structure Checked (raw : Call Token) where
  operation : signature.lower.Operation
  headReads : registry.resolves raw.head raw.external (signature.decode operation)
  countMatches : raw.count = (kernel.positions operation).size
  inputs : (Inputs (Y := Y) (signature := signature) operation)
  operandsRead : OperandJudgements domains records kernel operation raw.count raw.operands countMatches inputs
  domain : (domains.context operation).Valid records inputs
  row : records.Row operation
  rowInputs : ∀ slot, records.input row slot = inputs slot

/-- Look up the actual interleaved operation, type its retained inputs,
    run the dependent domain tests, then assign its actual row. -/
def check (raw : Call Token) : Option (Checked registry domains records kernel raw) := do
  let ⟨operation, headReads⟩ ← registry.check raw.head raw.external
  if sized : raw.count = (kernel.positions operation).size then
    let ⟨inputs, found⟩ ← (convert domains records kernel operation raw.count raw.operands sized).attach
    match decideDomain domains records kernel operation inputs with
    | .isFalse _ => none
    | .isTrue verified =>
      let typed := (convert_iff domains records kernel operation raw.count raw.operands sized inputs).mp found
      let domain := (generated_domain_iff domains records full operation inputs).mp verified
      let ⟨row, agreement⟩ := kernel.row operation inputs domain
      return ⟨operation, headReads, sized, inputs, typed, domain, row, agreement⟩
  else none

def Checked.value {raw : Call Token} (checked : Checked registry domains records kernel raw) :
    (Y.carrier (signature.lower.head checked.operation).sort).At (signature.lower.head checked.operation).cube :=
  records.output checked.row

/-- All source premises for a retained-operand call. The signed
    restrictions and projected index checks are the actual telescope tests. -/
def Admitted (raw : Call Token) : Prop :=
  ∃ op : signature.lower.Operation,
    registry.resolves raw.head raw.external (signature.decode op) ∧
      ∃ sized : raw.count = (kernel.positions op).size, ∃ inputs : Inputs (Y := Y) (signature := signature) op,
        OperandJudgements domains records kernel op raw.count raw.operands sized inputs ∧
          (domains.context op).Valid records inputs

private theorem head_if (root : Nat) (external : List Nat) (op : signature.lower.Operation)
    (reads : registry.resolves root external (signature.decode op)) :
    registry.check root external = some ⟨op, reads⟩ := by
  unfold Registry.check
  refine Option.map_eq_some_iff.mpr ⟨⟨signature.decode op, reads⟩, ?_, ?_⟩
  · exact (Option.attachWith_eq_some_iff _).mpr ((registry.lookup_iff root external _).mpr reads)
  · exact Subtype.ext (signature.encode_decode op)

/-- Success is exact for the source lookup, the typed retained operands
    and membership in their computed dependent fibres. -/
theorem check_succeeds (full : LedgerIteration.FullTarget records (domains.templates C)) (raw : Call Token) :
    (∃ accepted, check registry domains records kernel full raw = some accepted) ↔
      Admitted registry domains records kernel raw := by
  constructor
  · rintro ⟨accepted, _⟩
    exact ⟨accepted.operation, accepted.headReads, accepted.countMatches, accepted.inputs,
      accepted.operandsRead, accepted.domain⟩
  · rintro ⟨op, reads, sized, env, typed, domain⟩
    let found := (convert_iff domains records kernel op raw.count raw.operands sized env).mpr typed
    let attached := Option.attach_eq_some _ ⟨env, found⟩
    unfold check
    rw [head_if registry raw.head raw.external op reads]
    dsimp
    rw [dite_eq_left sized, attached]
    simp only [Option.bind]
    have passed := (generated_domain_iff domains records full op env).mpr domain
    cases test : decideDomain domains records kernel op env with
    | isFalse refused => exact (refused passed).elim
    | isTrue valid => exact ⟨_, rfl⟩

theorem check_rejects (full : LedgerIteration.FullTarget records (domains.templates C)) (raw : Call Token) :
    check registry domains records kernel full raw = none ↔ ¬ Admitted registry domains records kernel raw := by
  constructor
  · intro failed admits
    obtain ⟨accepted, found⟩ := (check_succeeds registry domains records kernel full raw).mpr admits
    rw [failed] at found
    cases found
  · intro no
    cases split : check registry domains records kernel full raw with
    | none => rfl
    | some accepted => exact (no ((check_succeeds registry domains records kernel full raw).mp ⟨accepted, split⟩)).elim

/-- The actual checked value is the interpretation of the constructor
    applied to any recursively verified expressions for the checked tuple. -/
theorem Checked.evaluates {raw : Call Token} (checked : Checked registry domains records kernel raw)
    {scope : DemandScope.{m,m,m} J} (env : scope.Env Y)
    (entries : ∀ slot : (signature.lower.head checked.operation).inputs.scope.Variable,
      Signature.Code signature.lower scope ((signature.lower.head checked.operation).inputs.scope.sort slot)
        ((signature.lower.head checked.operation).inputs.scope.cube slot))
    (evaluated : ∀ slot, DemandTerm.Eval records env ((entries slot).lower C) (checked.inputs slot)) :
    DemandTerm.Eval records env
      ((Signature.Code.apply checked.operation entries).lower C) (Checked.value registry domains records kernel checked) :=
  .call (fun slot => (entries slot).lower C) checked.row
    (fun slot => (checked.rowInputs slot).symm ▸ evaluated slot)

end Kernel
end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ConstructorOperands
