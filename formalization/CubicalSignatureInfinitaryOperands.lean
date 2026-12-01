import CubicalSignatureUnifiedSurface

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.InfinitaryOperands

open ConstructorOperands

universe m u v w

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} (registry : HeadResolution.Registry signature)
  (domains : Signature.Domains signature.lower) {Y : Diagram.{m,m,m} J}
  (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y)

abbrev Slot (op : signature.lower.Operation) := (signature.lower.head op).inputs.scope.Variable

abbrev SlotValue (Y : Diagram.{m,m,m} J) (op : signature.lower.Operation) (slot : Slot op) :=
  (Y.carrier ((signature.lower.head op).inputs.scope.sort slot)).At ((signature.lower.head op).inputs.scope.cube slot)

abbrev Inputs (Y : Diagram.{m,m,m} J) (op : signature.lower.Operation) :=
  (signature.lower.head op).inputs.scope.Env Y

/-- A source function supplies an expression at every slot of the selected head.
    The source head and external tags still go through the ordinary registry. -/
structure Call (Raw : Type w) where
  head : Nat
  external : List Nat
  operand : ∀ op : signature.lower.Operation,
    registry.resolves head external (signature.decode op) → Slot op → Raw

/-- The common host operations, independent of the size of the retained arity
    or of the set of generated guards. -/
structure Host (Token : Type v) where
  read : ∀ {i : J.Obj} {d : Nat}, Token → Option ((Y.carrier i).At d)
  operand : ∀ {i : J.Obj} {d : Nat}, Token → (Y.carrier i).At d → Prop
  read_exact : ∀ {i : J.Obj} {d : Nat} (token : Token) (value : (Y.carrier i).At d),
    read token = some value ↔ operand token value
  row : ∀ (op : signature.lower.Operation) (env : Inputs Y op),
    (domains.context op).Valid records env →
      {actual : records.Row op // ∀ slot, records.input actual slot = env slot}

def Host.ofFinite {Token : Type v} (kernel : Kernel domains records Token) : Host domains records Token :=
  ⟨kernel.read, kernel.operand, kernel.read_exact, kernel.row⟩

namespace Pointwise

/-- A proof of definedness lets the elaborator compute any requested entry.
    Forming the table performs no search over the index type. -/
def collect {I : Type m} {A : I → Type v} (read : ∀ i, Option (A i))
    (defined : ∀ i, (read i).isSome) : ∀ i, A i :=
  fun i => (read i).get (defined i)

theorem collect_iff {I : Type m} {A : I → Type v} (read : ∀ i, Option (A i))
    (defined : ∀ i, (read i).isSome) (actual : ∀ i, A i) :
    collect read defined = actual ↔ ∀ i, read i = some (actual i) := by
  constructor
  · rintro rfl i
    exact (Option.some_get (defined i)).symm
  · intro agrees
    exact funext fun i => Option.get_of_eq_some (defined i) (agrees i)

theorem defined_iff {I : Type m} {A : I → Type v} (read : ∀ i, Option (A i)) :
    (∀ i, (read i).isSome) ↔ ∃ actual : ∀ i, A i, ∀ i, read i = some (actual i) := by
  constructor
  · intro defined
    exact ⟨collect read defined, (collect_iff read defined _).mp rfl⟩
  · rintro ⟨actual, agrees⟩ i
    exact Option.isSome_of_eq_some (agrees i)

end Pointwise

variable {Raw : Type w} {Token : Type v} (host : Host domains records Token)
  (compile : Raw → Option Token) (written : Call registry Raw)

def CheckedHead := {op : signature.lower.Operation // registry.resolves written.head written.external (signature.decode op)}

def lookup : Option (CheckedHead registry written) :=
  registry.check written.head written.external

theorem lookup_found (head : CheckedHead registry written) :
    lookup registry written = some head := by
  unfold lookup HeadResolution.Registry.check
  refine Option.map_eq_some_iff.mpr ⟨⟨signature.decode head.val, head.property⟩, ?_, ?_⟩
  · exact (Option.attachWith_eq_some_iff _).mpr ((registry.lookup_iff _ _ _).mpr head.property)
  · exact Subtype.ext (signature.encode_decode head.val)

def reads (head : CheckedHead registry written) (slot : Slot head.val) : Option (SlotValue Y head.val slot) :=
  (compile (written.operand head.val head.property slot)).bind host.read

def OperandJudgement (head : CheckedHead registry written) (slot : Slot head.val)
    (value : SlotValue Y head.val slot) : Prop :=
  ∃ actual, compile (written.operand head.val head.property slot) = some actual ∧ host.operand actual value

theorem reads_iff (head : CheckedHead registry written) (slot : Slot head.val) (value : SlotValue Y head.val slot) :
    reads registry domains records host compile written head slot = some value ↔
    OperandJudgement registry domains records host compile written head slot value := by
  unfold reads OperandJudgement
  rw [Option.bind_eq_some_iff]
  exact exists_congr fun token => and_congr_right fun _ => host.read_exact token value

/-- Both proof fields quantify over the actual entire retained arity and the
    actual entire generated guard type. -/
structure Certificate (head : CheckedHead registry written) : Type where
  defined : ∀ slot, (reads registry domains records host compile written head slot).isSome
  guards : Kernel.GeneratedDomain domains records head.val
    (Pointwise.collect (reads registry domains records host compile written head) defined)

namespace Certificate

variable {registry domains records host compile written}
  {head : CheckedHead registry written} (cert : Certificate registry domains records host compile written head)

def inputs : Inputs Y head.val :=
  Pointwise.collect (reads registry domains records host compile written head) cert.defined

theorem operand (slot : Slot head.val) :
    OperandJudgement registry domains records host compile written head slot (cert.inputs slot) :=
  (reads_iff registry domains records host compile written head slot _).mp (Option.some_get (cert.defined slot)).symm

theorem domain (full : LedgerIteration.FullTarget records (domains.templates C)) :
    (domains.context head.val).Valid records cert.inputs :=
  (Kernel.generated_domain_iff domains records full head.val cert.inputs).mp cert.guards

def row (full : LedgerIteration.FullTarget records (domains.templates C)) :
    {actual : records.Row head.val // ∀ slot, records.input actual slot = cert.inputs slot} :=
  host.row head.val cert.inputs (cert.domain full)

def value (full : LedgerIteration.FullTarget records (domains.templates C)) :
    (Y.carrier (signature.lower.head head.val).sort).At (signature.lower.head head.val).cube :=
  records.output (cert.row full).val

theorem value_of_row (full : LedgerIteration.FullTarget records (domains.templates C))
    (other : records.Row head.val) (agrees : ∀ slot, records.input other slot = cert.inputs slot) :
    cert.value full = records.output other :=
  full.functional (cert.row full).val other fun slot => ((cert.row full).property slot).trans (agrees slot).symm

/-- The selected output is the evaluation of the actual infinitary application,
    with the same semantic constructor rule used by the finite checker. -/
theorem evaluates (full : LedgerIteration.FullTarget records (domains.templates C))
    {scope : DemandScope.{m,m,m} J} (env : scope.Env Y)
    (entries : ∀ slot : Slot head.val,
      Signature.Code signature.lower scope ((signature.lower.head head.val).inputs.scope.sort slot)
        ((signature.lower.head head.val).inputs.scope.cube slot))
    (evaluated : ∀ slot, DemandTerm.Eval records env ((entries slot).lower C) (cert.inputs slot)) :
    DemandTerm.Eval records env ((Signature.Code.apply head.val entries).lower C) (cert.value full) :=
  .call (fun slot => (entries slot).lower C) (cert.row full).val
    (fun slot => ((cert.row full).property slot).symm ▸ evaluated slot)

end Certificate

/-- The declarative judgement uses ordinary operand and dependent fibre
    premises, rather than mentioning the certificate machinery. -/
def Admitted (head : CheckedHead registry written) : Prop :=
  ∃ inputs : Inputs Y head.val,
    (∀ slot, OperandJudgement registry domains records host compile written head slot (inputs slot)) ∧
      (domains.context head.val).Valid records inputs

theorem certificate_iff (full : LedgerIteration.FullTarget records (domains.templates C))
    (head : CheckedHead registry written) :
    Nonempty (Certificate registry domains records host compile written head) ↔
      Admitted registry domains records host compile written head := by
  constructor
  · rintro ⟨cert⟩
    exact ⟨cert.inputs, cert.operand, cert.domain full⟩
  · rintro ⟨inputs, typed, valid⟩
    have readsAt : ∀ slot, reads registry domains records host compile written head slot = some (inputs slot) :=
      fun slot => (reads_iff registry domains records host compile written head slot _).mpr (typed slot)
    let defined := fun slot => Option.isSome_of_eq_some (readsAt slot)
    have agrees := (Pointwise.collect_iff _ defined inputs).mpr readsAt
    exact ⟨⟨defined, agrees.symm ▸ (Kernel.generated_domain_iff domains records full head.val inputs).mpr valid⟩⟩

/-- An individual ill-typed slot is a finite rejection witness, even when
    the slot family and its dependent guard type are infinite. -/
theorem reject_operand (head : CheckedHead registry written) (slot : Slot head.val)
    (missing : reads registry domains records host compile written head slot = none) :
    ¬ Admitted registry domains records host compile written head := by
  rintro ⟨inputs, typed, _⟩
  have found := (reads_iff registry domains records host compile written head slot _).mpr (typed slot)
  rw [missing] at found
  cases found

theorem reject_guard (full : LedgerIteration.FullTarget records (domains.templates C))
    (head : CheckedHead registry written)
    (defined : ∀ slot, (reads registry domains records host compile written head slot).isSome)
    (guard : (domains.context head.val).Guard)
    (failed : ¬ ((domains.context head.val).test C guard).Holds records
      (Pointwise.collect (reads registry domains records host compile written head) defined)) :
    ¬ Admitted registry domains records host compile written head := by
  rintro ⟨inputs, typed, valid⟩
  have agrees := (Pointwise.collect_iff _ defined inputs).mpr
    (fun slot => (reads_iff registry domains records host compile written head slot _).mpr (typed slot))
  exact failed (agrees.symm ▸ (Kernel.generated_domain_iff domains records full head.val inputs).mpr valid guard)

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.InfinitaryOperands

namespace NatCubical.Glue.Sections.SignatureUnifiedSurface

open SignatureIdentityCompiler SignatureSurface
open NatCubical.Glue.Sections.PrincipalMatching
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors

universe m u

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} (registry : HeadResolution.Registry signature)
  (domains : Signature.Domains signature.lower) {Y : Diagram.{m,m,m} J}
  (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y)

/-- The same lexical reader handles each member of the source array.
    Its constructor callback may check other finite applications even
    when this operation's arity has no finite layout. -/
structure InfinitaryEnvironment where
  localCompiler : LocalCompiler.{u}
  host : ∀ Γ : Context.{u}, InfinitaryOperands.Host domains records (Synthesized Γ)
  result : ∀ (Γ : Context.{u}) (op : signature.lower.Operation),
    ResultName Γ (Y.carrier (signature.lower.head op).sort) (signature.lower.head op).cube

namespace InfinitaryEnvironment

variable (environment : InfinitaryEnvironment domains records)
  {Γ : Context.{u}} (locals : List (Synthesized Γ))
  (written : InfinitaryOperands.Call registry Raw)

abbrev Certificate (head : InfinitaryOperands.CheckedHead registry written) :=
  InfinitaryOperands.Certificate registry domains records (environment.host Γ)
    (Raw.elaborateWith environment.localCompiler Γ locals) written head

def finish (full : LedgerIteration.FullTarget records (domains.templates C))
    {head : InfinitaryOperands.CheckedHead registry written}
    (cert : Certificate registry domains records environment locals written head) :
    Synthesized Γ :=
  (environment.result Γ head.val).read (cert.value full)

/-- Look up the operation using the ordinary external tape, then consume
    a pointwise certificate for the resulting source operands. The supplier
    may itself be partial. -/
def elaborate (full : LedgerIteration.FullTarget records (domains.templates C))
    (supply : ∀ head, Option (Certificate registry domains records environment locals written head)) :
    Option (Synthesized Γ) :=
  (InfinitaryOperands.lookup registry written).bind fun head =>
    (supply head).map (finish registry domains records environment locals written full)

theorem certified_iff (full : LedgerIteration.FullTarget records (domains.templates C))
    (head : InfinitaryOperands.CheckedHead registry written) :
    Nonempty (Certificate registry domains records environment locals written head) ↔
      ∃ inputs : InfinitaryOperands.Inputs Y head.val,
        (∀ slot, ∃ child,
          Raw.elaborateWith environment.localCompiler Γ locals (written.operand head.val head.property slot) = some child ∧
          (environment.host Γ).operand child (inputs slot)) ∧
        (domains.context head.val).Valid records inputs :=
  InfinitaryOperands.certificate_iff registry domains records _ _ written full head

theorem elaborate_some (full : LedgerIteration.FullTarget records (domains.templates C))
    (supply : ∀ head, Option (Certificate registry domains records environment locals written head))
    {head : InfinitaryOperands.CheckedHead registry written}
    (named : InfinitaryOperands.lookup registry written = some head)
    {cert : Certificate registry domains records environment locals written head}
    (supplied : supply head = some cert) :
    elaborate registry domains records environment locals written full supply =
      some (finish registry domains records environment locals written full cert) := by
  unfold elaborate
  rw [named]
  change (supply head).map _ = _
  rw [supplied]
  rfl

/-- A synthesized result from an arbitrary-index constructor can be used
    as a lexical value by the same raw J and constructor compiler. -/
theorem result_bound (full : LedgerIteration.FullTarget records (domains.templates C))
    {head : InfinitaryOperands.CheckedHead registry written}
    (cert : Certificate registry domains records environment locals written head) :
    let value := finish registry domains records environment locals written full cert
    Raw.elaborateWith environment.localCompiler Γ (value :: locals) (.localVar 0) = some value :=
  rfl

end InfinitaryEnvironment
end NatCubical.Glue.Sections.SignatureUnifiedSurface

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.InfinitaryOperands.Examples

open BoundSides (CubeSub)
open ConstructorOperands (Kernel)
open LedgerIteration

private def sorts : SortCategory where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  thenDo _ _ := ()
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

private def values : Presheaf where
  At _ := Nat
  restrict value _ := value
  identity _ := rfl
  compose _ _ _ := rfl
  congruent {_ _} _ {_ _} _ := rfl

private def model : Diagram sorts where
  carrier _ := values
  arrow _ := ⟨fun value => value, fun _ _ => rfl⟩
  identity _ := rfl
  compose _ _ _ := rfl

private def chain : DiagramChain DirectedStages.natural sorts where
  stage _ := model
  advance _ := ⟨fun _ => ⟨fun value => value, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  identity _ := rfl
  compose _ _ _ := rfl

private def signature : InterleavedSignature sorts where
  Constructor := Unit
  declare _ := .small () 0 (.smallProduct Nat (fun _ => ()) (fun _ => 0) (.result () 0))

private def registry : HeadResolution.Registry signature where
  constructors :=
    { read := fun name => if name = 0 then some () else none
      denotes := fun name _ => name = 0
      exact_read := by intro name value; cases value; simp }
  binders _ := .small (.smallProduct .result)

private def prefixSlot (op : signature.lower.Operation) : Slot op := .inl (.inr PUnit.unit)
private def arraySlot (op : signature.lower.Operation) (index : Nat) : Slot op := .inr index

private abbrev initial : Arity sorts := Arity.empty.small () 0

private def fibre : Signature.IndexAt signature.lower initial.scope () 0 where
  parent := ()
  indexCube := 0
  project := ()
  restrict := CubeSub.identity
  expected := Signature.Code.var (sig := signature.lower) (scope := initial.scope) (Sum.inr PUnit.unit)

private def domains : Signature.Domains signature.lower where
  context _ := .extend (.extend .empty (fun _ => none)) (fun _ => some fibre)

private def Matches (op : signature.lower.Operation) (inputs : Inputs model op) : Prop :=
  ∀ index, inputs (arraySlot op index) = inputs (prefixSlot op)

private def records : DemandInterpretation (signature.lower.profile chain) model where
  Row op := {inputs : Inputs model op // Matches op inputs}
  input row slot := row.val slot
  output {op} row := Nat.succ (row.val (arraySlot op 4096))

private theorem functional : TargetEvaluation.Functional records := by
  intro op first last same
  exact congrArg Nat.succ (same (arraySlot op 4096))

private theorem valid_iff (op : signature.lower.Operation) (inputs : Inputs model op) :
    (domains.context op).Valid records inputs ↔ Matches op inputs := by
  constructor
  · rintro ⟨_, evaluate⟩ index
    let witness := evaluate ⟨index, rfl⟩
    have equality : inputs (prefixSlot op) = inputs (arraySlot op index) :=
      TargetEvaluation.inspect records _ witness
    exact equality.symm
  · intro allFit
    refine ⟨⟨True.intro, ?_⟩, ?_⟩
    · intro impossible
      cases impossible.property
    · rintro ⟨index, valid⟩
      change DemandTerm.Eval records (fun name => inputs (.inl name)) (DemandTerm.var (scope := initial.scope) (Sum.inr PUnit.unit))
        (inputs (arraySlot op index))
      rw [allFit index]
      exact DemandTerm.Eval.var (scope := initial.scope) (Sum.inr PUnit.unit)

private theorem full : FullTarget records (domains.templates chain) where
  functional := functional
  eligible input tested :=
    let valid := ((domains.context _).valid_iff_checks records functional input).mpr tested
    ⟨⟨input, (valid_iff _ input).mp valid⟩, fun _ => rfl⟩
  reverse row guard :=
    let valid := (valid_iff _ row.val).mpr row.property
    ((domains.context _).valid_iff_checks records functional row.val).mp valid guard

private def host : Host domains records Nat where
  read := fun token => some token
  operand := fun token value => token = value
  read_exact := fun _ _ => ⟨Option.some.inj, congrArg some⟩
  row operation inputs valid := ⟨⟨inputs, (valid_iff operation inputs).mp valid⟩, fun _ => rfl⟩

private def written (family : Nat → Nat) : Call registry Nat where
  head := 0
  external := []
  operand _ _ := Sum.elim (Sum.elim PEmpty.elim (fun _ => 7)) family

private def compile (token : Nat) : Option Nat := some token

private def head (family : Nat → Nat) : CheckedHead registry (written family) :=
  ⟨⟨(), PUnit.unit⟩, ⟨rfl, rfl⟩⟩

private theorem defined (family : Nat → Nat) :
    ∀ slot, (reads registry domains records host compile (written family) (head family) slot).isSome :=
  fun _ => rfl

private def good : Certificate registry domains records host compile (written (fun _ => 7)) (head (fun _ => 7)) where
  defined := defined _
  guards :=
    (Kernel.generated_domain_iff domains records full _ _).mpr ((valid_iff _ _).mpr (fun _ => rfl))

/-- The selected head retains the entire family and computes a value at
    any requested index, including the coordinate selected by the actual row. -/
theorem countable_row_reads (index : Nat) : good.inputs (arraySlot _ index) = (7 : Nat) := rfl

example : lookup registry (written (fun _ => 7)) = some (head (fun _ => 7)) := rfl

theorem countable_row_computes : good.value full = (8 : Nat) := rfl

private def changed (marker index : Nat) : Nat := if index = marker then 8 else 7

private theorem changed_at (marker index : Nat) :
    Pointwise.collect (reads registry domains records host compile (written (changed marker)) (head (changed marker)))
      (defined (changed marker)) (arraySlot _ index) = (changed marker index : Nat) := rfl

/-- For every prefix length there is a source call that agrees at every
    earlier index and is refuted by the next dependent guard. -/
theorem finite_prefix_insufficient (marker : Nat) :
    (∀ index < marker,
      Pointwise.collect (reads registry domains records host compile (written (changed marker)) (head (changed marker)))
        (defined (changed marker)) (arraySlot _ index) = (7 : Nat)) ∧
    ¬ Admitted registry domains records host compile (written (changed marker)) (head (changed marker)) := by
  constructor
  · intro index before
    rw [changed_at, changed, ite_eq_right (Nat.ne_of_lt before)]
  · rintro ⟨inputs, typed, admitted⟩
    have same := (Pointwise.collect_iff _ (defined (changed marker)) inputs).mpr
      (fun slot => (reads_iff registry domains records host compile (written (changed marker))
        (head (changed marker)) slot _).mpr (typed slot))
    cases same
    have atChanged := (valid_iff _ _).mp admitted marker
    change Pointwise.collect (reads registry domains records host compile (written (changed marker)) (head (changed marker)))
      (defined (changed marker)) (arraySlot _ marker) = (7 : Nat) at atChanged
    rw [changed_at, changed, ite_eq_left rfl] at atChanged
    exact (by decide : (8 : Nat) ≠ 7) atChanged

theorem late_guard_rejects :
    ¬ Admitted registry domains records host compile (written (changed 4096)) (head (changed 4096)) :=
  (finite_prefix_insufficient 4096).2

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.InfinitaryOperands.Examples
