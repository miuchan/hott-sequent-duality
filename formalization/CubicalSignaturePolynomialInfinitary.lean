import CubicalSignatureIndexPolynomials
import CubicalSignatureVaryingInfinitary

namespace NatCubical.Glue.Sections.SignaturePolynomialInfinitary

open PrincipalMatching PrincipalMatching.DecodedConstructors
open InfinitaryOperands (Slot Inputs)
open SignatureVaryingInfinitary (naturalDiagram arity address address_sort address_cube NumeralNames)
open NatCubical.SignatureIndexPolynomials (Formula)
open BoundSides (CubeSub)

/-- An operand can read an earlier retained group at a position
    computed from its own index and previously retained input values. -/
inductive InputExpr (count : Nat) where
  | index
  | numeral (n : Nat)
  | add (left right : InputExpr count)
  | mul (left right : InputExpr count)
  | read (group : Fin count) (index : InputExpr count)

namespace InputExpr

variable {count : Nat}

def evaluate (prior : Fin count → Nat → Nat) (index : Nat) : InputExpr count → Nat
  | .index => index
  | .numeral n => n
  | .add left right => left.evaluate prior index + right.evaluate prior index
  | .mul left right => left.evaluate prior index * right.evaluate prior index
  | .read group position => prior group (position.evaluate prior index)

def symbol (prior : Fin count → Formula) : InputExpr count → Formula
  | .index => .index
  | .numeral n => .numeral n
  | .add left right => .add (left.symbol prior) (right.symbol prior)
  | .mul left right => .mul (left.symbol prior) (right.symbol prior)
  | .read group position => .compose (prior group) (position.symbol prior)

theorem symbol_correct (prior : Fin count → Nat → Nat) (symbols : Fin count → Formula)
    (agrees : ∀ group index, (symbols group).eval index = prior group index) (index : Nat) :
    (body : InputExpr count) → (body.symbol symbols).eval index = body.evaluate prior index
  | .index => rfl
  | .numeral _ => rfl
  | .add left right => by
    rw [symbol, Formula.eval, left.symbol_correct prior symbols agrees index,
      right.symbol_correct prior symbols agrees index, evaluate]
  | .mul left right => by
    rw [symbol, Formula.eval, left.symbol_correct prior symbols agrees index,
      right.symbol_correct prior symbols agrees index, evaluate]
  | .read group position => by
    rw [symbol, Formula.eval, position.symbol_correct prior symbols agrees index, evaluate, agrees]

end InputExpr

/-- Later source groups can use earlier groups, including repeated
    index-dependent reads. Recursion is on the written telescope. -/
inductive Program : Nat → Type where
  | empty : Program 0
  | extend {count} (prior : Program count) (expression : InputExpr count) : Program (count+1)

namespace Program

def evaluate : ∀ {count}, Program count → Fin count → Nat → Nat
  | _, .empty => fun absent => absent.elim0
  | _, .extend prior expression =>
    fun group index => Fin.cases (motive := fun _ => Nat)
      (expression.evaluate prior.evaluate index) (fun before => prior.evaluate before index) group

def symbols : ∀ {count}, Program count → Fin count → Formula
  | _, .empty => fun absent => absent.elim0
  | _, .extend prior expression =>
    fun group => Fin.cases (motive := fun _ => Formula) (expression.symbol prior.symbols) prior.symbols group

theorem symbols_correct : ∀ {count} (program : Program count) (group : Fin count) (index : Nat),
    (program.symbols group).eval index = program.evaluate group index
  | _, .empty, absent, _ => absent.elim0
  | count+1, .extend prior expr, group, index => by
    refine Fin.cases (motive := fun i => ((Program.extend prior expr).symbols i).eval index =
      (Program.extend prior expr).evaluate i index) ?_ (fun before => ?_) group
    · exact expr.symbol_correct prior.evaluate prior.symbols (symbols_correct prior) index
    · simpa only [symbols, evaluate, Fin.cases_succ] using symbols_correct prior before index

end Program

variable {J : SortCategory.{0,0}} (sort : J.Obj)

def tuple : (count : Nat) → (Fin count → Nat → Nat) → (arity sort count).scope.Env (naturalDiagram J)
  | 0, _, impossible => impossible.elim
  | count+1, input, .inl old => tuple count (fun i => input i.succ) old
  | _+1, input, .inr index => input 0 index

theorem tuple_address : (count : Nat) → (input : Fin count → Nat → Nat) →
    (group : Fin count) → (index : Nat) →
    tuple sort count input (address sort count group index) = input group index
  | 0, _, absent, _ => absent.elim0
  | count+1, input, group, index => by
    refine Fin.cases (motive := fun i =>
      tuple sort (count+1) input (address sort (count+1) i index) = input i index) ?_ (fun before => ?_) group
    · rfl
    · have located : address sort (count+1) before.succ index = Sum.inl (address sort count before index) :=
        show Fin.cases (motive := fun _ => (arity sort count).scope.Variable ⊕ Nat)
          (.inr index) (fun old => .inl (address sort count old index)) before.succ = _ from Fin.cases_succ before
      rw [located]
      exact tuple_address count (fun i => input i.succ) before index

structure Link (count : Nat) where
  earlier : Fin count
  selector : Formula

inductive Telescope : Nat → Type where
  | empty : Telescope 0
  | extend {count : Nat} (prior : Telescope count) (link : Option (Link count)) : Telescope (count+1)

namespace Telescope

variable {signature : Signature J}

def indexAt {count : Nat} (link : Link count) (index : Nat) :
    Signature.IndexAt signature (arity sort count).scope sort 0 :=
  let selected := address sort count link.earlier (link.selector.eval index)
  { parent := (arity sort count).scope.sort selected
    indexCube := (arity sort count).scope.cube selected
    project := (address_sort sort count link.earlier (link.selector.eval index)).symm ▸ J.id sort
    restrict := (address_cube sort count link.earlier (link.selector.eval index)).symm ▸ CubeSub.identity
    expected := .var selected }

def context (signature : Signature J) : ∀ {count}, Telescope count → Signature.Context signature (arity sort count)
  | _, .empty => .empty
  | _, .extend prior link => .extend (context signature prior) (fun n => link.map (fun link => indexAt sort link n))

def Matches {count : Nat} (entries : Fin (count+1) → Formula) : Option (Link count) → Prop
  | none => True
  | some link => ∀ n, (entries 0).eval n = (entries link.earlier.succ).eval (link.selector.eval n)

def Valid : ∀ {count}, Telescope count → (Fin count → Formula) → Prop
  | _, .empty, _ => True
  | _, .extend prior link, entries =>
    prior.Valid (fun group => entries group.succ) ∧ Matches entries link

/-- A rejecting witness identifies a concrete position in the actual
    dependency telescope, with a proof that its guard fails. -/
inductive Failure : ∀ {count}, Telescope count → (Fin count → Formula) → Type where
  | earlier {count : Nat} {prior : Telescope count} {link : Option (Link count)}
      {entries : Fin (count+1) → Formula} :
      Failure prior (fun group => entries group.succ) → Failure (.extend prior link) entries
  | here {count : Nat} {prior : Telescope count} {link : Link count} {entries : Fin (count+1) → Formula}
      (index : Nat) (differs : (entries 0).eval index ≠ (entries link.earlier.succ).eval (link.selector.eval index)) :
      Failure (.extend prior (some link)) entries

namespace Failure

def location {count : Nat} {spec : Telescope count} {entries : Fin count → Formula} :
    Failure spec entries → Fin count × Nat
  | .earlier failure => let (group, index) := failure.location; (group.succ, index)
  | .here index _ => (0, index)

theorem rejects {count : Nat} {spec : Telescope count} {entries : Fin count → Formula}
    (failure : Failure spec entries) : ¬ spec.Valid entries := by
  induction failure with
  | earlier _ contra => exact fun accepted => contra accepted.1
  | here index differs => exact fun accepted => differs (accepted.2 index)

end Failure

/-- The decision is structural on the telescope. An individual link
    is checked by polynomial normalization and retains a failure index. -/
def solve : ∀ {count} (spec : Telescope count) (entries : Fin count → Formula),
    PSum (spec.Valid entries) (Failure spec entries)
  | _, .empty, _ => .inl True.intro
  | _, .extend prior link, entries =>
    match solve prior (fun group => entries group.succ) with
    | .inr failure => .inr (.earlier failure)
    | .inl good =>
      match link with
      | none => .inl ⟨good, True.intro⟩
      | some selected =>
        match (entries 0).compare (.compose (entries selected.earlier.succ) selected.selector) with
        | .inl checked => .inl ⟨good, checked⟩
        | .inr ⟨index, differs⟩ => .inr (.here index differs)

def Fits : ∀ {count}, Telescope count → (arity sort count).scope.Env (naturalDiagram J) → Prop
  | _, .empty, _ => True
  | count+1, .extend prior link, values =>
    Fits prior (fun slot => values (.inl slot)) ∧
      match link with
      | none => True
      | some selected => ∀ n, values (.inr n) =
          values (.inl (address sort count selected.earlier (selected.selector.eval n)))

theorem fits_symbols : ∀ {count} (spec : Telescope count) (entries : Fin count → Formula),
    spec.Fits sort (tuple sort count (fun group n => (entries group).eval n)) ↔ spec.Valid entries
  | _, .empty, _ => Iff.rfl
  | count+1, .extend prior link, entries => by
    cases link with
    | none =>
      exact and_congr (prior.fits_symbols (fun group => entries group.succ)) Iff.rfl
    | some selected =>
      refine and_congr (prior.fits_symbols (fun group => entries group.succ)) ?_
      change (∀ index, (entries 0).eval index = tuple sort count (fun group n => (entries group.succ).eval n)
        (address sort count selected.earlier (selected.selector.eval index))) ↔ _
      simp only [tuple_address, Matches]

variable {S : DirectedStages.{0}} {C : DiagramChain.{0,0,0,0} S J}

theorem domain_iff (records : DemandInterpretation (signature.profile C) (naturalDiagram J)) :
    ∀ {count} (spec : Telescope count) (values : (arity sort count).scope.Env (naturalDiagram J)),
    (spec.context sort signature).Valid records values ↔ spec.Fits sort values
  | _, .empty, _ => Iff.rfl
  | count+1, .extend prior link, values => by
    cases link with
    | none =>
      refine and_congr (prior.domain_iff records (fun slot => values (.inl slot))) ⟨fun _ => True.intro, ?_⟩
      rintro _ ⟨_, impossible⟩
      cases impossible
    | some selected =>
      refine and_congr (prior.domain_iff records (fun slot => values (.inl slot))) ?_
      let earlier : (arity sort count).scope.Env (naturalDiagram J) := fun slot => values (.inl slot)
      let select := fun n => address sort count selected.earlier (selected.selector.eval n)
      constructor
      · intro checked index
        have found := checked ⟨index, rfl⟩
        change DemandTerm.Eval records earlier (.var (select index)) (values (.inr index)) at found
        have same : earlier (select index) = values (.inr index) :=
          LedgerIteration.TargetEvaluation.inspect records earlier found
        exact same.symm
      · intro fits
        rintro ⟨index, _⟩
        change DemandTerm.Eval records earlier (.var (select index)) (values (.inr index))
        have same : values (.inr index) = earlier (select index) := fits index
        rw [same]
        exact .var (select index)

theorem domain_program_iff (records : DemandInterpretation (signature.profile C) (naturalDiagram J))
    {count : Nat} (spec : Telescope count) (program : Program count) :
    (spec.context sort signature).Valid records (tuple sort count program.evaluate) ↔ spec.Valid program.symbols := by
  have actual : program.evaluate = (fun group index => (program.symbols group).eval index) :=
    funext fun group => funext fun index => (program.symbols_correct group index).symm
  rw [actual]
  exact (spec.domain_iff sort records _).trans (spec.fits_symbols sort _)

namespace Failure

/-- The rejecting coordinate names a guard of the existing generated
    presentation, including its embeddings into all subsequent groups. -/
def guard (signature : Signature J) : ∀ {count} {spec : Telescope count} {entries : Fin count → Formula},
    Failure spec entries → (spec.context sort signature).Guard
  | _, _, _, .earlier failed => .inl (guard signature failed)
  | _, _, _, .here index _ => .inr ⟨index, rfl⟩

theorem bad_guard (records : DemandInterpretation (signature.profile C) (naturalDiagram J))
    (functional : LedgerIteration.TargetEvaluation.Functional records) :
    ∀ {count} {spec : Telescope count} {entries : Fin count → Formula} (failed : Failure spec entries),
      ¬ ((spec.context sort signature).test C (failed.guard sort signature)).Holds records
        (tuple sort count fun group index => (entries group).eval index)
  | count+1, _, entries, @earlier _ prior link _ failed => by
    let scope := (arity sort (count+1)).scope
    let values : scope.Env (naturalDiagram J) := tuple sort (count+1) fun group index => (entries group).eval index
    let earlierValues : (arity sort count).scope.Env (naturalDiagram J) := fun slot => values (.inl slot)
    let lift : DemandSubstitution (signature.profile C) (arity sort count).scope scope :=
      fun name => .var (scope := scope) (.inl name)
    let test := (prior.context sort signature).test C (failed.guard sort signature)
    have reads : ∀ name, DemandTerm.Eval records values (lift name) (earlierValues name) :=
      fun name => DemandTerm.Eval.var (scope := scope) (.inl name)
    intro holds
    change (test.substitutePositive lift).Holds records values at holds
    exact (failed.bad_guard records functional)
      ((DemandTest.holds_substitutePositive_iff lift reads functional test).mp holds)
  | count+1, _, entries, @here _ prior link _ index differs => by
    let scope := (arity sort (count+1)).scope
    let values : scope.Env (naturalDiagram J) := tuple sort (count+1) fun group n => (entries group).eval n
    let fibre := indexAt sort (signature := signature) link index
    let selected := address sort count link.earlier (link.selector.eval index)
    let observed : DemandTerm (signature.profile C) scope fibre.parent fibre.indexCube :=
      .project fibre.project (.restrict fibre.restrict (.var (scope := scope) (.inr index)))
    let expected : DemandTerm (signature.profile C) scope fibre.parent fibre.indexCube :=
      .var (scope := scope) (.inl selected)
    have actual : DemandTerm.Eval records values observed ((entries 0).eval index) :=
      .project fibre.project (.restrict fibre.restrict (DemandTerm.Eval.var (scope := scope) (.inr index)))
    intro holds
    change ∃ value, DemandTerm.Eval records values observed value ∧ DemandTerm.Eval records values expected value at holds
    obtain ⟨value, run, wanted⟩ := holds
    have fromObserved := LedgerIteration.TargetEvaluation.unique records values functional observed run actual
    have fromExpected : values (.inl selected) = value :=
      LedgerIteration.TargetEvaluation.inspect records values wanted
    exact differs (fromObserved.symm.trans (fromExpected.symm.trans
      (tuple_address sort count (fun group n => (entries group.succ).eval n) link.earlier (link.selector.eval index))))

theorem bad_guard_program (records : DemandInterpretation (signature.profile C) (naturalDiagram J))
    (functional : LedgerIteration.TargetEvaluation.Functional records)
    {count : Nat} {spec : Telescope count} (program : Program count) (failed : Failure spec program.symbols) :
    ¬ ((spec.context sort signature).test C (failed.guard sort signature)).Holds records
      (tuple sort count program.evaluate) := by
  have actual : program.evaluate = (fun group index => (program.symbols group).eval index) :=
    funext fun group => funext fun index => (program.symbols_correct group index).symm
  rw [actual]
  exact failed.bad_guard sort records functional

end Failure

end Telescope

universe v w

variable {S : DirectedStages.{0}} {C : DiagramChain.{0,0,0,0} S J}
  {signature : InterleavedSignature J} {domains : Signature.Domains signature.lower}
  (records : DemandInterpretation (signature.lower.profile C) (naturalDiagram J))

/-- The structural description is checked against the resolved signature.
    It adds no proof of any particular family's arithmetic side conditions. -/
structure Profile (op : signature.lower.Operation) where
  count : Nat
  telescope : Telescope count
  arity_eq : (signature.lower.head op).inputs = arity sort count
  context_eq : arity_eq ▸ domains.context op = telescope.context sort signature.lower

namespace Profile

variable {op : signature.lower.Operation} (profile : Profile sort (domains := domains) op)

def addressOf (slot : Slot op) : (arity sort profile.count).scope.Variable :=
  cast (congrArg (fun context => context.scope.Variable) profile.arity_eq) slot

def inputs (program : Program profile.count) : Inputs (naturalDiagram J) op :=
  fun slot => tuple sort profile.count program.evaluate (profile.addressOf sort slot)

private theorem valid_transport {first next : Arity J} (eq : first = next)
    (context : Signature.Context signature.lower first) (values : next.scope.Env (naturalDiagram J)) :
    context.Valid records (fun slot => values (cast (congrArg (fun context => context.scope.Variable) eq) slot)) ↔
      (eq ▸ context).Valid records values := by
  cases eq
  rfl

theorem valid_iff (program : Program profile.count) :
    (domains.context op).Valid records (profile.inputs sort program) ↔ profile.telescope.Valid program.symbols := by
  unfold inputs addressOf
  rw [valid_transport records profile.arity_eq, profile.context_eq]
  exact profile.telescope.domain_program_iff sort records program

private theorem bad_transport {first next : Arity J} (same : first = next)
    (context : Signature.Context signature.lower first) (values : next.scope.Env (naturalDiagram J))
    (found : ∃ guard : (same ▸ context).Guard,
      ¬ ((same ▸ context).test C guard).Holds records values) :
    ∃ guard : context.Guard, ¬ (context.test C guard).Holds records
      (fun (slot : first.scope.Variable) => values (cast (congrArg (fun arity => arity.scope.Variable) same) slot)) := by
  cases same
  exact found

/-- The symbolic diagnosis identifies a false guard in the actual
    resolved signature, on the literal operands of this program. -/
theorem bad_guard (functional : LedgerIteration.TargetEvaluation.Functional records)
    (program : Program profile.count) (failed : Telescope.Failure profile.telescope program.symbols) :
    ∃ guard : (domains.context op).Guard,
      ¬ ((domains.context op).test C guard).Holds records (profile.inputs sort program) := by
  unfold inputs addressOf
  apply bad_transport records profile.arity_eq
  rw [profile.context_eq]
  exact ⟨failed.guard sort signature.lower, failed.bad_guard_program sort records functional program⟩

end Profile

variable {Raw : Type v} {Token : Type w}
  (registry : HeadResolution.Registry signature)
  (profiles : ∀ op, Profile sort (domains := domains) op)
  (host : InfinitaryOperands.Host domains records Token)
  (compile : Raw → Option Token)

/-- Each resolved call supplies a polynomial input program. Its lowering
    records an independently evaluated numeral at every actual slot. -/
structure Call where
  name : Nat
  external : List Nat
  groups : ∀ op : signature.lower.Operation,
    registry.resolves name external (signature.decode op) → Program (profiles op).count

variable (names : NumeralNames records host compile) (written : Call sort registry profiles)

def lower : InfinitaryOperands.Call registry Raw where
  head := written.name
  external := written.external
  operand op resolved slot := names.source ((profiles op).inputs sort (written.groups op resolved) slot)

abbrev Head := InfinitaryOperands.CheckedHead registry (lower sort records registry profiles host compile names written)

private theorem reads_input (head : Head sort records registry profiles host compile names written) (slot : Slot head.val) :
    InfinitaryOperands.reads registry domains records host compile
        (lower sort records registry profiles host compile names written) head slot =
      some ((profiles head.val).inputs sort (written.groups head.val head.property) slot) := by
  let numerical := (profiles head.val).inputs sort (written.groups head.val head.property) slot
  exact Option.bind_eq_some_iff.mpr ⟨names.token numerical, names.parses numerical, names.reads _ _ numerical⟩

private def construct
    (full : LedgerIteration.FullTarget records (domains.templates C))
    (head : Head sort records registry profiles host compile names written)
    (accepted : (profiles head.val).telescope.Valid (written.groups head.val head.property).symbols) :
    InfinitaryOperands.Certificate registry domains records host compile
      (lower sort records registry profiles host compile names written) head :=
  let read := reads_input sort records registry profiles host compile names written head
  let defined := fun slot => Option.isSome_of_eq_some (read slot)
  let values := (profiles head.val).inputs sort (written.groups head.val head.property)
  let collected := (InfinitaryOperands.Pointwise.collect_iff _ defined values).mpr read
  let valid := ((profiles head.val).valid_iff sort records _).mpr accepted
  ⟨defined, collected.symm ▸ ((domains.context head.val).valid_iff_checks records full.functional values).mp valid⟩

structure Checked where
  head : Head sort records registry profiles host compile names written
  certificate : InfinitaryOperands.Certificate registry domains records host compile
    (lower sort records registry profiles host compile names written) head

inductive Outcome where
  | unresolved
  | invalid (head : Head sort records registry profiles host compile names written)
      (failure : Telescope.Failure (profiles head.val).telescope (written.groups head.val head.property).symbols)
  | accepted (checked : Checked sort records registry profiles host compile names written)

/-- Failed polynomial checks retain the selected operation and concrete
    rejecting slot. Successful checks assemble the actual operand row. -/
def diagnose (full : LedgerIteration.FullTarget records (domains.templates C)) :
    Outcome sort records registry profiles host compile names written :=
  match InfinitaryOperands.lookup registry (lower sort records registry profiles host compile names written) with
  | none => .unresolved
  | some head =>
    match (profiles head.val).telescope.solve (written.groups head.val head.property).symbols with
    | .inr failure => .invalid head failure
    | .inl accepted => .accepted ⟨head, construct sort records registry profiles host compile names written full head accepted⟩

def check (full : LedgerIteration.FullTarget records (domains.templates C)) :
    Option (Checked sort records registry profiles host compile names written) :=
  match diagnose sort records registry profiles host compile names written full with
  | .unresolved | .invalid _ _ => none
  | .accepted checked => some checked

theorem check_iff (full : LedgerIteration.FullTarget records (domains.templates C)) :
    (∃ checked, check sort records registry profiles host compile names written full = some checked) ↔
      ∃ head : Head sort records registry profiles host compile names written,
        InfinitaryOperands.Admitted registry domains records host compile (lower sort records registry profiles host compile names written) head := by
  constructor
  · rintro ⟨checked, _⟩
    exact ⟨checked.head, (InfinitaryOperands.certificate_iff registry domains records host compile _ full checked.head).mp ⟨checked.certificate⟩⟩
  · rintro ⟨head, values, typed, valid⟩
    have same : (profiles head.val).inputs sort (written.groups head.val head.property) = values := by
      funext slot
      have source := reads_input sort records registry profiles host compile names written head slot
      have expected := (InfinitaryOperands.reads_iff registry domains records host compile _ head slot _).mpr (typed slot)
      exact Option.some.inj (source.symm.trans expected)
    have accepted := ((profiles head.val).valid_iff sort records _).mp (same.symm ▸ valid)
    unfold check diagnose
    rw [InfinitaryOperands.lookup_found registry _ head]
    cases selected : (profiles head.val).telescope.solve (written.groups head.val head.property).symbols with
    | inr no => exact (no.rejects accepted).elim
    | inl yes =>
      simp only [selected]
      exact ⟨_, rfl⟩

theorem rejects_iff (full : LedgerIteration.FullTarget records (domains.templates C)) :
    check sort records registry profiles host compile names written full = none ↔
      ∀ head : Head sort records registry profiles host compile names written,
      ¬ InfinitaryOperands.Admitted registry domains records host compile (lower sort records registry profiles host compile names written) head := by
  constructor
  · intro rejected head typed
    obtain ⟨_, found⟩ := (check_iff sort records registry profiles host compile names written full).mpr ⟨head, typed⟩
    rw [rejected] at found
    cases found
  · intro absent
    cases evaluated : check sort records registry profiles host compile names written full with
    | none => rfl
    | some accepted =>
      obtain ⟨head, derived⟩ :=
        (check_iff sort records registry profiles host compile names written full).mp ⟨accepted, evaluated⟩
      exact (absent head derived).elim

namespace Nested

open SignatureIdentityCompiler SignatureSurface SignatureUnifiedSurface
open SignatureNestedInfinitary

universe u

variable (environment : InfinitaryEnvironment.{0,u} domains records)
  {Γ : Context.{u}} (locals : List (Synthesized Γ))

abbrev reader :=
  SignatureUnifiedSurface.Raw.elaborateWith environment.localCompiler Γ locals

variable (names : NumeralNames records (environment.host Γ) (reader records environment locals))
  (written : Call sort registry profiles)

private abbrev writtenCall :=
  lower sort records registry profiles (environment.host Γ) (reader records environment locals) names written

def source : SignatureNestedInfinitary.Raw registry :=
  .call written.name written.external fun head slot =>
    .surface ((writtenCall sort records registry profiles environment locals names written).operand head.val head.property slot)

/-- A symbolic certificate already computes a genuine checked node in
    the recursive grammar, with a typed ordinary surface term at every
    expanded slot. -/
def certified (full : LedgerIteration.FullTarget records (domains.templates C))
    (checked : Checked sort records registry profiles (environment.host Γ) (reader records environment locals) names written) :
    Certified registry environment full Γ locals (source sort records registry profiles environment locals names written) := by
  let head := checked.head
  let input := (profiles head.val).inputs sort (written.groups head.val head.property)
  let actual := checked.certificate.row full
  refine ⟨(environment.result Γ head.val).read (records.output actual.val), ?_⟩
  apply (Derives.call_iff registry environment full).mpr
  refine ⟨head, fun slot => names.token (input slot), checked.certificate.inputs, fun slot => ?_,
    checked.certificate.domain full, actual.val, actual.property, rfl⟩
  have original := reads_input sort records registry profiles (environment.host Γ) (reader records environment locals)
    names written head slot
  have same : checked.certificate.inputs slot = input slot :=
    Option.some.inj ((Option.some_get (checked.certificate.defined slot)).trans original)
  exact ⟨.surface (names.parses (input slot)),
    ((environment.host Γ).read_exact _ _).mp ((names.reads _ _ (input slot)).trans (congrArg some same.symm))⟩

def infer (full : LedgerIteration.FullTarget records (domains.templates C)) :
    Option (Certified registry environment full Γ locals (source sort records registry profiles environment locals names written)) :=
  (check sort records registry profiles (environment.host Γ) (reader records environment locals) names written full).map
    (certified sort records registry profiles environment locals names written full)

theorem result_iff (full : LedgerIteration.FullTarget records (domains.templates C)) (result : Synthesized Γ) :
    (∃ answer, infer sort records registry profiles environment locals names written full = some answer ∧ answer.value = result) ↔
    Derives registry environment full Γ locals (source sort records registry profiles environment locals names written) result := by
  constructor
  · rintro ⟨answer, _, rfl⟩
    exact answer.derives
  · intro derived
    obtain ⟨head, tokens, values, typed, valid, row, rowInputs, eqResult⟩ :=
      (Derives.call_iff registry environment full).mp derived
    have readSource (slot : Slot head.val) : (reader records environment locals)
        ((writtenCall sort records registry profiles environment locals names written).operand head.val head.property slot) =
        some (tokens slot) := by
      cases (typed slot).1 with
      | surface found => exact found
    have admitted : InfinitaryOperands.Admitted registry domains records (environment.host Γ) (reader records environment locals)
        (writtenCall sort records registry profiles environment locals names written) head :=
      ⟨values, fun slot => ⟨tokens slot, readSource slot, (typed slot).2⟩, valid⟩
    obtain ⟨accepted, found⟩ := (check_iff sort records registry profiles (environment.host Γ) (reader records environment locals)
      names written full).mpr ⟨head, admitted⟩
    let raw := writtenCall sort records registry profiles environment locals names written
    have sameHead : head = accepted.head :=
      Option.some.inj ((InfinitaryOperands.lookup_found registry raw head).symm.trans
        (InfinitaryOperands.lookup_found registry raw accepted.head))
    subst head
    let chosen := accepted.certificate.row full
    have sameInput (slot : Slot accepted.head.val) : accepted.certificate.inputs slot = values slot := by
      have sourceEq : InfinitaryOperands.reads registry domains records (environment.host Γ) (reader records environment locals)
          (writtenCall sort records registry profiles environment locals names written) accepted.head slot = some (values slot) :=
        Option.bind_eq_some_iff.mpr ⟨tokens slot, readSource slot,
        ((environment.host Γ).read_exact _ _).mpr (typed slot).2⟩
      exact Option.some.inj ((Option.some_get (accepted.certificate.defined slot)).trans sourceEq)
    have outputs := full.functional chosen.val row (fun slot =>
      (chosen.property slot).trans ((sameInput slot).trans (rowInputs slot).symm))
    refine ⟨certified sort records registry profiles environment locals names written full accepted, ?_, ?_⟩
    · exact Option.map_eq_some_iff.mpr ⟨accepted, found, rfl⟩
    · exact (congrArg ((environment.result Γ accepted.head.val).read) outputs).trans eqResult.symm

end Nested

end NatCubical.Glue.Sections.SignaturePolynomialInfinitary

namespace NatCubical.Glue.Sections.SignaturePolynomialInfinitary.Examples

open PrincipalMatching PrincipalMatching.DecodedConstructors
open InfinitaryOperands (Inputs)
open LedgerIteration
open SignatureVaryingInfinitary (naturalDiagram NumeralNames)
open NatCubical.SignatureIndexPolynomials (Formula)

private def signature : InterleavedSignature UnboundedProfile.sorts where
  Constructor := Unit
  declare _ := .smallProduct Nat (fun _ => ()) (fun _ => 0)
    (.smallProduct Nat (fun _ => ()) (fun _ => 0) (.result () 0))

private def registry : HeadResolution.Registry signature where
  constructors :=
    { read := fun name => if name = 0 then some () else none
      denotes := fun name _ => name = 0
      exact_read := by intro name value; cases value; simp }
  binders _ := .smallProduct (.smallProduct .result)

private def choose : Formula := .add (.mul .index .index) (.numeral 1)
private def telescope : Telescope 2 := .extend (.extend .empty none) (some ⟨0, choose⟩)

private def domains : Signature.Domains signature.lower where
  context _ := telescope.context (J := UnboundedProfile.sorts) () signature.lower

private def profiles (op : signature.lower.Operation) : Profile () (domains := domains) op :=
  ⟨2, telescope, rfl, rfl⟩

private def records : DemandInterpretation (signature.lower.profile UnboundedProfile.chain)
    (naturalDiagram UnboundedProfile.sorts) where
  Row op := {values : Inputs (naturalDiagram UnboundedProfile.sorts) op // telescope.Fits () values}
  input row slot := row.val slot
  output row := row.val (.inr 11)

private theorem functional : TargetEvaluation.Functional records :=
  fun _ _ same => same (.inr 11)

private theorem domainOn (op : signature.lower.Operation)
    (inputs : Inputs (naturalDiagram UnboundedProfile.sorts) op) :
    (domains.context op).Valid records inputs ↔ telescope.Fits (J := UnboundedProfile.sorts) () inputs :=
  telescope.domain_iff (J := UnboundedProfile.sorts) () records inputs

private theorem full : FullTarget records (domains.templates UnboundedProfile.chain) where
  functional := functional
  eligible {op} inputs tests := by
    let valid := ((domains.context _).valid_iff_checks records functional inputs).mpr tests
    exact ⟨⟨inputs, (domainOn op inputs).mp valid⟩, fun _ => rfl⟩
  reverse {op} row guard :=
    let valid := (domainOn op row.val).mpr row.property
    ((domains.context _).valid_iff_checks records functional row.val).mp valid guard

private def host : InfinitaryOperands.Host domains records Nat where
  read n := some n
  operand n v := n = v
  read_exact _ _ := ⟨Option.some.inj, congrArg some⟩
  row op inputs valid := ⟨⟨inputs, (domainOn op inputs).mp valid⟩, fun _ => rfl⟩

private def parse (n : Nat) : Option Nat := some n

private def names : NumeralNames records host parse where
  source := id
  token := id
  parses _ := rfl
  reads _ _ _ := rfl

private def first : Program 1 :=
  .extend .empty (.add (.mul .index .index) (.numeral 5))

private def correct : Program 2 :=
  .extend first (.read 0 (.add (.mul .index .index) (.numeral 1)))

private def wrong : Program 2 :=
  .extend first (.add
    (.mul (.mul .index .index) (.mul .index .index))
    (.add (.mul (.numeral 2) .index) (.numeral 6)))

private def call (program : Program 2) : Call () registry profiles where
  name := 0
  external := []
  groups _ _ := program

/-- The second group reads the actual earlier group at the quadratic
    index n*n+1. The retained output at 11 is therefore 14889. -/
theorem dependent_read (index : Nat) :
    correct.evaluate 0 index = correct.evaluate 1 (choose.eval index) := rfl

theorem polynomial_value :
    (check () records registry profiles host parse names (call correct) full).map
      (fun checked => checked.certificate.value full) = some (14889 : Nat) := rfl

theorem rejects_wrong_family :
    check () records registry profiles host parse names (call wrong) full = none := rfl

private def rejectedSlot (program : Program 2) : Option (Nat × Nat) :=
  match diagnose () records registry profiles host parse names (call program) full with
  | .invalid _ failed =>
    let (group, index) := failed.location
    some (group.val, index)
  | .unresolved | .accepted _ => none

/-- The changed source agrees at zero and one. The symbolic decision
    locates a genuine failing index in the later source group. -/
theorem located_counterexample :
    wrong.evaluate 0 0 = correct.evaluate 0 0 ∧
    wrong.evaluate 0 1 = correct.evaluate 0 1 ∧
    rejectedSlot wrong = some (0, 11) ∧
    wrong.evaluate 0 11 ≠ correct.evaluate 0 11 :=
  ⟨rfl, rfl, rfl, by decide⟩

theorem generated_streams_unbounded (bound : Nat) :
    bound < correct.evaluate 1 (bound+1) ∧ bound < correct.evaluate 0 (bound+1) := by
  change bound < (bound+1)*(bound+1)+5 ∧
    bound < ((bound+1)*(bound+1)+1)*((bound+1)*(bound+1)+1)+5
  have pos : 0 < bound + 1 := Nat.succ_pos bound
  have lower := Nat.le_mul_of_pos_left (bound+1) pos
  have higher := Nat.le_add_right_of_le (k := 1) lower
  have second := Nat.le_mul_of_pos_left ((bound+1)*(bound+1)+1) (Nat.succ_pos ((bound+1)*(bound+1)))
  exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self bound) (Nat.le_add_right_of_le lower),
    Nat.lt_of_lt_of_le (Nat.lt_succ_self bound) (Nat.le_add_right_of_le (Nat.le_trans higher second))⟩

end NatCubical.Glue.Sections.SignaturePolynomialInfinitary.Examples
