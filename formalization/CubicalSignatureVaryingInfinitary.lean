import CubicalSignatureScheduledInfinitary

namespace NatCubical.Glue.Sections.SignatureVaryingInfinitary

open PrincipalMatching PrincipalMatching.DecodedConstructors
open InfinitaryOperands (Slot Inputs)
open BoundSides (CubeSub)

/-- A numeral family can use the actual external index without bounding
    it or replacing it with a finite partition. -/
inductive Formula where
  | index
  | numeral (value : Nat)
  | add (first next : Formula)
  | scale (factor : Nat) (body : Formula)

structure Linear where
  slope : Nat
  intercept : Nat
  deriving DecidableEq

namespace Linear

def atIndex (code : Linear) (n : Nat) : Nat :=
  code.slope * n + code.intercept

def plus (first next : Linear) : Linear :=
  ⟨first.slope + next.slope, first.intercept + next.intercept⟩

def scale (factor : Nat) (code : Linear) : Linear :=
  ⟨factor * code.slope, factor * code.intercept⟩

def compose (first next : Linear) : Linear :=
  ⟨first.slope * next.slope, first.slope * next.intercept + first.intercept⟩

theorem at_plus (first next : Linear) (n : Nat) :
    (first.plus next).atIndex n = first.atIndex n + next.atIndex n := by
  simp only [atIndex, plus, Nat.add_mul]
  omega

theorem at_scale (factor : Nat) (code : Linear) (n : Nat) :
    (code.scale factor).atIndex n = factor * code.atIndex n := by
  simp only [atIndex, scale, Nat.mul_add, Nat.mul_assoc]

theorem at_compose (first next : Linear) (n : Nat) :
    (first.compose next).atIndex n = first.atIndex (next.atIndex n) := by
  simp only [atIndex, compose, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

/-- Comparing symbolic coefficients decides equality at every index. -/
theorem equal_iff (first next : Linear) :
    first = next ↔ ∀ n, first.atIndex n = next.atIndex n := by
  constructor
  · rintro rfl _
    rfl
  · intro all
    have base : first.intercept = next.intercept := by
      simpa only [atIndex, Nat.mul_zero, Nat.zero_add] using all 0
    have slope := all 1
    simp only [atIndex, Nat.mul_one] at slope
    have coefficient : first.slope = next.slope := by omega
    cases first
    cases next
    cases base
    cases coefficient
    rfl

/-- An unequal symbolic form supplies an actual counterexample index. -/
def mismatch (first next : Linear) : Option {n : Nat // first.atIndex n ≠ next.atIndex n} :=
  if base : first.intercept = next.intercept then
    if coefficient : first.slope = next.slope then none else
      some ⟨1, by
        intro same
        simp only [atIndex, Nat.mul_one] at same
        exact coefficient (by omega)⟩
  else some ⟨0, by
    intro same
    exact base (by simpa only [atIndex, Nat.mul_zero, Nat.zero_add] using same)⟩

theorem mismatch_none (first next : Linear) : first.mismatch next = none ↔ first = next := by
  unfold mismatch
  constructor
  · intro accepted
    split at accepted
    · rename_i base
      split at accepted
      · rename_i coefficient
        cases first
        cases next
        cases base
        cases coefficient
        rfl
      · cases accepted
    · cases accepted
  · rintro rfl
    rw [dite_eq_left rfl, dite_eq_left rfl]

end Linear

namespace Formula

def eval (n : Nat) : Formula → Nat
  | .index => n
  | .numeral value => value
  | .add first next => first.eval n + next.eval n
  | .scale factor body => factor * body.eval n

def normalize : Formula → Linear
  | .index => ⟨1, 0⟩
  | .numeral value => ⟨0, value⟩
  | .add first next => first.normalize.plus next.normalize
  | .scale factor body => body.normalize.scale factor

theorem normalize_correct (n : Nat) : (body : Formula) → body.normalize.atIndex n = body.eval n
  | .index => by simp [normalize, eval, Linear.atIndex]
  | .numeral _ => by simp [normalize, eval, Linear.atIndex]
  | .add first next => by
    rw [normalize, Linear.at_plus, normalize_correct n first, normalize_correct n next, eval]
  | .scale factor body => by rw [normalize, Linear.at_scale, normalize_correct n body, eval]

end Formula

variable {J : SortCategory.{0,0}} (sort : J.Obj)

/-- The carrier presents literal Nat readings at every cube. The
    dependent projection and cube restriction on these labels are strict. -/
def naturalDiagram (J : SortCategory.{0,0}) : Diagram J where
  carrier _ := PresheafNat.naturals
  arrow _ := Map.identityMap _
  identity _ := rfl
  compose _ _ _ := rfl

def arity (sort : J.Obj) : Nat → Arity J
  | 0 => .empty
  | n+1 => .extend (arity sort n) Nat (fun _ => sort) (fun _ => 0)

def address (sort : J.Obj) : (count : Nat) → Fin count → Nat → (arity sort count).scope.Variable
  | 0, group, _ => group.elim0
  | n+1, group, index =>
    Fin.cases (motive := fun _ => (arity sort (n+1)).scope.Variable) (.inr index)
      (fun old => .inl (address sort n old index)) group

private theorem address_succ (count : Nat) (group : Fin count) (index : Nat) :
    address sort (count+1) group.succ index = Sum.inl (address sort count group index) :=
  show Fin.cases (motive := fun _ => (arity sort count).scope.Variable ⊕ Nat) (.inr index)
      (fun old => .inl (address sort count old index)) group.succ = .inl (address sort count group index) from
    Fin.cases_succ group

theorem address_sort : (count : Nat) → (group : Fin count) → (n : Nat) →
    (arity sort count).scope.sort (address sort count group n) = sort
  | 0, group, _ => group.elim0
  | count+1, group, n => by
    refine Fin.cases (motive := fun group =>
      (arity sort (count+1)).scope.sort (address sort (count+1) group n) = sort) ?_ (fun before => ?_) group
    · rfl
    · rw [address_succ]
      exact address_sort count before n

theorem address_cube : (count : Nat) → (group : Fin count) → (n : Nat) →
    (arity sort count).scope.cube (address sort count group n) = 0
  | 0, group, _ => group.elim0
  | count+1, group, n => by
    refine Fin.cases (motive := fun group =>
      (arity sort (count+1)).scope.cube (address sort (count+1) group n) = 0) ?_ (fun before => ?_) group
    · rfl
    · rw [address_succ]
      exact address_cube count before n

def labels (sort : J.Obj) : (count : Nat) →
    (Fin count → Formula) → (arity sort count).scope.Env (naturalDiagram J)
  | 0, _, missing => missing.elim
  | count+1, entries, .inl old => labels sort count (fun group => entries group.succ) old
  | _+1, entries, .inr index => (entries 0).eval index

theorem labels_address : (count : Nat) → (entries : Fin count → Formula) → (group : Fin count) → (index : Nat) →
    labels sort count entries (address sort count group index) = (entries group).eval index
  | 0, _, group, _ => group.elim0
  | count+1, entries, group, index => by
    refine Fin.cases (motive := fun group =>
      labels sort (count+1) entries (address sort (count+1) group index) = (entries group).eval index)
      ?_ (fun before => ?_) group
    · rfl
    · rw [address_succ]
      exact labels_address count (fun group => entries group.succ) before index

/-- A dependent fibre can read any earlier group at an
    index-dependent position of that group. -/
structure Link (count : Nat) where
  group : Fin count
  reindex : Formula

inductive Telescope : Nat → Type where
  | empty : Telescope 0
  | extend {count : Nat} (prior : Telescope count) (link : Option (Link count)) : Telescope (count+1)

namespace Telescope

variable {sig : Signature J}

def indexAt {count : Nat} (link : Link count) (n : Nat) :
    Signature.IndexAt sig (arity sort count).scope sort 0 :=
  let selected := address sort count link.group (link.reindex.eval n)
  { parent := (arity sort count).scope.sort selected
    indexCube := (arity sort count).scope.cube selected
    project := (address_sort sort count link.group (link.reindex.eval n)).symm ▸ J.id sort
    restrict := (address_cube sort count link.group (link.reindex.eval n)).symm ▸ CubeSub.identity
    expected := .var selected }

def context (sig : Signature J) : ∀ {count}, Telescope count → Signature.Context sig (arity sort count)
  | _, .empty => .empty
  | _, .extend prior link => .extend (context sig prior) (fun n => link.map (fun link => indexAt sort link n))

def linked {count : Nat} (entries : Fin (count+1) → Formula) : Option (Link count) → Prop
  | none => True
  | some selected =>
    ∀ n, (entries 0).eval n = (entries selected.group.succ).eval (selected.reindex.eval n)

def Valid : ∀ {count}, Telescope count → (Fin count → Formula) → Prop
  | _, .empty, _ => True
  | _, .extend prior link, entries => prior.Valid (fun group => entries group.succ) ∧ linked entries link

private theorem formula_comparison (first next selector : Formula) :
    (first.normalize = next.normalize.compose selector.normalize) ↔
      ∀ index, first.eval index = next.eval (selector.eval index) := by
  rw [Linear.equal_iff]
  simp only [Formula.normalize_correct, Linear.at_compose]

/-- Decisions compare the coefficients of each written dependency.
    Their evidence is a function of the unrestricted natural index. -/
def decideValid : ∀ {count} (spec : Telescope count) (entries : Fin count → Formula), Decidable (spec.Valid entries)
  | _, .empty, _ => .isTrue True.intro
  | _, .extend prior link, entries =>
    let old := decideValid prior (fun group => entries group.succ)
    let fresh : Decidable (linked entries link) :=
      match link with
      | none => .isTrue True.intro
      | some selected =>
        let equality := inferInstanceAs
          (Decidable ((entries 0).normalize = (entries selected.group.succ).normalize.compose selected.reindex.normalize))
        @decidable_of_iff _ _ (formula_comparison (entries 0) (entries selected.group.succ) selected.reindex) equality
    @instDecidableAnd _ _ old fresh


def Fits : ∀ {count}, Telescope count → (arity sort count).scope.Env (naturalDiagram J) → Prop
  | _, .empty, _ => True
  | count+1, .extend prior link, values =>
    Fits prior (fun slot => values (.inl slot)) ∧
      match link with
      | none => True
      | some selected => ∀ n, values (.inr n) =
          values (.inl (address sort count selected.group (selected.reindex.eval n)))

theorem fits_labels : ∀ {count} (spec : Telescope count) (entries : Fin count → Formula),
    spec.Fits sort (labels sort count entries) ↔ spec.Valid entries
  | _, .empty, _ => Iff.rfl
  | count+1, .extend prior link, entries => by
    cases link with
    | none =>
      exact and_congr (prior.fits_labels (fun group => entries group.succ)) Iff.rfl
    | some selected =>
      refine and_congr (prior.fits_labels (fun group => entries group.succ)) ?_
      change (∀ index, (entries 0).eval index = labels sort count (fun group => entries group.succ)
        (address sort count selected.group (selected.reindex.eval index))) ↔ _
      simp only [labels_address, linked]

variable {S : DirectedStages.{0}} {C : DiagramChain.{0,0,0,0} S J}

theorem domain_iff (records : DemandInterpretation (sig.profile C) (naturalDiagram J)) :
    ∀ {count} (spec : Telescope count) (values : (arity sort count).scope.Env (naturalDiagram J)),
    (spec.context sort sig).Valid records values ↔ spec.Fits sort values
  | _, .empty, _ => Iff.rfl
  | count+1, .extend prior link, values => by
    cases link with
    | none =>
      refine and_congr (prior.domain_iff records (fun slot => values (.inl slot))) ⟨fun _ => True.intro, ?_⟩
      rintro _ ⟨_, contradiction⟩
      cases contradiction
    | some selected =>
      refine and_congr (prior.domain_iff records (fun slot => values (.inl slot))) ?_
      let earlier : (arity sort count).scope.Env (naturalDiagram J) := fun slot => values (.inl slot)
      let select := fun n => address sort count selected.group (selected.reindex.eval n)
      constructor
      · intro checked index
        have found := checked ⟨index, rfl⟩
        change DemandTerm.Eval records earlier (.var (select index)) (values (.inr index)) at found
        have same : earlier (select index) = values (.inr index) :=
          LedgerIteration.TargetEvaluation.inspect records earlier found
        exact same.symm
      · intro fits
        rintro ⟨index, accepted⟩
        change DemandTerm.Eval records earlier (.var (select index)) (values (.inr index))
        have same : values (.inr index) = earlier (select index) := fits index
        rw [same]
        exact .var (select index)

theorem domain_labels_iff (records : DemandInterpretation (sig.profile C) (naturalDiagram J))
    {count : Nat} (spec : Telescope count) (entries : Fin count → Formula) :
    (spec.context sort sig).Valid records (labels sort count entries) ↔ spec.Valid entries :=
  (spec.domain_iff sort records _).trans (spec.fits_labels sort entries)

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

def inputs (entries : Fin profile.count → Formula) : Inputs (naturalDiagram J) op :=
  fun slot => labels sort profile.count entries (profile.addressOf sort slot)

private theorem valid_transport {first next : Arity J} (eq : first = next)
    (context : Signature.Context signature.lower first) (values : next.scope.Env (naturalDiagram J)) :
    context.Valid records (fun slot => values (cast (congrArg (fun context => context.scope.Variable) eq) slot)) ↔
      (eq ▸ context).Valid records values := by
  cases eq
  rfl

theorem valid_iff (entries : Fin profile.count → Formula) :
    (domains.context op).Valid records (profile.inputs sort entries) ↔ profile.telescope.Valid entries := by
  unfold inputs addressOf
  rw [valid_transport records profile.arity_eq, profile.context_eq]
  exact profile.telescope.domain_labels_iff sort records entries

end Profile

variable {Raw : Type v} {Token : Type w}
  (registry : HeadResolution.Registry signature)
  (profiles : ∀ op, Profile sort (domains := domains) op)
  (host : InfinitaryOperands.Host domains records Token)
  (compile : Raw → Option Token)

/-- Natural-number literals are the only delegated source readings.
    Each numeral's actual raw syntax and source reading are specified. -/
structure NumeralNames where
  source : Nat → Raw
  token : Nat → Token
  parses : ∀ n, compile (source n) = some (token n)
  reads : ∀ (i : J.Obj) (d n : Nat), host.read (i := i) (d := d) (token n) = some (n : Nat)

/-- The written call contains one formula per retained group. Its
    lowering supplies a numeral at each genuine natural-number slot. -/
structure Call where
  name : Nat
  external : List Nat
  groups : ∀ op : signature.lower.Operation,
    registry.resolves name external (signature.decode op) → Fin (profiles op).count → Formula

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
    (accepted : (profiles head.val).telescope.Valid (written.groups head.val head.property)) :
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

/-- Recursing through the finite telescope of symbolic dependencies
    constructs the evidence for its actual infinite operand families. -/
def check (full : LedgerIteration.FullTarget records (domains.templates C)) :
    Option (Checked sort records registry profiles host compile names written) :=
  (InfinitaryOperands.lookup registry (lower sort records registry profiles host compile names written)).bind fun head =>
    match (profiles head.val).telescope.decideValid (written.groups head.val head.property) with
    | .isFalse _ => none
    | .isTrue accepted => some ⟨head, construct sort records registry profiles host compile names written full head accepted⟩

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
    unfold check
    rw [InfinitaryOperands.lookup_found registry _ head]
    simp only [Option.bind]
    cases (profiles head.val).telescope.decideValid (written.groups head.val head.property) with
    | isFalse no => exact (no accepted).elim
    | isTrue yes => exact ⟨_, rfl⟩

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

end NatCubical.Glue.Sections.SignatureVaryingInfinitary

namespace NatCubical.Glue.Sections.SignatureVaryingInfinitary.Examples

open PrincipalMatching PrincipalMatching.DecodedConstructors
open InfinitaryOperands (Inputs)
open LedgerIteration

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

private def choose : Formula := .add (.scale 2 .index) (.numeral 1)
private def telescope : Telescope 2 := .extend (.extend .empty none) (some ⟨0, choose⟩)

private def domains : Signature.Domains signature.lower where
  context _ := telescope.context (J := UnboundedProfile.sorts) () signature.lower

private def profiles (op : signature.lower.Operation) : Profile () (domains := domains) op :=
  ⟨2, telescope, rfl, rfl⟩

private def records : DemandInterpretation (signature.lower.profile UnboundedProfile.chain)
    (naturalDiagram UnboundedProfile.sorts) where
  Row op := {values : Inputs (naturalDiagram UnboundedProfile.sorts) op // telescope.Fits () values}
  input row slot := row.val slot
  output row := row.val (.inr 4097)

private theorem functional : TargetEvaluation.Functional records :=
  fun _ _ same => same (.inr 4097)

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

private def earlier : Formula := .add (.scale 3 .index) (.numeral 3)
private def correct : Formula := .add (.scale 6 .index) (.numeral 6)
private def wrong : Formula := .add (.scale 7 .index) (.numeral 6)

private def operands (next : Formula) : Fin 2 → Formula :=
  Fin.cases (motive := fun _ => Formula) next (fun _ => earlier)

private def call (next : Formula) : Call () registry profiles where
  name := 0
  external := []
  groups _ _ := operands next

/-- The dependent group reads the earlier group at position 2n+1.
    The actual output observes this varying family at 4097. -/
theorem nonuniform_value :
    (check () records registry profiles host parse names (call correct) full).map
      (fun checked => checked.certificate.value full) = some (24588 : Nat) := rfl

/-- Both checked operand streams grow beyond every proposed bound. -/
theorem actual_streams_unbounded (bound : Nat) :
    bound < (labels (J := UnboundedProfile.sorts) () 2 (operands correct) (.inl (.inr (bound+1))) : Nat) ∧
      bound < (labels (J := UnboundedProfile.sorts) () 2 (operands correct) (.inr (bound+1)) : Nat) := by
  change bound < 3 * (bound+1) + 3 ∧ bound < 6 * (bound+1) + 6
  exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self bound)
      (Nat.le_add_right_of_le (Nat.le_mul_of_pos_left _ (by decide : 0 < 3))),
    Nat.lt_of_lt_of_le (Nat.lt_succ_self bound)
      (Nat.le_add_right_of_le (Nat.le_mul_of_pos_left _ (by decide : 0 < 6)))⟩

theorem rejects_wrong_slope :
    check () records registry profiles host parse names (call wrong) full = none := rfl

/-- The rejected program agrees at index zero, but normalization yields
    index one as its actual failing dependent projection. -/
theorem slope_counterexample :
    wrong.eval 0 = earlier.eval (choose.eval 0) ∧
    (wrong.normalize.mismatch (earlier.normalize.compose choose.normalize)).map (·.val) = some 1 ∧
    wrong.eval 1 ≠ earlier.eval (choose.eval 1) :=
  ⟨rfl, rfl, by decide⟩

end NatCubical.Glue.Sections.SignatureVaryingInfinitary.Examples
