import CubicalSignatureResidueIndices
import CubicalSignatureNestedPolynomialCalls

namespace NatCubical.Glue.Sections.SignatureResiduePolynomialCalls

open PrincipalMatching PrincipalMatching.DecodedConstructors
open InfinitaryOperands (Slot)
open SignatureVaryingInfinitary (naturalDiagram address)
open SignaturePolynomialInfinitary (Telescope tuple tuple_address)
open SignatureNestedPolynomialCalls (extendValue Observation Profile Model)
open NatCubical.SignatureResidueIndices (Formula)

private theorem extend_eta {depth : Nat} (values : Fin (depth+1) → Nat) :
    extendValue (values 0) (fun i => values i.succ) = values :=
  NatCubical.SignatureResidueIndices.extend_eta values

private def reindexFormula {period depth : Nat} (family : Formula period (depth+1))
    (selection : NatCubical.SignatureIndexPolynomials.Formula) : Formula period (depth+1) :=
  family.replace (fun slot => Fin.cases (motive := fun _ => Formula period (depth+1))
    (Formula.fromPolynomial (NatCubical.SignatureMultivariateIndices.Formula.ofUnivariate (.var 0) selection))
    (fun i => .var i.succ) slot)

private theorem reindexFormula_evaluates {period depth : Nat} (family : Formula period (depth+1))
    (selection : NatCubical.SignatureIndexPolynomials.Formula) (n : Nat) (values : Fin depth → Nat) :
    (reindexFormula family selection).evaluate (extendValue n values) =
      family.evaluate (extendValue (selection.eval n) values) := by
  unfold reindexFormula
  rw [Formula.replace_evaluates]
  apply congrArg (fun f => family.evaluate f)
  funext slot
  refine Fin.cases ?_ (fun _ => ?_) slot
  · exact (Formula.fromPolynomial_correct (extendValue n values) _).trans
      (NatCubical.SignatureMultivariateIndices.Formula.ofUnivariate_correct (extendValue n values) selection (.var 0))
  · rfl

private def observeSymbol {count depth period : Nat}
    (input : Fin count → Formula period (depth+1)) : Observation count → Formula period depth
  | .numeral n => .numeral n
  | .add first next => .add (observeSymbol input first) (observeSymbol input next)
  | .mul first next => .mul (observeSymbol input first) (observeSymbol input next)
  | .sample group position => (input group).replace (fun slot => Fin.cases (motive := fun _ => Formula period depth)
      (observeSymbol input position) (fun i => .var i) slot)

private theorem observeSymbol_correct {count depth period : Nat}
    (input : Fin count → Formula period (depth+1)) (values : Fin depth → Nat) :
    (observation : Observation count) → (observeSymbol input observation).evaluate values =
      observation.evaluate (fun group n => (input group).evaluate (extendValue n values))
  | .numeral _ => rfl
  | .add first next => by
    rw [observeSymbol, Formula.evaluate, observeSymbol_correct input values first,
      observeSymbol_correct input values next, Observation.evaluate]
  | .mul first next => by
    rw [observeSymbol, Formula.evaluate, observeSymbol_correct input values first,
      observeSymbol_correct input values next, Observation.evaluate]
  | .sample group position => by
    rw [observeSymbol, Formula.replace_evaluates, Observation.evaluate]
    apply congrArg (fun f => (input group).evaluate f)
    funext slot
    refine Fin.cases ?_ (fun _ => ?_) slot
    · exact observeSymbol_correct input values position
    · rfl

variable {J : SortCategory.{0,0}} (sort : J.Obj)

namespace TelescopeCheck

variable {period depth : Nat}

abbrev instantiate {count : Nat} (symbols : Fin count → Formula period (depth+1)) (values : Fin depth → Nat) :=
  fun group n => (symbols group).evaluate (extendValue n values)

structure Failure {count : Nat} (spec : Telescope count) (symbols : Fin count → Formula period (depth+1)) where
  values : Fin depth → Nat
  location : Fin count × Nat
  rejects : ¬ spec.Fits sort (tuple sort count (instantiate symbols values))

/-- Each dependent guard is compared in every reachable residue class
    and all quotient variables remain unbounded. -/
def solve : ∀ {count} (spec : Telescope count) (symbols : Fin count → Formula period (depth+1)),
    PSum (∀ values, spec.Fits sort (tuple sort count (instantiate symbols values))) (Failure sort spec symbols)
  | _, .empty, _ => .inl fun _ => True.intro
  | count+1, .extend prior link, symbols =>
    match solve prior (fun i => symbols i.succ) with
    | .inr failed => .inr ⟨failed.values, (failed.location.1.succ, failed.location.2), fun good => failed.rejects good.1⟩
    | .inl ok =>
      match link with
      | none => .inl fun values => ⟨ok values, True.intro⟩
      | some link =>
        match (symbols 0).compare (reindexFormula (symbols link.earlier.succ) link.selector) with
        | .inl passed =>
          .inl fun values => ⟨ok values, fun index => by
            have same := passed (extendValue index values)
            rw [reindexFormula_evaluates] at same
            change (symbols 0).evaluate (extendValue index values) =
              tuple sort count (instantiate (fun i => symbols i.succ) values)
                (address sort count link.earlier (link.selector.eval index))
            rw [tuple_address]
            exact same⟩
        | .inr failed =>
          let outer := fun i : Fin depth => failed.val i.succ
          .inr ⟨outer, (0, failed.val 0), fun good => failed.property (by
            let index := failed.val 0
            have check := good.2 index
            change (symbols 0).evaluate (extendValue index outer) =
              tuple sort count (instantiate (fun i => symbols i.succ) outer)
                (address sort count link.earlier (link.selector.eval index)) at check
            rw [tuple_address] at check
            rw [← extend_eta failed.val, reindexFormula_evaluates]
            exact check)⟩

end TelescopeCheck

variable {S : DirectedStages.{0}} {C : DiagramChain.{0,0,0,0} S J}
  {signature : InterleavedSignature J} {domains : Signature.Domains signature.lower}
  {records : DemandInterpretation.{0,0,0,0,0,0,0,0,0} (signature.lower.profile C) (naturalDiagram J)}


variable (profiles : ∀ op : signature.lower.Operation, Profile sort (domains := domains) op)

/-- Each actual child family binds a new index. Unlike a class program,
    a family can depend on that index and all indices in outer calls. -/
inductive Source (period : Nat) : Nat → Type
  | numeral {depth} (number : Formula period depth) : Source period depth
  | call {depth} (operation : signature.lower.Operation)
      (operands : Fin (profiles operation).count → Source period (depth+1)) : Source period depth

def readHead (registry : HeadResolution.Registry signature) {period depth : Nat} (head : Nat) (external : List Nat)
    (children : ∀ (resolved : SignatureNestedInfinitary.Resolved registry head external),
      Fin (profiles resolved.val).count → Source sort profiles period (depth+1)) : Option (Source sort profiles period depth) :=
  (registry.check head external).map fun resolved => .call resolved.val (children resolved)

private def retag {scope : DemandScope J} {a b : J.Obj} {d e : Nat}
    (sameSort : a = b) (sameCube : d = e) (term : Signature.Code signature.lower scope a d) :
    Signature.Code signature.lower scope b e :=
  sameCube ▸ sameSort ▸ term

private theorem retag_evaluates {scope : DemandScope J} (env : scope.Env (naturalDiagram J))
    {a b : J.Obj} {d e : Nat} (sameSort : a = b) (sameCube : d = e)
    (term : Signature.Code signature.lower scope a d) (value : Nat) :
    DemandTerm.Eval records env ((retag sameSort sameCube term).lower C) value ↔
      DemandTerm.Eval records env (term.lower C) value := by
  cases sameSort
  cases sameCube
  rfl

namespace Source

variable {period : Nat}

variable (model : Model (domains := domains) sort profiles records)

def lower {scope : DemandScope J} : ∀ {depth}, Source sort profiles period depth →
    (Fin depth → Nat) → Signature.Code signature.lower scope sort 0
  | _, .numeral number, values => model.numeral (number.evaluate values)
  | _, .call op args, values =>
    let profile := profiles op
    let shaped := Signature.Code.apply op fun slot =>
      let selected := profile.location sort slot
      retag (profile.input_sort sort slot).symm (profile.input_cube sort slot).symm
        (lower (args selected.1) (extendValue selected.2 values))
    retag profile.output_sort profile.output_cube shaped


variable {scope : DemandScope J} (env : scope.Env (naturalDiagram J))

/-- A symbolic output together with a derivation at each valuation of
    the written source. The valuations also include outer call indices. -/
structure Checked {depth : Nat} (source : Source sort profiles period depth) where
  symbol : Formula period depth
  evaluates : ∀ values, DemandTerm.Eval records env ((source.lower sort profiles model values).lower C)
    (symbol.evaluate values)

/-- An explicit external valuation at which the actual lowered source
    has no evaluation. In the ground case this directly rejects the call. -/
structure Rejected {depth : Nat} (source : Source sort profiles period depth) where
  values : Fin depth → Nat
  path : List (Nat × Nat)
  no_result : ∀ result : Nat, ¬ DemandTerm.Eval records env ((source.lower sort profiles model values).lower C) result

private def childAt {depth : Nat} (op : signature.lower.Operation)
    (table : Fin (profiles op).count → Source sort profiles period (depth+1)) (values : Fin depth → Nat)
    (slot : Slot op) : Signature.Code signature.lower scope
      ((signature.lower.head op).inputs.scope.sort slot) ((signature.lower.head op).inputs.scope.cube slot) :=
  let profile := profiles op
  let whereAt := profile.location sort slot
  retag (profile.input_sort sort slot).symm (profile.input_cube sort slot).symm
    ((table whereAt.1).lower sort profiles model (extendValue whereAt.2 values))

private theorem inspect_call {depth : Nat} (op : signature.lower.Operation)
    (table : Fin (profiles op).count → Source sort profiles period (depth+1)) (values : Fin depth → Nat) {result : Nat}
    (read : DemandTerm.Eval records env (((Source.call op table).lower sort profiles model values).lower C) result) :
    ∃ row : records.Row op, ∀ slot,
      let whereAt := (profiles op).location sort slot
      DemandTerm.Eval records env (((table whereAt.1).lower sort profiles model (extendValue whereAt.2 values)).lower C)
        (records.input row slot) := by
  let profile := profiles op
  let arguments := childAt sort profiles model (scope := scope) op table values
  have box := (retag_evaluates env profile.output_sort profile.output_cube (.apply op arguments) result).mp read
  obtain ⟨row, reads, _⟩ := LedgerIteration.TargetEvaluation.inspect records env box
  refine ⟨row, fun slot => ?_⟩
  let selected := profile.location sort slot
  exact (retag_evaluates env (profile.input_sort sort slot).symm (profile.input_cube sort slot).symm
    ((table selected.1).lower sort profiles model (extendValue selected.2 values)) (records.input row slot)).mp (reads slot)

private theorem call_evaluates (full : LedgerIteration.FullTarget records (domains.templates C)) {depth : Nat}
    (op : signature.lower.Operation) (table : Fin (profiles op).count → Source sort profiles period (depth+1))
    (children : ∀ group, Checked sort profiles model env (table group))
    (accepted : ∀ values, (profiles op).telescope.Fits sort
      (tuple sort (profiles op).count (TelescopeCheck.instantiate (fun group => (children group).symbol) values)))
    (values : Fin depth → Nat) :
    DemandTerm.Eval records env (((Source.call op table).lower sort profiles model values).lower C)
      ((observeSymbol (fun group => (children group).symbol) (profiles op).observe).evaluate values) := by
  let profile := profiles op
  let symbols := fun group => (children group).symbol
  let input := TelescopeCheck.instantiate symbols values
  let args := profile.inputs sort input
  have valid := (profile.valid_iff sort records input).mpr (accepted values)
  obtain ⟨row, aligned⟩ := full.eligible args (((domains.context op).valid_iff_checks records full.functional args).mp valid)
  let codes := childAt sort profiles model (scope := scope) op table values
  have reads (slot : Slot op) : DemandTerm.Eval records env ((codes slot).lower C) (records.input row slot) := by
    let selected := profile.location sort slot
    have literal : records.input row slot = input selected.1 selected.2 :=
      (aligned slot).trans (profile.inputs_location sort input slot)
    rw [literal]
    exact (retag_evaluates env (profile.input_sort sort slot).symm (profile.input_cube sort slot).symm
      ((table selected.1).lower sort profiles model (extendValue selected.2 values)) _).mpr
        ((children selected.1).evaluates (extendValue selected.2 values))
  have actual : DemandTerm.Eval records env ((Signature.Code.apply op codes).lower C) (records.output row) :=
    DemandTerm.Eval.call (records := records) (env := env) (op := op) (fun slot => (codes slot).lower C) row reads
  have agrees : (fun group n => records.input row (profile.slot sort group n)) = input :=
    funext fun group => funext fun n => (aligned _).trans (profile.inputs_slot sort input group n)
  have outputEq := (model.observes op row).trans ((congrArg profile.observe.evaluate agrees).trans
    (observeSymbol_correct symbols values profile.observe).symm)
  exact (retag_evaluates env profile.output_sort profile.output_cube (.apply op codes) _).mpr
    (outputEq ▸ actual)

private def rejectChild {depth : Nat} (op : signature.lower.Operation)
    (table : Fin (profiles op).count → Source sort profiles period (depth+1)) (group : Fin (profiles op).count)
    (rejected : Rejected sort profiles model env (table group)) :
    Rejected sort profiles model env (Source.call op table) :=
  let outer : Fin depth → Nat := fun i => rejected.values i.succ
  ⟨outer, (group.val, rejected.values 0) :: rejected.path, fun result hit => by
    obtain ⟨row, each⟩ := inspect_call sort profiles model env op table outer hit
    let position := rejected.values 0
    let slot := (profiles op).slot sort group position
    have read := each slot
    change DemandTerm.Eval records env (((table ((profiles op).location sort slot).1).lower sort profiles model
      (extendValue ((profiles op).location sort slot).2 outer)).lower C) (records.input row slot) at read
    rw [(profiles op).location_slot sort group position] at read
    change DemandTerm.Eval records env (((table group).lower sort profiles model (extendValue position outer)).lower C)
      (records.input row slot) at read
    rw [extend_eta rejected.values] at read
    exact rejected.no_result _ read⟩

private def rejectDomain (full : LedgerIteration.FullTarget records (domains.templates C)) {depth : Nat}
    (op : signature.lower.Operation) (table : Fin (profiles op).count → Source sort profiles period (depth+1))
    (children : ∀ group, Checked sort profiles model env (table group))
    (failed : TelescopeCheck.Failure sort (profiles op).telescope (fun group => (children group).symbol)) :
    Rejected sort profiles model env (Source.call op table) :=
  ⟨failed.values, [(failed.location.1.val, failed.location.2)], fun result hit => by
    obtain ⟨row, each⟩ := inspect_call sort profiles model env op table failed.values hit
    let profile := profiles op
    let input := TelescopeCheck.instantiate (fun group => (children group).symbol) failed.values
    have actualInput : (fun slot => records.input row slot) = profile.inputs sort input := by
      funext slot
      let selected := profile.location sort slot
      let values := extendValue selected.2 failed.values
      have actual := (children selected.1).evaluates values
      have same := LedgerIteration.TargetEvaluation.unique records env full.functional
        (((table selected.1).lower sort profiles model values).lower C) (each slot) actual
      exact same.trans (profile.inputs_location sort input slot).symm
    have valid := ((domains.context op).valid_iff_checks records full.functional _).mpr (full.reverse row)
    apply failed.rejects
    exact (profile.valid_iff sort records input).mp (actualInput ▸ valid)⟩

private def collect : (count : Nat) → {Good Bad : Fin count → Type} →
    (∀ slot, Sum (Good slot) (Bad slot)) → Sum (∀ slot, Good slot) ((slot : Fin count) × Bad slot)
  | 0, _, _, _ => .inl (fun slot => slot.elim0)
  | count+1, _, _, test =>
    match test 0 with
    | .inr failed => .inr ⟨0, failed⟩
    | .inl head =>
      match collect count (fun slot => test slot.succ) with
      | .inr ⟨slot, failed⟩ => .inr ⟨slot.succ, failed⟩
      | .inl tail => .inl (Fin.cases head tail)

/-- Compile genuinely nested, residue-sensitive infinitary calls. The
    current index and all enclosing indices remain variables at every
    recursive test. A rejecting branch retains a concrete actual path. -/
def infer (full : LedgerIteration.FullTarget records (domains.templates C)) :
    ∀ {depth} (source : Source sort profiles period depth),
      Sum (Checked sort profiles model env source) (Rejected sort profiles model env source)
  | _, .numeral number => .inl ⟨number, fun values => model.numeral_evaluates env (number.evaluate values)⟩
  | _, .call op table =>
    match collect (profiles op).count (fun group => infer full (table group)) with
    | .inr ⟨group, failed⟩ => .inr (rejectChild sort profiles model env op table group failed)
    | .inl children =>
      match TelescopeCheck.solve sort (profiles op).telescope (fun group => (children group).symbol) with
      | .inr failed => .inr (rejectDomain sort profiles model env full op table children failed)
      | .inl good => .inl ⟨observeSymbol (fun group => (children group).symbol) (profiles op).observe,
        call_evaluates sort profiles model env full op table children good⟩

theorem result_iff (full : LedgerIteration.FullTarget records (domains.templates C)) {depth : Nat}
    {source : Source sort profiles period depth} (verified : Checked sort profiles model env source)
    (values : Fin depth → Nat) (result : Nat) :
    DemandTerm.Eval records env ((source.lower sort profiles model values).lower C) result ↔
      result = verified.symbol.evaluate values := by
  constructor
  · intro actual
    exact LedgerIteration.TargetEvaluation.unique records env full.functional _ actual (verified.evaluates values)
  · rintro rfl
    exact verified.evaluates values

theorem infer_succeeds (full : LedgerIteration.FullTarget records (domains.templates C)) {depth : Nat}
    (source : Source sort profiles period depth) :
    (∃ checked, source.infer sort profiles model env full = .inl checked) ↔
      ∀ values, ∃ result : Nat, DemandTerm.Eval records env ((source.lower sort profiles model values).lower C) result := by
  constructor
  · rintro ⟨checked, _⟩ values
    exact ⟨_, checked.evaluates values⟩
  · intro available
    cases outcome : source.infer sort profiles model env full with
    | inl certified => exact ⟨certified, rfl⟩
    | inr rejected =>
      obtain ⟨value, returned⟩ := available rejected.values
      exact (rejected.no_result value returned).elim

end Source
end NatCubical.Glue.Sections.SignatureResiduePolynomialCalls
