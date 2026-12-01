import CubicalSignatureResiduePolynomialCalls

namespace NatCubical.Glue.Sections.SignatureResidueBranchCalls

open PrincipalMatching PrincipalMatching.DecodedConstructors
open InfinitaryOperands (Slot)
open SignatureVaryingInfinitary (naturalDiagram)
open SignaturePolynomialInfinitary (Telescope tuple)
open SignatureNestedPolynomialCalls (extendValue Observation Profile Model)
open NatCubical.SignatureResidueIndices (Formula residue extend extend_eta)

private abbrev Remainders := Formula.Remainders

private theorem point_extend {period depth : Nat} (r : Fin (period+1)) (remainders : Remainders period depth)
    (q : Nat) (quotients : Fin depth → Nat) :
    Formula.point (extend r remainders) (extend q quotients) =
      extendValue ((period+1) * q + r.val) (Formula.point remainders quotients) := by
  funext slot
  refine Fin.cases ?_ (fun _ => ?_) slot <;> rfl

private theorem point_index {period depth : Nat} (n : Nat) (remainders : Remainders period depth)
    (quotients : Fin depth → Nat) :
    Formula.point (extend (residue period n) remainders) (extend (n / (period+1)) quotients) =
      extendValue n (Formula.point remainders quotients) := by
  rw [point_extend]
  exact congrArg (fun k => extendValue k (Formula.point remainders quotients)) (Nat.div_add_mod n (period+1))

private theorem recover_point {period depth : Nat} (values : Fin depth → Nat) :
    Formula.point (fun slot => residue period (values slot)) (fun slot => values slot / (period+1)) = values :=
  funext fun slot => Nat.div_add_mod (values slot) (period+1)

private theorem chosen_branch {period depth : Nat} (probe : Formula period depth)
    (remainders : Remainders period depth) (quotients : Fin depth → Nat) :
    residue period (probe.evaluate (Formula.point remainders quotients)) =
      residue period (probe.evaluate (fun slot => (remainders slot).val)) := by
  apply Fin.ext
  apply Formula.congruent
  intro slot
  exact (congrArg Fin.val (Formula.point_residue remainders quotients slot)).trans
    (Nat.mod_eq_of_lt (remainders slot).isLt).symm

private def underOuter {period depth : Nat} (remainders : Remainders period depth)
    (family : Formula period (depth+1)) : Formula period (depth+1) :=
  family.replace (fun slot => Fin.cases (motive := fun _ => Formula period (depth+1))
    (.var 0) (fun i => .add (.mul (.numeral (period+1)) (.var i.succ)) (.numeral (remainders i).val)) slot)

private theorem underOuter_evaluates {period depth : Nat} (remainders : Remainders period depth)
    (family : Formula period (depth+1)) (n : Nat) (quotients : Fin depth → Nat) :
    (underOuter remainders family).evaluate (extendValue n quotients) =
      family.evaluate (extendValue n (Formula.point remainders quotients)) := by
  rw [underOuter, Formula.replace_evaluates]
  apply congrArg (fun p => family.evaluate p)
  funext slot
  refine Fin.cases ?_ (fun _ => ?_) slot <;> rfl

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

private def collectRemainders (period : Nat) :
    (depth : Nat) → {Good Bad : Remainders period depth → Type} →
    (∀ remainders, Sum (Good remainders) (Bad remainders)) →
      Sum (∀ remainders, Good remainders) ((remainders : Remainders period depth) × Bad remainders)
  | 0, _, _, test =>
    let empty : Remainders period 0 := fun slot => slot.elim0
    match test empty with
    | .inr bad => .inr ⟨empty, bad⟩
    | .inl good => .inl fun choice => (funext (fun slot => slot.elim0) : empty = choice) ▸ good
  | depth+1, _, _, test =>
    match collect (period+1) (fun first =>
        collectRemainders period depth (fun earlier => test (extend first earlier))) with
    | .inr ⟨first, earlier, fault⟩ => .inr ⟨extend first earlier, fault⟩
    | .inl every => .inl fun choice =>
      extend_eta choice ▸ every (choice 0) (fun slot => choice slot.succ)

private def combineSymbols {period depth : Nat} :
    (count : Nat) → (Fin count → Fin depth) → (Remainders period count → Formula period depth) → Formula period depth
  | 0, _, answer => answer (fun slot => slot.elim0)
  | count+1, positions, answer =>
    .caseOf (.var (positions 0)) (fun first =>
      combineSymbols count (fun slot => positions slot.succ) (fun rest => answer (extend first rest)))

private theorem combineSymbols_evaluates {period depth : Nat} (values : Fin depth → Nat) :
    ∀ (count : Nat) (positions : Fin count → Fin depth) (answer : Remainders period count → Formula period depth),
      (combineSymbols count positions answer).evaluate values =
        (answer (fun slot => residue period (values (positions slot)))).evaluate values
  | 0, _, answer => by
    exact congrArg (fun r => (answer r).evaluate values) (funext fun slot => slot.elim0)
  | count+1, positions, answer => by
    rw [combineSymbols, Formula.evaluate, Formula.evaluate, combineSymbols_evaluates]
    exact congrArg (fun r => (answer r).evaluate values)
      (extend_eta (fun slot => residue period (values (positions slot))))

variable {J : SortCategory.{0,0}} (sort : J.Obj)
  {S : DirectedStages.{0}} {C : DiagramChain.{0,0,0,0} S J}
  {signature : InterleavedSignature J} {domains : Signature.Domains signature.lower}
  {records : DemandInterpretation.{0,0,0,0,0,0,0,0,0} (signature.lower.profile C) (naturalDiagram J)}
  (profiles : ∀ op : signature.lower.Operation, Profile sort (domains := domains) op)

/-- A case can select an entire constructor program. An operation's
    argument table still binds a new arbitrary natural-valued index. -/
inductive Source (period : Nat) : Nat → Type
  | numeral {depth} (number : Formula period depth) : Source period depth
  | call {depth} (operation : signature.lower.Operation)
      (operands : Fin (profiles operation).count → Source period (depth+1)) : Source period depth
  | caseOf {depth} (probe : Formula period depth)
      (branches : Fin (period+1) → Source period depth) : Source period depth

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

variable {period : Nat} (model : Model (domains := domains) sort profiles records)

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
  | _, .caseOf probe branches, values =>
    lower (branches (residue period (probe.evaluate values))) values

variable {scope : DemandScope J} (env : scope.Env (naturalDiagram J))

/-- The inferred symbolic output is valid precisely on the supplied
    class of outer parameters. This permits guarded constructor branches
    which would be invalid if tested outside their own class. -/
structure Checked {depth : Nat} (source : Source sort profiles period depth) (remainders : Remainders period depth) where
  symbol : Formula period depth
  evaluates : ∀ quotients,
    let values := Formula.point remainders quotients
    DemandTerm.Eval records env ((source.lower sort profiles model values).lower C) (symbol.evaluate values)

structure Rejected {depth : Nat} (source : Source sort profiles period depth) (remainders : Remainders period depth) where
  quotients : Fin depth → Nat
  path : List (Nat × Nat)
  no_result : ∀ result : Nat,
    ¬ DemandTerm.Eval records env ((source.lower sort profiles model (Formula.point remainders quotients)).lower C) result

private structure Family {depth : Nat} (source : Source sort profiles period (depth+1))
    (outer : Remainders period depth) where
  symbol : Formula period (depth+1)
  evaluates : ∀ n quotients,
    let values := extendValue n (Formula.point outer quotients)
    DemandTerm.Eval records env ((source.lower sort profiles model values).lower C) (symbol.evaluate values)

private def combine {depth : Nat} {source : Source sort profiles period (depth+1)} {outer : Remainders period depth}
    (each : ∀ r : Fin (period+1), Checked sort profiles model env source (extend r outer)) :
    Family sort profiles model env source outer :=
  ⟨.caseOf (.var 0) (fun r => (each r).symbol), fun n quotients => by
    have found := (each (residue period n)).evaluates (extend (n / (period+1)) quotients)
    dsimp only at found
    rw [point_index n outer quotients] at found
    exact found⟩

private theorem actual_streams {depth count : Nat} (outer : Remainders period depth)
    (symbols : Fin count → Formula period (depth+1)) (quotients : Fin depth → Nat) :
    SignatureResiduePolynomialCalls.TelescopeCheck.instantiate (fun i => underOuter outer (symbols i)) quotients =
      (fun group n => (symbols group).evaluate (extendValue n (Formula.point outer quotients))) :=
  funext fun group => funext fun n => underOuter_evaluates outer (symbols group) n quotients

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
  have bare := (retag_evaluates env profile.output_sort profile.output_cube (.apply op arguments) result).mp read
  obtain ⟨row, reads, _⟩ := LedgerIteration.TargetEvaluation.inspect records env bare
  refine ⟨row, fun slot => ?_⟩
  let selected := profile.location sort slot
  exact (retag_evaluates env (profile.input_sort sort slot).symm (profile.input_cube sort slot).symm
    ((table selected.1).lower sort profiles model (extendValue selected.2 values)) (records.input row slot)).mp (reads slot)

private theorem call_evaluates (full : LedgerIteration.FullTarget records (domains.templates C)) {depth : Nat}
    (op : signature.lower.Operation) (table : Fin (profiles op).count → Source sort profiles period (depth+1))
    (outer : Remainders period depth) (children : ∀ group, Family sort profiles model env (table group) outer)
    (accepted : ∀ quotients, (profiles op).telescope.Fits sort (tuple sort (profiles op).count
      (SignatureResiduePolynomialCalls.TelescopeCheck.instantiate (fun group => underOuter outer (children group).symbol) quotients)))
    (quotients : Fin depth → Nat) :
    let values := Formula.point outer quotients
    DemandTerm.Eval records env (((Source.call op table).lower sort profiles model values).lower C)
      ((observeSymbol (fun group => (children group).symbol) (profiles op).observe).evaluate values) := by
  let values := Formula.point outer quotients
  let profile := profiles op
  let symbols := fun group => (children group).symbol
  let input := fun group n => (symbols group).evaluate (extendValue n values)
  let args := profile.inputs sort input
  have active : profile.telescope.Fits sort (tuple sort profile.count input) := by
    have tests := accepted quotients
    rw [actual_streams] at tests
    exact tests
  have valid := (profile.valid_iff sort records input).mpr active
  obtain ⟨row, aligned⟩ := full.eligible args (((domains.context op).valid_iff_checks records full.functional args).mp valid)
  let codes := childAt sort profiles model (scope := scope) op table values
  have reads (slot : Slot op) : DemandTerm.Eval records env ((codes slot).lower C) (records.input row slot) := by
    let selected := profile.location sort slot
    have literal : records.input row slot = input selected.1 selected.2 :=
      (aligned slot).trans (profile.inputs_location sort input slot)
    rw [literal]
    exact (retag_evaluates env (profile.input_sort sort slot).symm (profile.input_cube sort slot).symm
      ((table selected.1).lower sort profiles model (extendValue selected.2 values)) _).mpr
        ((children selected.1).evaluates selected.2 quotients)
  have actual : DemandTerm.Eval records env ((Signature.Code.apply op codes).lower C) (records.output row) :=
    DemandTerm.Eval.call (records := records) (env := env) (op := op) (fun slot => (codes slot).lower C) row reads
  have agrees : (fun group n => records.input row (profile.slot sort group n)) = input :=
    funext fun group => funext fun n => (aligned _).trans (profile.inputs_slot sort input group n)
  have outputEq := (model.observes op row).trans ((congrArg profile.observe.evaluate agrees).trans
    (observeSymbol_correct symbols values profile.observe).symm)
  exact (retag_evaluates env profile.output_sort profile.output_cube (.apply op codes) _).mpr
    (outputEq ▸ actual)

private def rejectChild {depth : Nat} (op : signature.lower.Operation)
    (table : Fin (profiles op).count → Source sort profiles period (depth+1))
    (outer : Remainders period depth) (group : Fin (profiles op).count) (r : Fin (period+1))
    (rejected : Rejected sort profiles model env (table group) (extend r outer)) :
    Rejected sort profiles model env (Source.call op table) outer :=
  let outerQ : Fin depth → Nat := fun i => rejected.quotients i.succ
  let n := (period+1) * rejected.quotients 0 + r.val
  ⟨outerQ, (group.val, n) :: rejected.path, fun _ found => by
    let values := Formula.point outer outerQ
    obtain ⟨row, each⟩ := inspect_call sort profiles model env op table values found
    let slot := (profiles op).slot sort group n
    have read := each slot
    change DemandTerm.Eval records env (((table ((profiles op).location sort slot).1).lower sort profiles model
      (extendValue ((profiles op).location sort slot).2 values)).lower C) (records.input row slot) at read
    rw [(profiles op).location_slot sort group n] at read
    change DemandTerm.Eval records env (((table group).lower sort profiles model (extendValue n values)).lower C)
      (records.input row slot) at read
    rw [← point_extend r outer (rejected.quotients 0) outerQ, extend_eta rejected.quotients] at read
    exact rejected.no_result _ read⟩

private def rejectDomain (full : LedgerIteration.FullTarget records (domains.templates C)) {depth : Nat}
    (op : signature.lower.Operation) (table : Fin (profiles op).count → Source sort profiles period (depth+1))
    (outer : Remainders period depth) (children : ∀ group, Family sort profiles model env (table group) outer)
    (failed : SignatureResiduePolynomialCalls.TelescopeCheck.Failure sort (profiles op).telescope
      (fun group => underOuter outer (children group).symbol)) :
    Rejected sort profiles model env (Source.call op table) outer :=
  ⟨failed.values, [(failed.location.1.val, failed.location.2)], fun _ hit => by
    let values := Formula.point outer failed.values
    obtain ⟨row, each⟩ := inspect_call sort profiles model env op table values hit
    let profile := profiles op
    let input := fun group n => (children group).symbol.evaluate (extendValue n values)
    have actualInput : (fun slot => records.input row slot) = profile.inputs sort input := by
      funext slot
      let selected := profile.location sort slot
      let args := extendValue selected.2 values
      have actual := (children selected.1).evaluates selected.2 failed.values
      have same := LedgerIteration.TargetEvaluation.unique records env full.functional
        (((table selected.1).lower sort profiles model args).lower C) (each slot) actual
      exact same.trans (profile.inputs_location sort input slot).symm
    have valid := ((domains.context op).valid_iff_checks records full.functional _).mpr (full.reverse row)
    apply failed.rejects
    rw [actual_streams]
    exact (profile.valid_iff sort records input).mp (actualInput ▸ valid)⟩

/-- Check the whole source on a specified residue slice. Only the
    syntactically selected branch is tested. Under each constructor
    binder every new residue is explored with unbounded quotients. -/
def inferAt (full : LedgerIteration.FullTarget records (domains.templates C)) :
    ∀ {depth} (source : Source sort profiles period depth) (outer : Remainders period depth),
      Sum (Checked sort profiles model env source outer) (Rejected sort profiles model env source outer)
  | _, .numeral number, _ => .inl ⟨number, fun _ => model.numeral_evaluates env _⟩
  | _, .caseOf probe branches, outer =>
    let chosen := residue period (probe.evaluate (fun slot => (outer slot).val))
    match inferAt full (branches chosen) outer with
    | .inl solved => .inl ⟨solved.symbol, fun quotients => by
        dsimp only
        rw [lower, chosen_branch probe outer quotients]
        exact solved.evaluates quotients⟩
    | .inr rejected => .inr ⟨rejected.quotients, rejected.path, fun result hit => by
        rw [lower, chosen_branch probe outer rejected.quotients] at hit
        exact rejected.no_result result hit⟩
  | _, .call op table, outer =>
    match collect (profiles op).count (fun group =>
      collect (period+1) (fun r => inferAt full (table group) (extend r outer))) with
    | .inr ⟨group, r, failed⟩ => .inr (rejectChild sort profiles model env op table outer group r failed)
    | .inl each =>
      let children := fun group => combine sort profiles model env (each group)
      match SignatureResiduePolynomialCalls.TelescopeCheck.solve sort (profiles op).telescope
          (fun group => underOuter outer (children group).symbol) with
      | .inr failed => .inr (rejectDomain sort profiles model env full op table outer children failed)
      | .inl proven => .inl ⟨observeSymbol (fun group => (children group).symbol) (profiles op).observe,
          call_evaluates sort profiles model env full op table outer children proven⟩

theorem resultAt_iff (full : LedgerIteration.FullTarget records (domains.templates C)) {depth : Nat}
    {source : Source sort profiles period depth} {outer : Remainders period depth}
    (verified : Checked sort profiles model env source outer) (quotients : Fin depth → Nat) (result : Nat) :
    let values := Formula.point outer quotients
    DemandTerm.Eval records env ((source.lower sort profiles model values).lower C) result ↔
      result = verified.symbol.evaluate values := by
  constructor
  · intro actual
    exact LedgerIteration.TargetEvaluation.unique records env full.functional _ actual (verified.evaluates quotients)
  · rintro rfl
    exact verified.evaluates quotients

theorem inferAt_succeeds (full : LedgerIteration.FullTarget records (domains.templates C)) {depth : Nat}
    (source : Source sort profiles period depth) (outer : Remainders period depth) :
    (∃ checked, source.inferAt sort profiles model env full outer = .inl checked) ↔
      ∀ quotients, ∃ result : Nat, DemandTerm.Eval records env
        ((source.lower sort profiles model (Formula.point outer quotients)).lower C) result := by
  constructor
  · rintro ⟨checked, _⟩ quotients
    exact ⟨_, checked.evaluates quotients⟩
  · intro available
    cases result : source.inferAt sort profiles model env full outer with
    | inl checked => exact ⟨checked, rfl⟩
    | inr rejected =>
      obtain ⟨value, returned⟩ := available rejected.quotients
      exact (rejected.no_result value returned).elim

/-- Exhaust the finite outer classes and assemble one conditional result.
    This check accepts precisely when the actual source evaluates at
    every valuation. A rejection exhibits a genuine absent evaluation. -/
structure Complete {depth : Nat} (source : Source sort profiles period depth) where
  symbol : Formula period depth
  evaluates : ∀ values, DemandTerm.Eval records env ((source.lower sort profiles model values).lower C)
    (symbol.evaluate values)

structure Counterexample {depth : Nat} (source : Source sort profiles period depth) where
  values : Fin depth → Nat
  path : List (Nat × Nat)
  no_result : ∀ result : Nat, ¬ DemandTerm.Eval records env ((source.lower sort profiles model values).lower C) result

def infer (full : LedgerIteration.FullTarget records (domains.templates C)) {depth : Nat}
    (source : Source sort profiles period depth) :
    Sum (Complete sort profiles model env source) (Counterexample sort profiles model env source) :=
  match collectRemainders period depth (source.inferAt sort profiles model env full) with
  | .inr ⟨remainders, fault⟩ => .inr ⟨Formula.point remainders fault.quotients, fault.path, fault.no_result⟩
  | .inl every =>
    let answers := fun remainders => (every remainders).symbol
    .inl ⟨combineSymbols depth id answers, fun values => by
      have computed := (every (fun slot => residue period (values slot))).evaluates
        (fun slot => values slot / (period+1))
      dsimp only at computed
      rw [recover_point values] at computed
      rw [combineSymbols_evaluates]
      exact computed⟩

theorem result_iff (full : LedgerIteration.FullTarget records (domains.templates C)) {depth : Nat}
    {source : Source sort profiles period depth} (verified : Complete sort profiles model env source)
    (values : Fin depth → Nat) (result : Nat) :
    DemandTerm.Eval records env ((source.lower sort profiles model values).lower C) result ↔
      result = verified.symbol.evaluate values :=
  ⟨fun actual => LedgerIteration.TargetEvaluation.unique records env full.functional _ actual (verified.evaluates values),
    fun same => same.symm ▸ verified.evaluates values⟩

theorem infer_succeeds (full : LedgerIteration.FullTarget records (domains.templates C)) {depth : Nat}
    (source : Source sort profiles period depth) :
    (∃ checked, source.infer sort profiles model env full = .inl checked) ↔
      ∀ values, ∃ result : Nat, DemandTerm.Eval records env ((source.lower sort profiles model values).lower C) result := by
  constructor
  · rintro ⟨checked, _⟩ values
    exact ⟨_, checked.evaluates values⟩
  · intro available
    cases status : source.infer sort profiles model env full with
    | inl checked => exact ⟨checked, rfl⟩
    | inr rejected =>
      obtain ⟨value, evaluated⟩ := available rejected.values
      exact (rejected.no_result value evaluated).elim

end Source
end NatCubical.Glue.Sections.SignatureResidueBranchCalls
