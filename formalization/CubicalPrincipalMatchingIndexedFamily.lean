import CubicalPrincipalMatchingPositiveInduction

namespace NatCubical.Glue.Sections.PrincipalMatching

open BoundSides (CubeSub)
open ConstructorCharts

universe m

/-- A constructor profile at every generalized external parameter, with
    an actual structural argument table for each cube substitution. -/
structure IndexedFamily (J : SortCategory.{m,m}) where
  parameter : Presheaf.{m}
  root : J.Obj
  Slot : ∀ {d}, parameter.At d → Type m
  inputSort : ∀ {d} (gamma : parameter.At d), Slot gamma → J.Obj
  inputCube : ∀ {d} (gamma : parameter.At d), Slot gamma → Nat
  reindexSlot : ∀ {d e} (gamma : parameter.At d) (sub : CubeSub d e)
    (slot : Slot (parameter.restrict gamma sub)),
    TableExpr (inputSort gamma) (inputCube gamma)
      (inputSort (parameter.restrict gamma sub) slot) (inputCube (parameter.restrict gamma sub) slot)

namespace IndexedFamily

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} (C : DiagramChain.{m,m,m,m} S J)
    (family : IndexedFamily J)

abbrev Address := (d : Nat) × family.parameter.At d

def reindex (atParameter : family.Address) {e : Nat} (sub : CubeSub atParameter.1 e) : family.Address :=
  ⟨e, family.parameter.restrict atParameter.2 sub⟩

/-- The profile is independent of the supplied shape chain. Its empty rows
    merely supply the syntax indices before the constructors are generated. -/
def profile : SupportBoundRowChain.{m,m,m,m,m,m,m} C where
  Operation := family.Address
  Slot op := family.Slot op.2
  Row _ _ := PEmpty
  inputSort op := family.inputSort op.2
  inputCube op := family.inputCube op.2
  outputSort _ := family.root
  outputCube op := op.1
  input _ {_} row _ := PEmpty.elim row
  output _ {_} row := PEmpty.elim row
  advance _ row := row
  input_move _ row _ := PEmpty.elim row
  output_move _ row := PEmpty.elim row

def templates : ReverseTemplates.{m,m,m,m,m,m,m,m} (family.profile C) where
  Index _ := PEmpty
  test _ index := PEmpty.elim index

def seed (base : Diagram.{m,m,m} J) : LedgerIteration.State (family.profile C) where
  carrier := base
  live :=
    { records :=
        { Row := fun _ => PEmpty
          input := fun row _ => PEmpty.elim row
          output := fun row => PEmpty.elim row }
      templates := family.templates C
      prior := ⟨fun _ _ => False⟩ }

structure IndexProjection where
  parent : J.Obj
  project : J.Hom family.root parent
  index : ∀ address : family.Address,
    TableExpr (family.inputSort address.2) (family.inputCube address.2) parent address.1

section Structural

variable {C}

/-- The structural argument language has no partial primitive. -/
def tableTerm {scope : DemandScope.{m,m,m} J} {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C} :
    ∀ {i d}, TableExpr scope.sort scope.cube i d → DemandTerm R scope i d
  | _, _, .entry name => .var name
  | _, _, .restrict sub child => .restrict sub (tableTerm child)
  | _, _, .project arrow child => .project arrow (tableTerm child)

theorem table_eval {scope : DemandScope.{m,m,m} J} {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C}
    {X : Diagram.{m,m,m} J} (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R X)
    (env : scope.Env X) {i d} (expr : TableExpr scope.sort scope.cube i d) :
    DemandTerm.Eval records env (tableTerm expr) (expr.evaluate X env) := by
  induction expr with
  | entry name => exact .var name
  | restrict sub child ih => exact .restrict sub ih
  | project arrow child ih => exact .project arrow ih

theorem table_licensed {scope : DemandScope.{m,m,m} J} {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C}
    (templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R) (premises : DemandTest R scope → Prop)
    {i d} (expr : TableExpr scope.sort scope.cube i d) :
    DemandTerm.Licensed templates premises (tableTerm expr) := by
  induction expr with
  | entry name => exact .var name
  | restrict sub child ih => exact .restrict sub ih
  | project arrow child ih => exact .project arrow ih

end Structural

inductive Clause (index : family.IndexProjection) : J.Obj → Nat → Type m where
  | uniform (address : family.Address) {e} (sub : CubeSub address.1 e) : Clause index family.root e
  | outputIndex (address : family.Address) : Clause index index.parent address.1

def reindexedTerms (address : family.Address) {e} (sub : CubeSub address.1 e)
    (slot : (family.profile C).Slot (family.reindex address sub)) :
    DemandTerm (family.profile C) ((family.profile C).scopeOf address)
      ((family.profile C).inputSort (family.reindex address sub) slot)
      ((family.profile C).inputCube (family.reindex address sub) slot) :=
  tableTerm (R := family.profile C) (scope := (family.profile C).scopeOf address)
    (family.reindexSlot address.2 sub slot)

def arguments (address : family.Address) :
    DemandSubstitution (family.profile C) ((family.profile C).scopeOf address)
      ((family.profile C).scopeOf address) := fun slot =>
  DemandTerm.var (R := family.profile C) (scope := (family.profile C).scopeOf address) slot

def body (address : family.Address) :
    DemandTerm (family.profile C) ((family.profile C).scopeOf address) family.root address.1 :=
  DemandTerm.call (R := family.profile C) address (family.arguments C address)

def indexTerm (index : family.IndexProjection) (address : family.Address) :
    DemandTerm (family.profile C) ((family.profile C).scopeOf address) index.parent address.1 :=
  tableTerm (R := family.profile C) (scope := (family.profile C).scopeOf address) (index.index address)

def declaration (index : family.IndexProjection) :
    ∀ {i d}, family.Clause index i d → Declaration (family.profile C) i d
  | _, _, .uniform address sub =>
    { scope := (family.profile C).scopeOf address
      Premise := PEmpty
      test := PEmpty.elim
      left := .restrict sub (family.body C address)
      right := DemandTerm.call (R := family.profile C) (scope := (family.profile C).scopeOf address)
        (family.reindex address sub) (family.reindexedTerms C address sub) }
  | _, _, .outputIndex address =>
    { scope := (family.profile C).scopeOf address
      Premise := PEmpty
      test := PEmpty.elim
      left := .project index.project (family.body C address)
      right := family.indexTerm C index address }

def theory (index : family.IndexProjection) : Theory (family.profile C) where
  Rule := family.Clause index
  declare := family.declaration C index

private theorem call_licensed {scope : DemandScope.{m,m,m} J}
    (premises : DemandTest (family.profile C) scope → Prop) (address : family.Address)
    (arguments : DemandSubstitution (family.profile C) ((family.profile C).scopeOf address) scope)
    (witnessed : ∀ slot, DemandTerm.Licensed (family.templates C) premises (arguments slot)) :
    DemandTerm.Licensed (family.templates C) premises (DemandTerm.call (R := family.profile C) address arguments) :=
  DemandTerm.Licensed.call (templates := family.templates C) (assumed := premises) address arguments witnessed
    (fun impossible => PEmpty.elim impossible)

/-- The two constructor laws are licensed, since argument routing is
    structural and constructor domains in this family are total. -/
def licensed (index : family.IndexProjection) : LicensedTheory (family.templates C) where
  theory := family.theory C index
  left rule := by
    cases rule with
    | uniform address sub =>
      change DemandTerm.Licensed (family.templates C) _ (.restrict sub (family.body C address))
      exact .restrict sub (family.call_licensed C _ address (family.arguments C address) (fun slot => .var slot))
    | outputIndex address =>
      change DemandTerm.Licensed (family.templates C) _ (.project index.project (family.body C address))
      exact .project index.project (family.call_licensed C _ address (family.arguments C address) (fun slot => .var slot))
  right rule := by
    cases rule with
    | uniform address sub =>
      exact family.call_licensed C _ (family.reindex address sub) (family.reindexedTerms C address sub)
        (fun slot => table_licensed (scope := (family.profile C).scopeOf address) _ _
          (family.reindexSlot address.2 sub slot))
    | outputIndex address =>
      change DemandTerm.Licensed (family.templates C) _ (family.indexTerm C index address)
      exact table_licensed (scope := (family.profile C).scopeOf address) _ _ (index.index address)

variable (index : family.IndexProjection) (base : Diagram.{m,m,m} J)

noncomputable abbrev model :=
  (family.theory C index).canonicalRecords (family.seed C base)

noncomputable abbrev modelDiagram :=
  ((family.theory C index).canonicalChain (family.seed C base)).colimit

theorem modelFull : LedgerIteration.FullTarget (family.model C index base) (family.templates C) :=
  (family.theory C index).canonical_full (family.seed C base)

theorem modelLaws : (family.theory C index).Models (family.model C index base) :=
  (family.licensed C index).canonical_models (family.seed C base)

theorem existsRow (address : family.Address) (inputs : ((family.profile C).scopeOf address).Env
    (family.modelDiagram C index base)) :
    ∃ row : (family.model C index base).Row address,
      ∀ slot, (family.model C index base).input row slot = inputs slot :=
  (family.modelFull C index base).eligible (op := address) inputs (fun impossible => PEmpty.elim impossible)

/-- The actual family application, choosing a row only after its inputs exist. -/
noncomputable def application (address : family.Address) (inputs : ((family.profile C).scopeOf address).Env
    (family.modelDiagram C index base)) :
    ((family.modelDiagram C index base).carrier family.root).At address.1 :=
  (family.model C index base).output (Classical.choose (family.existsRow C index base address inputs))

theorem evaluates_application (address : family.Address) (inputs : ((family.profile C).scopeOf address).Env
    (family.modelDiagram C index base)) :
    DemandTerm.Eval (family.model C index base) inputs (family.body C address)
      (family.application C index base address inputs) := by
  let row := Classical.choose (family.existsRow C index base address inputs)
  have matchesInputs := Classical.choose_spec (family.existsRow C index base address inputs)
  refine DemandTerm.Eval.call (records := family.model C index base) (env := inputs)
    (family.arguments C address) row ?_
  intro slot
  exact (matchesInputs slot).symm ▸ DemandTerm.Eval.var (records := family.model C index base)
    (scope := (family.profile C).scopeOf address) (env := inputs) slot

noncomputable def reindexedInputs (address : family.Address) {e} (sub : CubeSub address.1 e)
    (inputs : ((family.profile C).scopeOf address).Env (family.modelDiagram C index base)) :
    ((family.profile C).scopeOf (family.reindex address sub)).Env (family.modelDiagram C index base) :=
  fun slot => TableExpr.evaluate (family.modelDiagram C index base) inputs (family.reindexSlot address.2 sub slot)

theorem evaluates_reindexed (address : family.Address) {e} (sub : CubeSub address.1 e)
    (inputs : ((family.profile C).scopeOf address).Env (family.modelDiagram C index base)) :
    DemandTerm.Eval (family.model C index base) inputs
      (DemandTerm.call (R := family.profile C) (family.reindex address sub) (family.reindexedTerms C address sub))
      (family.application C index base (family.reindex address sub)
        (family.reindexedInputs C index base address sub inputs)) := by
  have atSlots := family.evaluates_application C index base (family.reindex address sub)
    (family.reindexedInputs C index base address sub inputs)
  exact atSlots.substitutePositive (entries := family.reindexedTerms C address sub)
    (fun slot => table_eval (family.model C index base) inputs (family.reindexSlot address.2 sub slot))

/-- The generated application restricts along the external parameter and the
    complete recursive argument table, with a literal equality of results. -/
theorem application_natural (address : family.Address) {e} (sub : CubeSub address.1 e)
    (inputs : ((family.profile C).scopeOf address).Env (family.modelDiagram C index base)) :
    ((family.modelDiagram C index base).carrier family.root).restrict
      (family.application C index base address inputs) sub =
    family.application C index base (family.reindex address sub) (family.reindexedInputs C index base address sub inputs) := by
  obtain ⟨_, left, right⟩ := family.modelLaws C index base
    (Clause.uniform (index := index) address sub) inputs (fun impossible => PEmpty.elim impossible)
  let model := family.model C index base
  have functional : LedgerIteration.TargetEvaluation.Functional model := (family.modelFull C index base).functional
  have leftComputed := DemandTerm.Eval.restrict sub (family.evaluates_application C index base address inputs)
  exact (LedgerIteration.TargetEvaluation.unique model inputs functional _ leftComputed left).trans
    (LedgerIteration.TargetEvaluation.unique model inputs functional _ right
      (family.evaluates_reindexed C index base address sub inputs))

/-- The output lies over the actual prescribed structural index term. -/
theorem application_index (address : family.Address)
    (inputs : ((family.profile C).scopeOf address).Env (family.modelDiagram C index base)) :
    ((family.modelDiagram C index base).arrow index.project).apply (family.application C index base address inputs) =
      TableExpr.evaluate (family.modelDiagram C index base) inputs (index.index address) := by
  obtain ⟨_, left, right⟩ := family.modelLaws C index base (Clause.outputIndex (index := index) address) inputs (fun impossible => PEmpty.elim impossible)
  let model := family.model C index base
  have functional : LedgerIteration.TargetEvaluation.Functional model := (family.modelFull C index base).functional
  have leftComputed := DemandTerm.Eval.project index.project (family.evaluates_application C index base address inputs)
  exact (LedgerIteration.TargetEvaluation.unique model inputs functional _ leftComputed left).trans
    (LedgerIteration.TargetEvaluation.unique model inputs functional _ right
      (table_eval (scope := (family.profile C).scopeOf address) model inputs (index.index address)))

theorem application_section
    (display : CanonicalDisplayed.Algebra (family.theory C index) (family.seed C base))
    (address : family.Address) (inputs : ((family.profile C).scopeOf address).Env (family.modelDiagram C index base)) :
    DemandTerm.Eval display.methods.totalRows (inputs.map display.sectionMap)
      (family.body C address)
      ⟨family.application C index base address inputs,
        display.liftValue (family.application C index base address inputs)⟩ :=
  display.section_pair (family.application C index base address inputs) ▸
    display.section_evaluates (family.evaluates_application C index base address inputs)

/-- Pull the typed registry back along an arbitrary natural parameter map. -/
def pullback {new : Presheaf.{m}} (change : Map new family.parameter) : IndexedFamily J where
  parameter := new
  root := family.root
  Slot gamma := family.Slot (change.apply gamma)
  inputSort gamma := family.inputSort (change.apply gamma)
  inputCube gamma := family.inputCube (change.apply gamma)
  reindexSlot {_d e} gamma sub :=
    let profile (restricted : family.parameter.At e) :=
      ∀ slot : family.Slot restricted,
        TableExpr (family.inputSort (change.apply gamma)) (family.inputCube (change.apply gamma))
          (family.inputSort restricted slot) (family.inputCube restricted slot)
    cast (congrArg profile (change.natural gamma sub)) (family.reindexSlot (change.apply gamma) sub)

def pullbackIndex {new : Presheaf.{m}} (change : Map new family.parameter) : (family.pullback change).IndexProjection where
  parent := index.parent
  project := index.project
  index address := index.index ⟨address.1, change.apply address.2⟩

noncomputable def castInputs {d} {first last : family.parameter.At d}
    (same : first = last) (inputs : ((family.profile C).scopeOf ⟨d, first⟩).Env (family.modelDiagram C index base)) :
    ((family.profile C).scopeOf ⟨d, last⟩).Env (family.modelDiagram C index base) :=
  cast (congrArg (fun gamma => ((family.profile C).scopeOf ⟨d, gamma⟩).Env
    (family.modelDiagram C index base)) same) inputs

theorem application_cast {d} {first last : family.parameter.At d}
    (same : first = last) (inputs : ((family.profile C).scopeOf ⟨d, first⟩).Env (family.modelDiagram C index base)) :
    family.application C index base ⟨d, first⟩ inputs =
      family.application C index base ⟨d, last⟩ (family.castInputs C index base same inputs) := by
  cases same
  rfl

noncomputable def applicationOver {new : Presheaf.{m}} (change : Map new family.parameter)
    {d} (gamma : new.At d)
    (inputs : ((family.profile C).scopeOf ⟨d, change.apply gamma⟩).Env
      (family.modelDiagram C index base)) :
    ((family.modelDiagram C index base).carrier family.root).At d :=
  family.application C index base ⟨d, change.apply gamma⟩ inputs

noncomputable def inputsOver {new : Presheaf.{m}} (change : Map new family.parameter)
    {d e} (gamma : new.At d) (sub : CubeSub d e)
    (inputs : ((family.profile C).scopeOf ⟨d, change.apply gamma⟩).Env
      (family.modelDiagram C index base)) :
    ((family.profile C).scopeOf ⟨e, change.apply (new.restrict gamma sub)⟩).Env (family.modelDiagram C index base) :=
  family.castInputs C index base (change.natural gamma sub)
    (family.reindexedInputs C index base ⟨d, change.apply gamma⟩ sub inputs)

private theorem evaluate_cast_table (address : family.Address) {e}
    {first last : family.parameter.At e} (same : first = last)
    (route : ∀ slot : family.Slot first,
      TableExpr (family.inputSort address.2) (family.inputCube address.2)
        (family.inputSort first slot) (family.inputCube first slot))
    (inputs : ((family.profile C).scopeOf address).Env (family.modelDiagram C index base)) :
    family.castInputs C index base same (fun slot => TableExpr.evaluate (family.modelDiagram C index base) inputs (route slot)) =
      fun slot => TableExpr.evaluate (family.modelDiagram C index base) inputs
        ((cast (congrArg (fun gamma => ∀ entry : family.Slot gamma,
          TableExpr (family.inputSort address.2) (family.inputCube address.2)
            (family.inputSort gamma entry) (family.inputCube gamma entry)) same) route) slot) := by
  cases same
  rfl

/-- Semantic transport of the arguments evaluates exactly the route
    compiled from the pulled-back parameter registry. -/
theorem inputsOver_compiled {new : Presheaf.{m}} (change : Map new family.parameter)
    {d e} (gamma : new.At d) (sub : CubeSub d e)
    (inputs : ((family.profile C).scopeOf ⟨d, change.apply gamma⟩).Env
      (family.modelDiagram C index base)) :
    family.inputsOver C index base change gamma sub inputs =
      fun slot => TableExpr.evaluate (family.modelDiagram C index base) inputs
        ((family.pullback change).reindexSlot gamma sub slot) :=
  family.evaluate_cast_table C index base ⟨d, change.apply gamma⟩ (change.natural gamma sub)
    (family.reindexSlot (change.apply gamma) sub) inputs

/-- Arbitrary natural changes of external parameters commute with
    restriction of the actual indexed constructor family. -/
theorem applicationOver_natural {new : Presheaf.{m}} (change : Map new family.parameter)
    {d e} (gamma : new.At d) (sub : CubeSub d e)
    (inputs : ((family.profile C).scopeOf ⟨d, change.apply gamma⟩).Env
      (family.modelDiagram C index base)) :
    ((family.modelDiagram C index base).carrier family.root).restrict
        (family.applicationOver C index base change gamma inputs) sub =
      family.applicationOver C index base change (new.restrict gamma sub)
        (family.inputsOver C index base change gamma sub inputs) :=
  (family.application_natural C index base ⟨d, change.apply gamma⟩ sub inputs).trans
    (family.application_cast C index base (change.natural gamma sub)
      (family.reindexedInputs C index base ⟨d, change.apply gamma⟩ sub inputs))

theorem applicationOver_index {new : Presheaf.{m}} (change : Map new family.parameter)
    {d} (gamma : new.At d)
    (inputs : ((family.profile C).scopeOf ⟨d, change.apply gamma⟩).Env
      (family.modelDiagram C index base)) :
    ((family.modelDiagram C index base).arrow index.project).apply
        (family.applicationOver C index base change gamma inputs) =
      TableExpr.evaluate (family.modelDiagram C index base) inputs ((family.pullbackIndex index change).index ⟨d, gamma⟩) :=
  family.application_index C index base ⟨d, change.apply gamma⟩ inputs

section Comparison

variable {new : Presheaf.{m}} (change : Map new family.parameter)

def mapAddress (address : (family.pullback change).Address) : family.Address :=
  ⟨address.1, change.apply address.2⟩

/-- Relabeling is an actual full interpretation of the pulled-back
    operations in the canonical carrier of the original registry. -/
noncomputable def reindexedModel : DemandInterpretation ((family.pullback change).profile C)
    (family.modelDiagram C index base) where
  Row op := (family.model C index base).Row (family.mapAddress change op)
  input row slot := (family.model C index base).input row slot
  output row := (family.model C index base).output row

theorem reindexedFull : LedgerIteration.FullTarget (family.reindexedModel C index base change)
    ((family.pullback change).templates C) where
  functional := fun {_} first last equal => (family.modelFull C index base).functional first last equal
  eligible {op} inputs _ := family.existsRow C index base (family.mapAddress change op) inputs
  reverse _ impossible := PEmpty.elim impossible

private theorem evaluates_over (address : (family.pullback change).Address)
    (inputs : (((family.pullback change).profile C).scopeOf address).Env (family.modelDiagram C index base)) :
    DemandTerm.Eval (family.reindexedModel C index base change) inputs
      ((family.pullback change).body C address)
      (family.applicationOver C index base change address.2 inputs) := by
  let row := Classical.choose (family.existsRow C index base (family.mapAddress change address) inputs)
  have matched := Classical.choose_spec (family.existsRow C index base (family.mapAddress change address) inputs)
  refine DemandTerm.Eval.call (records := family.reindexedModel C index base change) (env := inputs)
    ((family.pullback change).arguments C address) row ?_
  intro slot
  exact (matched slot).symm ▸ DemandTerm.Eval.var (records := family.reindexedModel C index base change)
    (scope := ((family.pullback change).profile C).scopeOf address) (env := inputs) slot

theorem reindexedLaws : ((family.pullback change).theory C (family.pullbackIndex index change)).Models
    (family.reindexedModel C index base change) := by
  intro i d clause env _
  cases clause with
  | uniform address sub =>
    let pulled := family.pullback change
    let next := pulled.reindex address sub
    let routed := family.inputsOver C index base change address.2 sub env
    let result := family.applicationOver C index base change address.2 env
    let nextResult := family.applicationOver C index base change next.2 routed
    have agrees : ((family.modelDiagram C index base).carrier family.root).restrict result sub = nextResult :=
      family.applicationOver_natural C index base change address.2 sub env
    refine ⟨nextResult, ?_, ?_⟩
    · rw [← agrees]
      exact DemandTerm.Eval.restrict sub (family.evaluates_over C index base change address env)
    · have evaluated := family.evaluates_over C index base change next routed
      apply evaluated.substitutePositive (entries := pulled.reindexedTerms C address sub)
      intro slot
      have compiled : routed slot = TableExpr.evaluate (family.modelDiagram C index base) env
          (pulled.reindexSlot address.2 sub slot) :=
        congrFun (family.inputsOver_compiled C index base change address.2 sub env) slot
      rw [compiled]
      exact table_eval (scope := (pulled.profile C).scopeOf address)
        (family.reindexedModel C index base change) env (pulled.reindexSlot address.2 sub slot)
  | outputIndex address =>
    let pulled := family.pullback change
    let projected := IndexProjection.index (family.pullbackIndex index change) address
    have agrees := family.applicationOver_index C index base change address.2 env
    exact ⟨TableExpr.evaluate (family.modelDiagram C index base) env projected,
      agrees ▸ DemandTerm.Eval.project index.project (family.evaluates_over C index base change address env),
      table_eval (scope := (pulled.profile C).scopeOf address) (family.reindexedModel C index base change) env projected⟩

private noncomputable def reindexedSeed : LedgerIteration.SoundStage ((family.pullback change).seed C base)
    (family.reindexedModel C index base change) where
  map := ((family.theory C index).canonicalSeed (family.seed C base)).map
  rows := ⟨PEmpty.elim, fun row => PEmpty.elim row, fun row => PEmpty.elim row⟩
  sound impossible := False.elim impossible

private theorem reindexedPolicy :
    let pulled := family.pullback change
    let theory := pulled.theory C (family.pullbackIndex index change)
    let seed := pulled.seed C base
    ScheduledTarget.SoundPolicy (theory.index seed) seed theory.charts (family.reindexedModel C index base change) :=
  ((family.pullback change).theory C (family.pullbackIndex index change)).soundPolicy _
    ((family.pullback change).seed C base) (family.reindexedLaws C index base change)
    (family.reindexedFull C index base change).functional

/-- The canonical model of the recompiled family compares to the original
    free model over the same seed. The map needs no section of the parameter map. -/
noncomputable def canonicalComparison :
    DiagramMap ((family.pullback change).modelDiagram C (family.pullbackIndex index change) base)
      (family.modelDiagram C index base) :=
  let pulled := family.pullback change
  let theory := pulled.theory C (family.pullbackIndex index change)
  let seed := pulled.seed C base
  ScheduledTarget.targetFactor (theory.index seed) seed theory.charts (theory.start seed)
    (family.reindexedModel C index base change) (theory.least seed)
    (family.reindexedFull C index base change) (family.reindexedSeed C index base change)
    (family.reindexedPolicy C index base change)

noncomputable def canonicalComparisonRows :
    DemandInterpretation.Map ((family.pullback change).model C (family.pullbackIndex index change) base)
      (family.reindexedModel C index base change) (family.canonicalComparison C index base change) :=
  let pulled := family.pullback change
  let theory := pulled.theory C (family.pullbackIndex index change)
  let seed := pulled.seed C base
  ScheduledTarget.targetFactorRows (theory.index seed) seed theory.charts (theory.start seed)
    (family.reindexedModel C index base change) (theory.least seed)
    (family.reindexedFull C index base change) (family.reindexedSeed C index base change)
    (family.reindexedPolicy C index base change)

/-- The comparison sends every generated application to the original
    canonical application at its mapped parameter and mapped recursive inputs. -/
theorem canonicalComparison_application (address : (family.pullback change).Address)
    (inputs : (((family.pullback change).profile C).scopeOf address).Env
      ((family.pullback change).modelDiagram C (family.pullbackIndex index change) base)) :
    ((family.canonicalComparison C index base change).component family.root).apply
      ((family.pullback change).application C (family.pullbackIndex index change) base address inputs) =
    family.applicationOver C index base change address.2
      (inputs.map (family.canonicalComparison C index base change)) := by
  let pulled := family.pullback change
  let mapValues := family.canonicalComparison C index base change
  have image := (pulled.evaluates_application C (family.pullbackIndex index change) base address inputs).map
    (family.canonicalComparisonRows C index base change)
  have computed := family.evaluates_over C index base change address (inputs.map mapValues)
  exact LedgerIteration.TargetEvaluation.unique (family.reindexedModel C index base change) (inputs.map mapValues)
    (family.reindexedFull C index base change).functional (pulled.body C address) image computed

theorem canonicalComparison_seed {i d} (value : (base.carrier i).At d) :
    ((family.canonicalComparison C index base change).component i).apply
      (((((family.pullback change).theory C (family.pullbackIndex index change)).canonicalSeed
        ((family.pullback change).seed C base)).map.component i).apply value) =
      ((((family.theory C index).canonicalSeed (family.seed C base)).map.component i).apply value) := by
  let pulled := family.pullback change
  let theory := pulled.theory C (family.pullbackIndex index change)
  let seed := pulled.seed C base
  let target := family.reindexedModel C index base change
  let full := family.reindexedFull C index base change
  let seedMap := family.reindexedSeed C index base change
  let stateEq := ScheduledTarget.initial_state (theory.index seed) seed theory.charts
    (theory.start seed) (theory.least seed)
  let atStart := ((ScheduledTarget.castMap stateEq.symm).component i).apply value
  exact (congrArg ((family.canonicalComparison C index base change).component i).apply
    (ScheduledTarget.cast_back_value stateEq.symm (theory.canonicalStageSound seed (theory.start seed)) value)).trans
    ((ScheduledTarget.targetFactor_on_seed (theory.index seed) seed theory.charts (theory.start seed)
      target (theory.least seed) full seedMap (family.reindexedPolicy C index base change) atStart).trans
      (ScheduledTarget.castSound_value stateEq.symm (seedMap.prepared full) value))

theorem canonicalComparison_unique
    (map : DiagramMap ((family.pullback change).modelDiagram C (family.pullbackIndex index change) base)
      (family.modelDiagram C index base))
    (rows : DemandInterpretation.Map ((family.pullback change).model C (family.pullbackIndex index change) base)
      (family.reindexedModel C index base change) map)
    (onSeed : ∀ i d (value : (base.carrier i).At d),
      (map.component i).apply
        (((((family.pullback change).theory C (family.pullbackIndex index change)).canonicalSeed
          ((family.pullback change).seed C base)).map.component i).apply value) =
      ((((family.theory C index).canonicalSeed (family.seed C base)).map.component i).apply value)) :
    map = family.canonicalComparison C index base change := by
  let pulled := family.pullback change
  let theory := pulled.theory C (family.pullbackIndex index change)
  let seed := pulled.seed C base
  let stateEq := ScheduledTarget.initial_state (theory.index seed) seed theory.charts
    (theory.start seed) (theory.least seed)
  apply ScheduledTarget.unique_at_limit (theory.index seed) seed theory.charts (theory.start seed)
    (family.reindexedModel C index base change) (theory.least seed)
    (family.reindexedFull C index base change).functional map (family.canonicalComparison C index base change)
    rows (family.canonicalComparisonRows C index base change)
  intro i d value
  let original := ((ScheduledTarget.castMap stateEq).component i).apply value
  have same := ScheduledTarget.castSound_value stateEq
    (theory.canonicalStageSound seed (theory.start seed)) value
  exact (congrArg (map.component i).apply same.symm).trans
    ((onSeed i d original).trans ((family.canonicalComparison_seed C index base change original).symm.trans
      (congrArg ((family.canonicalComparison C index base change).component i).apply same)))

end Comparison

end IndexedFamily
end NatCubical.Glue.Sections.PrincipalMatching
