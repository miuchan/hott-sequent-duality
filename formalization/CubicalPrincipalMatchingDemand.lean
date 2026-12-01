import CubicalPrincipalMatchingSupport

namespace NatCubical.Glue.Sections.PrincipalMatching

open BoundSides (CubeSub)

universe u v w z o s r t x y q h

variable {S : DirectedStages.{z}} {J : SortCategory.{u,v}} {C : DiagramChain.{u,v,w,z} S J}
variable (R : SupportBoundRowChain.{u,v,w,z,o,s,r} C)

/-- Variables retain their total sort and cube before any application is tested. -/
structure DemandScope (J : SortCategory.{u,v}) where
  Variable : Type t
  sort : Variable → J.Obj
  cube : Variable → Nat

abbrev DemandScope.Env (scope : DemandScope.{u,v,t} J) (X : Diagram.{u,v,x} J) :=
  ∀ name, (X.carrier (scope.sort name)).At (scope.cube name)

def DemandScope.Env.map {scope : DemandScope.{u,v,t} J} {X : Diagram.{u,v,x} J} {Y : Diagram.{u,v,y} J}
    (f : DiagramMap X Y) (env : scope.Env X) : scope.Env Y :=
  fun name => (f.component (scope.sort name)).apply (env name)

/-- Well-founded demand terms; the external slot profile allows infinitary application. -/
inductive DemandTerm (scope : DemandScope.{u,v,t} J) : J.Obj → Nat → Type (max u v o s t) where
  | var (name : scope.Variable) : DemandTerm scope (scope.sort name) (scope.cube name)
  | restrict {i d e} (sub : CubeSub d e) : DemandTerm scope i d → DemandTerm scope i e
  | project {i k d} (f : J.Hom i k) : DemandTerm scope i d → DemandTerm scope k d
  | call (op : R.Operation) (arguments : ∀ slot : R.Slot op,
      DemandTerm scope (R.inputSort op slot) (R.inputCube op slot)) :
      DemandTerm scope (R.outputSort op) (R.outputCube op)

structure DemandInterpretation (X : Diagram.{u,v,x} J) where
  Row : R.Operation → Type q
  input : ∀ {op}, Row op → (slot : R.Slot op) → (X.carrier (R.inputSort op slot)).At (R.inputCube op slot)
  output : ∀ {op}, Row op → (X.carrier (R.outputSort op)).At (R.outputCube op)

namespace DemandInterpretation

def stage (a : S.Stage) : DemandInterpretation R (C.stage a) where
  Row := R.Row a
  input := R.input a
  output := R.output a

def limit : DemandInterpretation R C.colimit where
  Row op := (a : S.Stage) × R.Row a op
  input {op} row slot :=
    ((C.inclusion row.1).component (R.inputSort op slot)).apply (R.input row.1 row.2 slot)
  output {op} row :=
    ((C.inclusion row.1).component (R.outputSort op)).apply (R.output row.1 row.2)

variable {R} {X : Diagram.{u,v,x} J} {Y : Diagram.{u,v,y} J}

structure Map (source : DemandInterpretation R X) (target : DemandInterpretation R Y) (f : DiagramMap X Y) where
  row : ∀ {op}, source.Row op → target.Row op
  input {op} : ∀ (record : source.Row op) slot,
    target.input (row record) slot = (f.component (R.inputSort op slot)).apply (source.input record slot)
  output {op} : ∀ (record : source.Row op),
    target.output (row record) = (f.component (R.outputSort op)).apply (source.output record)

def advance {a b} (step : S.reaches a b) : Map (stage R a) (stage R b) (C.advance step) where
  row := R.advance step
  input record slot := R.input_move step record slot
  output record := R.output_move step record

def inclusion (a : S.Stage) : Map (stage R a) (limit R) (C.inclusion a) where
  row value := ⟨a, value⟩
  input _ _ := rfl
  output _ := rfl

end DemandInterpretation

namespace DemandTerm

variable {R} {scope : DemandScope.{u,v,t} J} {X : Diagram.{u,v,x} J}

/-- Evaluation uses actual rows, with a recursive witness for every argument. -/
inductive Eval (records : DemandInterpretation R X) (env : scope.Env X) :
    ∀ {i d}, DemandTerm R scope i d → (X.carrier i).At d → Prop where
  | var (name : scope.Variable) : Eval records env (.var name) (env name)
  | restrict {i d e} (sub : CubeSub d e) {term : DemandTerm R scope i d}
      {value : (X.carrier i).At d} :
      Eval records env term value → Eval records env (.restrict sub term) ((X.carrier i).restrict value sub)
  | project {i k d} (f : J.Hom i k) {term : DemandTerm R scope i d}
      {value : (X.carrier i).At d} :
      Eval records env term value → Eval records env (.project f term) ((X.arrow f).apply value)
  | call {op} (arguments : ∀ slot : R.Slot op, DemandTerm R scope (R.inputSort op slot) (R.inputCube op slot))
      (row : records.Row op) (inputs : ∀ slot, Eval records env (arguments slot) (records.input row slot)) :
      Eval records env (.call op arguments) (records.output row)

theorem Eval.map {Y : Diagram.{u,v,y} J} {source : DemandInterpretation R X}
    {target : DemandInterpretation R Y} {f : DiagramMap X Y} (maps : DemandInterpretation.Map source target f)
    {env : scope.Env X} {i d} {term : DemandTerm R scope i d} {value : (X.carrier i).At d}
    (evaluation : Eval source env term value) :
    Eval target (env.map f) term ((f.component i).apply value) := by
  induction evaluation with
  | var name => exact .var name
  | restrict sub _ ih =>
    rw [← (f.component _).natural]
    exact .restrict sub ih
  | project arrow _ ih =>
    rw [← f.commutes]
    exact .project arrow ih
  | call arguments row _ ih =>
    rw [← maps.output row]
    apply Eval.call arguments (maps.row row)
    intro slot
    rw [maps.input row slot]
    exact ih slot

abbrev atStage (a : S.Stage) {i d} (env : scope.Env (C.stage a)) (term : DemandTerm R scope i d)
    (value : ((C.stage a).carrier i).At d) :=
  Eval (DemandInterpretation.stage R a) env term value

def Eventual {a : S.Stage} {i d} (env : scope.Env (C.stage a)) (term : DemandTerm R scope i d) : Prop :=
  ∃ b, ∃ step : S.reaches a b, ∃ value : ((C.stage b).carrier i).At d,
    atStage b (env.map (C.advance step)) term value

theorem env_move_move {a b c : S.Stage} (env : scope.Env (C.stage a))
    (first : S.reaches a b) (next : S.reaches b c) :
    (env.map (C.advance first)).map (C.advance next) = env.map (C.advance (S.trans first next)) :=
  funext fun name => C.compose first next (env name)

theorem eventual_evaluates {a : S.Stage} {i d} {env : scope.Env (C.stage a)}
    {term : DemandTerm R scope i d} (witness : Eventual env term) :
    ∃ value, Eval (DemandInterpretation.limit R) (env.map (C.inclusion a)) term value := by
  obtain ⟨b, step, value, evaluate⟩ := witness
  have moved := evaluate.map (DemandInterpretation.inclusion (R := R) b)
  rw [show (env.map (C.advance step)).map (C.inclusion b) = env.map (C.inclusion a) from
    funext fun name => C.include_move step (env name)] at moved
  exact ⟨_, moved⟩

/-- Bounded witnessed subterms evaluate together while retaining their specified colimit images. -/
theorem gather_images {Index : Type h} (bounded : S.HasCommonBound Index) {a : S.Stage}
    (env : scope.Env (C.stage a)) (sortAt : Index → J.Obj) (cubeAt : Index → Nat)
    (terms : ∀ part, DemandTerm R scope (sortAt part) (cubeAt part))
    (condition : ∀ part, (C.colimit.carrier (sortAt part)).At (cubeAt part) → Prop)
    (each : ∀ part, ∃ b, ∃ step : S.reaches a b,
      ∃ value : ((C.stage b).carrier (sortAt part)).At (cubeAt part),
        atStage b (env.map (C.advance step)) (terms part) value ∧
          condition part (((C.inclusion b).component (sortAt part)).apply value)) :
    ∃ b, ∃ step : S.reaches a b,
      ∃ values : ∀ part, ((C.stage b).carrier (sortAt part)).At (cubeAt part),
        ∀ part, atStage b (env.map (C.advance step)) (terms part) (values part) ∧
          condition part (((C.inclusion b).component (sortAt part)).apply (values part)) := by
  let witnessStage : Index → S.Stage := fun part => Classical.choose (each part)
  obtain ⟨gathered, next⟩ := bounded witnessStage
  obtain ⟨common, afterOrigin, afterGathered⟩ := S.upper a gathered
  let first : ∀ part, S.reaches a (witnessStage part) := fun part => Classical.choose (Classical.choose_spec (each part))
  let entries : ∀ part, ((C.stage (witnessStage part)).carrier (sortAt part)).At (cubeAt part) :=
    fun part => Classical.choose (Classical.choose_spec (Classical.choose_spec (each part)))
  let onward : ∀ part, S.reaches (witnessStage part) common := fun part => S.trans (next part) afterGathered
  refine ⟨common, afterOrigin, fun part => C.move (onward part) (entries part), ?_⟩
  intro part
  have evidence := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (each part)))
  have moved := evidence.1.map (DemandInterpretation.advance (R := R) (onward part))
  rw [env_move_move env (first part) (onward part)] at moved
  exact ⟨moved, (C.include_move (onward part) (entries part)).symm ▸ evidence.2⟩

/-- A bounded family of eventually witnessed subterms can be evaluated together. -/
theorem gather {Index : Type h} (bounded : S.HasCommonBound Index) {a : S.Stage}
    (env : scope.Env (C.stage a)) (sortAt : Index → J.Obj) (cubeAt : Index → Nat)
    (terms : ∀ part, DemandTerm R scope (sortAt part) (cubeAt part))
    (each : ∀ part, Eventual env (terms part)) :
    ∃ b, ∃ step : S.reaches a b,
      ∃ values : ∀ part, ((C.stage b).carrier (sortAt part)).At (cubeAt part),
        ∀ part, atStage b (env.map (C.advance step)) (terms part) (values part) := by
  have witnesses : ∀ part, ∃ b, ∃ step : S.reaches a b,
      ∃ value : ((C.stage b).carrier (sortAt part)).At (cubeAt part),
        atStage b (env.map (C.advance step)) (terms part) value ∧ True := by
    intro part
    obtain ⟨b, step, value, evaluation⟩ := each part
    exact ⟨b, step, value, evaluation, True.intro⟩
  obtain ⟨b, step, values, evidence⟩ :=
    gather_images bounded env sortAt cubeAt terms (fun _ _ => True) witnesses
  exact ⟨b, step, values, fun part => (evidence part).1⟩

/-- A colimit evaluation on a stage-supplied environment lifts to an actual
    stage derivation with the same result in the colimit. -/
theorem lift_colimit_eval (bounded : ∀ op, S.HasCommonBound (R.Slot op))
    {a : S.Stage} (env : scope.Env (C.stage a)) {i d} {term : DemandTerm R scope i d}
    {value : (C.colimit.carrier i).At d}
    (evaluation : Eval (DemandInterpretation.limit R) (env.map (C.inclusion a)) term value) :
    ∃ b, ∃ step : S.reaches a b, ∃ original : ((C.stage b).carrier i).At d,
      atStage b (env.map (C.advance step)) term original ∧
        ((C.inclusion b).component i).apply original = value := by
  induction evaluation with
  | var name =>
    exact ⟨a, S.refl a, C.move (S.refl a) (env name), .var name, C.include_move (S.refl a) (env name)⟩
  | restrict sub _ ih =>
    obtain ⟨b, step, original, witnessed, same⟩ := ih
    refine ⟨b, step, _, .restrict sub witnessed, ?_⟩
    exact (((C.inclusion b).component _).natural original sub).symm.trans
      (congrArg (fun entry => (C.colimit.carrier _).restrict entry sub) same)
  | project arrow _ ih =>
    obtain ⟨b, step, original, witnessed, same⟩ := ih
    refine ⟨b, step, _, .project arrow witnessed, ?_⟩
    exact ((C.inclusion b).commutes arrow original).symm.trans
      (congrArg (C.colimit.arrow arrow).apply same)
  | @call op arguments tagged _ ih =>
    change ((b : S.Stage) × R.Row b op) at tagged
    obtain ⟨b, first, values, evidence⟩ :=
      gather_images (bounded op) env (R.inputSort op) (R.inputCube op) arguments
        (fun slot image => image = (DemandInterpretation.limit R).input tagged slot) ih
    obtain ⟨common, second, tagMove, same⟩ := C.equal_bounded (bounded op)
      (R.inputSort op) (R.inputCube op) values (R.input tagged.1 tagged.2) (fun slot => (evidence slot).2)
    let row := R.advance tagMove tagged.2
    refine ⟨common, S.trans first second, R.output common row, ?_, ?_⟩
    · refine Eval.call (records := DemandInterpretation.stage R common)
        (env := env.map (C.advance (S.trans first second))) arguments row ?_
      intro slot
      have moved := (evidence slot).1.map (DemandInterpretation.advance (R := R) second)
      rw [env_move_move env first second] at moved
      change atStage common (env.map (C.advance (S.trans first second))) (arguments slot) (R.input common row slot)
      rw [show R.input common row slot = C.move tagMove (R.input tagged.1 tagged.2 slot) from R.input_move _ _ _,
        ← same slot]
      exact moved
    · change ((C.inclusion common).component (R.outputSort op)).apply (R.output common row) =
        ((C.inclusion tagged.1).component (R.outputSort op)).apply (R.output tagged.1 tagged.2)
      rw [show R.output common row = C.move tagMove (R.output tagged.1 tagged.2) from R.output_move _ _]
      exact C.include_move tagMove (R.output tagged.1 tagged.2)

end DemandTerm

/-- Local rules for a ledger of instantiated demands. Argument and structural
    subterm demands are recorded in the same stage's ledger. A witnessed call
    request can be serviced at a later stage. -/
structure DemandLedger (scope : DemandScope.{u,v,t} J) where
  demand : ∀ a {i d}, scope.Env (C.stage a) → DemandTerm R scope i d → Prop
  transport : ∀ {a b i d} (step : S.reaches a b) {env : scope.Env (C.stage a)} {term : DemandTerm R scope i d},
    demand a env term → demand b (env.map (C.advance step)) term
  restricts : ∀ {a i d e} {sub : CubeSub d e} {env : scope.Env (C.stage a)} {term : DemandTerm R scope i d},
    demand a env (.restrict sub term) → demand a env term
  projects : ∀ {a i k d} {arrow : J.Hom i k} {env : scope.Env (C.stage a)} {term : DemandTerm R scope i d},
    demand a env (.project arrow term) → demand a env term
  arguments : ∀ {a op} {env : scope.Env (C.stage a)}
    {terms : ∀ slot, DemandTerm R scope (R.inputSort op slot) (R.inputCube op slot)},
    demand a env (.call op terms) → ∀ slot, demand a env (terms slot)
  assigns : ∀ {a op} {env : scope.Env (C.stage a)}
    {terms : ∀ slot, DemandTerm R scope (R.inputSort op slot) (R.inputCube op slot)},
    demand a env (.call op terms) →
    ∀ values : ∀ slot, ((C.stage a).carrier (R.inputSort op slot)).At (R.inputCube op slot),
      (∀ slot, DemandTerm.atStage a env (terms slot) (values slot)) →
      ∃ b, ∃ step : S.reaches a b, ∃ row : R.Row b op,
        ∀ slot, R.input b row slot = C.move step (values slot)

namespace DemandLedger

variable {R} {scope : DemandScope.{u,v,t} J} (ledger : DemandLedger R scope)

theorem discharge (bounded : ∀ op, S.HasCommonBound (R.Slot op)) {i d}
    (term : DemandTerm R scope i d) :
    ∀ {a} {env : scope.Env (C.stage a)}, ledger.demand a env term → DemandTerm.Eventual env term := by
  induction term with
  | var name =>
    intro a env recorded
    refine ⟨a, S.refl a, (env.map (C.advance (S.refl a))) name, ?_⟩
    exact .var name
  | restrict sub child ih =>
    intro a env recorded
    obtain ⟨b, step, value, evaluation⟩ := ih (ledger.restricts recorded)
    exact ⟨b, step, _, .restrict sub evaluation⟩
  | project arrow child ih =>
    intro a env recorded
    obtain ⟨b, step, value, evaluation⟩ := ih (ledger.projects recorded)
    exact ⟨b, step, _, .project arrow evaluation⟩
  | call op terms ih =>
    intro a env recorded
    have each := fun slot => ih slot (ledger.arguments recorded slot)
    obtain ⟨b, first, values, inputs⟩ :=
      DemandTerm.gather (bounded op) env (R.inputSort op) (R.inputCube op) terms each
    obtain ⟨c, next, row, exactInputs⟩ := ledger.assigns (ledger.transport first recorded) values inputs
    refine ⟨c, S.trans first next, R.output c row, ?_⟩
    refine DemandTerm.Eval.call (records := DemandInterpretation.stage R c)
      (env := env.map (C.advance (S.trans first next))) terms row ?_
    intro slot
    have moved := (inputs slot).map (DemandInterpretation.advance (R := R) next)
    rw [DemandTerm.env_move_move env first next] at moved
    change DemandTerm.atStage c (env.map (C.advance (S.trans first next))) (terms slot) (R.input c row slot)
    rw [exactInputs slot]
    exact moved

theorem discharge_in_colimit (bounded : ∀ op, S.HasCommonBound (R.Slot op)) {a i d}
    {env : scope.Env (C.stage a)} {term : DemandTerm R scope i d} (recorded : ledger.demand a env term) :
    ∃ value, DemandTerm.Eval (DemandInterpretation.limit R) (env.map (C.inclusion a)) term value :=
  DemandTerm.eventual_evaluates (ledger.discharge bounded term recorded)

end DemandLedger

inductive DemandTest (scope : DemandScope.{u,v,t} J) where
  | defined {i d} (term : DemandTerm R scope i d)
  | equal {i d} (left right : DemandTerm R scope i d)

namespace DemandTest

variable {R} {scope : DemandScope.{u,v,t} J} {X : Diagram.{u,v,x} J}

def Holds (records : DemandInterpretation R X) (env : scope.Env X) (test : DemandTest R scope) : Prop :=
  match test with
  | .defined term => ∃ value, DemandTerm.Eval records env term value
  | .equal left right => ∃ value, DemandTerm.Eval records env left value ∧ DemandTerm.Eval records env right value

theorem holds_map {Y : Diagram.{u,v,y} J} {source : DemandInterpretation R X}
    {target : DemandInterpretation R Y} {f : DiagramMap X Y} (maps : DemandInterpretation.Map source target f)
    {env : scope.Env X} {test : DemandTest R scope} (holds : test.Holds source env) :
    test.Holds target (env.map f) := by
  cases test with
  | defined term =>
    obtain ⟨_, witness⟩ := holds
    exact ⟨_, witness.map maps⟩
  | equal left right =>
    obtain ⟨_, first, second⟩ := holds
    exact ⟨_, first.map maps, second.map maps⟩

def Eventual {a : S.Stage} (env : scope.Env (C.stage a)) (test : DemandTest R scope) : Prop :=
  ∃ b, ∃ step : S.reaches a b, test.Holds (DemandInterpretation.stage R b) (env.map (C.advance step))

theorem eventual_holds {a : S.Stage} {env : scope.Env (C.stage a)} {test : DemandTest R scope}
    (eventual : test.Eventual env) : test.Holds (DemandInterpretation.limit R) (env.map (C.inclusion a)) := by
  obtain ⟨b, step, holds⟩ := eventual
  have transported := holds_map (DemandInterpretation.inclusion (R := R) b) holds
  rw [show (env.map (C.advance step)).map (C.inclusion b) = env.map (C.inclusion a) from
    funext fun name => C.include_move step (env name)] at transported
  exact transported

/-- The colimit interpretation of a positive test is detected by an actual stage. -/
theorem lift_colimit_holds (bounded : ∀ op, S.HasCommonBound (R.Slot op))
    {a : S.Stage} (env : scope.Env (C.stage a)) {test : DemandTest R scope}
    (holds : test.Holds (DemandInterpretation.limit R) (env.map (C.inclusion a))) :
    test.Eventual env := by
  cases test with
  | defined term =>
    obtain ⟨_, evaluation⟩ := holds
    obtain ⟨b, step, value, localEval, _⟩ := DemandTerm.lift_colimit_eval bounded env evaluation
    exact ⟨b, step, value, localEval⟩
  | equal left right =>
    obtain ⟨_, firstEval, lastEval⟩ := holds
    obtain ⟨b, first, firstValue, firstWitness, firstImage⟩ :=
      DemandTerm.lift_colimit_eval bounded env firstEval
    obtain ⟨c, second, lastValue, lastWitness, lastImage⟩ :=
      DemandTerm.lift_colimit_eval bounded env lastEval
    obtain ⟨common, leftStep, rightStep, same⟩ := (C.include_equal_iff firstValue lastValue).1
      (firstImage.trans lastImage.symm)
    have firstMoved := firstWitness.map (DemandInterpretation.advance (R := R) leftStep)
    have lastMoved := lastWitness.map (DemandInterpretation.advance (R := R) rightStep)
    rw [DemandTerm.env_move_move env first leftStep] at firstMoved
    rw [DemandTerm.env_move_move env second rightStep] at lastMoved
    refine ⟨common, S.trans first leftStep, C.move leftStep firstValue, firstMoved, ?_⟩
    rw [same]
    exact lastMoved

theorem gather {Index : Type h} (bounded : S.HasCommonBound Index) {a : S.Stage}
    (env : scope.Env (C.stage a)) (tests : Index → DemandTest R scope)
    (each : ∀ part, (tests part).Eventual env) :
    ∃ b, ∃ step : S.reaches a b,
      ∀ part, (tests part).Holds (DemandInterpretation.stage R b) (env.map (C.advance step)) := by
  let witnessStage : Index → S.Stage := fun part => Classical.choose (each part)
  obtain ⟨gathered, after⟩ := bounded witnessStage
  obtain ⟨common, afterOrigin, afterGathered⟩ := S.upper a gathered
  refine ⟨common, afterOrigin, ?_⟩
  intro part
  obtain ⟨first, holds⟩ := Classical.choose_spec (each part)
  let onward := S.trans (after part) afterGathered
  have transported := holds_map (DemandInterpretation.advance (R := R) onward) holds
  rw [DemandTerm.env_move_move env first onward] at transported
  exact transported

end DemandTest

/-- A recorded equality demands both sides. Once both are witnessed, its
    stage rule identifies the two values at some later stage. -/
structure EqualityDemandLedger (scope : DemandScope.{u,v,t} J) extends DemandLedger R scope where
  equation : ∀ a {i d}, scope.Env (C.stage a) → DemandTerm R scope i d → DemandTerm R scope i d → Prop
  equation_transport : ∀ {a b i d} (step : S.reaches a b)
    {env : scope.Env (C.stage a)} {left right : DemandTerm R scope i d},
    equation a env left right → equation b (env.map (C.advance step)) left right
  equation_arguments : ∀ {a i d} {env : scope.Env (C.stage a)} {left right : DemandTerm R scope i d},
    equation a env left right → demand a env left ∧ demand a env right
  equation_settles : ∀ {a i d} {env : scope.Env (C.stage a)} {left right : DemandTerm R scope i d}
    {first last : ((C.stage a).carrier i).At d},
    equation a env left right →
    DemandTerm.atStage a env left first → DemandTerm.atStage a env right last →
    ∃ b, ∃ step : S.reaches a b, C.move step first = C.move step last

namespace EqualityDemandLedger

variable {R} {scope : DemandScope.{u,v,t} J} (ledger : EqualityDemandLedger R scope)

def recorded (a : S.Stage) (env : scope.Env (C.stage a)) (test : DemandTest R scope) : Prop :=
  match test with
  | .defined term => ledger.demand a env term
  | .equal left right => ledger.equation a env left right

theorem discharge_test (bounded : ∀ op, S.HasCommonBound (R.Slot op)) {a}
    {env : scope.Env (C.stage a)} {test : DemandTest R scope} (recorded : ledger.recorded a env test) :
    test.Eventual env := by
  cases test with
  | defined term => exact ledger.toDemandLedger.discharge bounded term recorded
  | equal left right =>
    have equations := ledger.equation_arguments recorded
    obtain ⟨b, first, leftValue, leftEval⟩ := ledger.toDemandLedger.discharge bounded left equations.1
    obtain ⟨c, second, rightValue, rightEval⟩ := ledger.toDemandLedger.discharge bounded right equations.2
    obtain ⟨common, leftMove, rightMove⟩ := S.upper b c
    let after := S.trans first leftMove
    have leftAtCommon :
        DemandTerm.atStage common (env.map (C.advance after)) left (C.move leftMove leftValue) := by
      have evaluation := leftEval.map (DemandInterpretation.advance (R := R) leftMove)
      rw [DemandTerm.env_move_move env first leftMove] at evaluation
      exact evaluation
    have rightAtCommon :
        DemandTerm.atStage common (env.map (C.advance after)) right (C.move rightMove rightValue) := by
      have evaluation := rightEval.map (DemandInterpretation.advance (R := R) rightMove)
      rw [DemandTerm.env_move_move env second rightMove] at evaluation
      exact evaluation
    obtain ⟨later, next, equal⟩ :=
      ledger.equation_settles (ledger.equation_transport after recorded) leftAtCommon rightAtCommon
    have leftFinal := leftAtCommon.map (DemandInterpretation.advance (R := R) next)
    have rightFinal := rightAtCommon.map (DemandInterpretation.advance (R := R) next)
    rw [DemandTerm.env_move_move env after next] at leftFinal rightFinal
    refine ⟨later, S.trans after next, C.move next (C.move leftMove leftValue), leftFinal, ?_⟩
    rw [equal]
    exact rightFinal

theorem discharge_test_in_colimit (bounded : ∀ op, S.HasCommonBound (R.Slot op)) {a}
    {env : scope.Env (C.stage a)} {test : DemandTest R scope} (recorded : ledger.recorded a env test) :
    test.Holds (DemandInterpretation.limit R) (env.map (C.inclusion a)) :=
  DemandTest.eventual_holds (ledger.discharge_test bounded recorded)

end EqualityDemandLedger

namespace SupportBoundRowChain

def scopeOf (op : R.Operation) : DemandScope J where
  Variable := R.Slot op
  sort := R.inputSort op
  cube := R.inputCube op

def rowEnv {a op} (row : R.Row a op) : (R.scopeOf op).Env (C.stage a) := R.input a row

/-- A colimit row with exactly the given input record. -/
def Realized {op} (env : (R.scopeOf op).Env C.colimit) : Prop :=
  ∃ a, ∃ row : R.Row a op, (R.rowEnv row).map (C.inclusion a) = env

end SupportBoundRowChain

/-- Reverse rules record domain obligations on assigned rows. Forward rules
    service input records with all tests witnessed at the current stage. -/
structure DemandDomains where
  TestIndex : R.Operation → Type h
  test : ∀ op, TestIndex op → DemandTest R (R.scopeOf op)
  ledger : ∀ op, EqualityDemandLedger R (R.scopeOf op)
  reverse : ∀ a op (row : R.Row a op) check,
    (ledger op).recorded a (R.rowEnv row) (test op check)
  forward : ∀ {a op} (env : (R.scopeOf op).Env (C.stage a)),
    (∀ check, (test op check).Holds (DemandInterpretation.stage R a) env) →
    ∃ b, ∃ step : S.reaches a b, ∃ row : R.Row b op, R.rowEnv row = env.map (C.advance step)

namespace DemandDomains

variable {R} (rules : DemandDomains.{u,v,w,z,o,s,r,h} R)

theorem tests_of_realized (bounded : ∀ op, S.HasCommonBound (R.Slot op))
    {op} {env : (R.scopeOf op).Env C.colimit} (realized : R.Realized env) :
    ∀ check, (rules.test op check).Holds (DemandInterpretation.limit R) env := by
  obtain ⟨a, row, same⟩ := realized
  intro check
  rw [← same]
  exact (rules.ledger op).discharge_test_in_colimit bounded (rules.reverse a op row check)

theorem realized_of_eventual_tests {a op} (bounded : S.HasCommonBound (rules.TestIndex op))
    (env : (R.scopeOf op).Env (C.stage a))
    (eventual : ∀ check, (rules.test op check).Eventual env) :
    R.Realized (env.map (C.inclusion a)) := by
  obtain ⟨b, first, holds⟩ := DemandTest.gather bounded env (rules.test op) eventual
  obtain ⟨c, next, row, rowEq⟩ := rules.forward (env.map (C.advance first)) holds
  refine ⟨c, row, ?_⟩
  rw [rowEq, DemandTerm.env_move_move env first next]
  exact funext fun slot => C.include_move (S.trans first next) (env slot)

/-- On any actual colimit input, the assigned rows have exactly the
    prescribed positive domain interpreted in the colimit. -/
theorem exact_domains (argumentsBound : ∀ op, S.HasCommonBound (R.Slot op))
    (testsBound : ∀ op, S.HasCommonBound (rules.TestIndex op))
    {op} (env : (R.scopeOf op).Env C.colimit) :
    R.Realized env ↔ ∀ check, (rules.test op check).Holds (DemandInterpretation.limit R) env := by
  constructor
  · exact rules.tests_of_realized argumentsBound
  · intro testsHold
    obtain ⟨a, originals, represents⟩ := C.lift_bounded (argumentsBound op) (R.inputSort op) (R.inputCube op) env
    have reproduced : (DemandScope.Env.map (scope := R.scopeOf op) (C.inclusion a) originals) = env :=
      funext represents
    rw [← reproduced] at testsHold ⊢
    exact rules.realized_of_eventual_tests (testsBound op) originals
      (fun check => DemandTest.lift_colimit_holds (scope := R.scopeOf op) (a := a)
        argumentsBound originals (test := rules.test op check) (testsHold check))

end DemandDomains

/-- Compatible target maps on all stages, preserving their assigned rows. -/
structure RowCocone {Y : Diagram.{u,v,y} J} (target : DemandInterpretation R Y) where
  cone : C.Cocone Y
  onRows : ∀ a, DemandInterpretation.Map (DemandInterpretation.stage R a) target (cone.maps a)

namespace RowCocone

variable {R} {Y : Diagram.{u,v,y} J} {target : DemandInterpretation R Y} (maps : RowCocone R target)

def factorRows : DemandInterpretation.Map (DemandInterpretation.limit R) target maps.cone.factor where
  row tagged := (maps.onRows tagged.1).row tagged.2
  input tagged slot := by
    rw [show (DemandInterpretation.limit R).input tagged slot =
      ((C.inclusion tagged.1).component _).apply (R.input tagged.1 tagged.2 slot) from rfl,
      maps.cone.factor_include]
    exact (maps.onRows tagged.1).input tagged.2 slot
  output tagged := by
    rw [show (DemandInterpretation.limit R).output tagged =
      ((C.inclusion tagged.1).component _).apply (R.output tagged.1 tagged.2) from rfl,
      maps.cone.factor_include]
    exact (maps.onRows tagged.1).output tagged.2

theorem factor_preserves_test {scope : DemandScope.{u,v,t} J}
    {env : scope.Env C.colimit} {test : DemandTest R scope}
    (valid : test.Holds (DemandInterpretation.limit R) env) :
    test.Holds target (env.map maps.cone.factor) :=
  DemandTest.holds_map maps.factorRows valid

theorem factor_unique (f : DiagramMap C.colimit Y)
    (onStages : ∀ a i d (value : ((C.stage a).carrier i).At d),
      (f.component i).apply (((C.inclusion a).component i).apply value) =
        ((maps.cone.maps a).component i).apply value) :
    f = maps.cone.factor :=
  maps.cone.factor_unique f onStages

end RowCocone
end NatCubical.Glue.Sections.PrincipalMatching
