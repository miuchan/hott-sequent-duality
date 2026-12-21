import CubicalPrincipalMatchingAttachment

namespace NatCubical.Glue.Sections.PrincipalMatching

open BoundSides (CubeSub)

universe u v w z o s r x y q h k m

variable {S : DirectedStages.{z}} {J : SortCategory.{u,v}} {C : DiagramChain.{u,v,w,z} S J}
variable (R : SupportBoundRowChain.{u,v,w,z,o,s,r} C)

/-- A ledger stores instantiated tests in the actual carrier of its stage. -/
structure DemandBook (X : Diagram.{u,v,x} J) where
  records : ∀ {scope : DemandScope.{u,v,s} J}, scope.Env X → DemandTest R scope → Prop

namespace DemandBook

variable {R} {X : Diagram.{u,v,x} J} {Y : Diagram.{u,v,y} J}

def push (book : DemandBook R X) (map : DiagramMap X Y) : DemandBook R Y where
  records env test := ∃ original, book.records original test ∧ original.map map = env

theorem records_push (book : DemandBook R X) (map : DiagramMap X Y)
    {scope : DemandScope.{u,v,s} J} {env : scope.Env X} {test : DemandTest R scope}
    (recorded : book.records env test) : (book.push map).records (env.map map) test :=
  ⟨env, recorded, rfl⟩

def join (first second : DemandBook R X) : DemandBook R X where
  records env test := first.records env test ∨ second.records env test

/-- Close the stored tests under the immediate subterm obligations of each test. -/
inductive Closure (book : DemandBook R X) :
    ∀ {scope : DemandScope.{u,v,s} J}, scope.Env X → DemandTest R scope → Prop where
  | seed {scope env test} : book.records (scope := scope) env test → Closure book env test
  | left {scope env i d} {first last : DemandTerm R scope i d} :
      Closure book env (.equal first last) → Closure book env (.defined first)
  | right {scope env i d} {first last : DemandTerm R scope i d} :
      Closure book env (.equal first last) → Closure book env (.defined last)
  | restrict {scope env i d e} {sub : CubeSub d e} {term : DemandTerm R scope i d} :
      Closure book env (.defined (.restrict sub term)) → Closure book env (.defined term)
  | project {scope env i j d} {arrow : J.Hom i j} {term : DemandTerm R scope i d} :
      Closure book env (.defined (.project arrow term)) → Closure book env (.defined term)
  | argument {scope env op}
      {terms : ∀ slot, DemandTerm R scope (R.inputSort op slot) (R.inputCube op slot)} :
      Closure book env (.defined (.call op terms)) → ∀ slot, Closure book env (.defined (terms slot))

def close (book : DemandBook R X) : DemandBook R X where
  records env test := Closure book env test

theorem closure_lifts (first second : DemandBook R X)
    (keeps : ∀ {scope : DemandScope.{u,v,s} J} {env : scope.Env X} {test : DemandTest R scope},
      first.records env test → second.records env test)
    {scope : DemandScope.{u,v,s} J} {env : scope.Env X} {test : DemandTest R scope}
    (recorded : first.close.records env test) : second.close.records env test := by
  induction recorded with
  | seed premise => exact .seed (keeps premise)
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | restrict _ ih => exact .restrict ih
  | project _ ih => exact .project ih
  | argument _ slot ih => exact .argument ih slot

private def SubtermsWitnessed (target : DemandInterpretation R X)
    {scope : DemandScope.{u,v,s} J} (env : scope.Env X) :
    ∀ {i d}, DemandTerm R scope i d → Prop
  | _, _, .var _ => True
  | _, _, .restrict _ term => ∃ value, DemandTerm.Eval target env term value
  | _, _, .project _ term => ∃ value, DemandTerm.Eval target env term value
  | _, _, .call _ terms => ∀ slot, ∃ value, DemandTerm.Eval target env (terms slot) value

private theorem subterms_of_evaluation {target : DemandInterpretation R X}
    {scope : DemandScope.{u,v,s} J} {env : scope.Env X} {i d}
    {term : DemandTerm R scope i d} {value : (X.carrier i).At d}
    (evaluation : DemandTerm.Eval target env term value) : SubtermsWitnessed target env term := by
  cases evaluation with
  | var _ => exact True.intro
  | restrict _ witness => exact ⟨_, witness⟩
  | project _ witness => exact ⟨_, witness⟩
  | call _ row witnesses => exact fun slot => ⟨target.input row slot, witnesses slot⟩

theorem close_sound (book : DemandBook R X) (target : DemandInterpretation R X)
    (sound : ∀ {scope : DemandScope.{u,v,s} J} {env : scope.Env X} {test : DemandTest R scope},
      book.records env test → test.Holds target env)
    {scope : DemandScope.{u,v,s} J} {env : scope.Env X} {test : DemandTest R scope}
    (recorded : book.close.records env test) : test.Holds target env := by
  induction recorded with
  | seed premise => exact sound premise
  | left _ ih =>
    obtain ⟨value, first, _⟩ := ih
    exact ⟨value, first⟩
  | right _ ih =>
    obtain ⟨value, _, last⟩ := ih
    exact ⟨value, last⟩
  | restrict _ ih =>
    obtain ⟨_, evaluation⟩ := ih
    exact subterms_of_evaluation evaluation
  | project _ ih =>
    obtain ⟨_, evaluation⟩ := ih
    exact subterms_of_evaluation evaluation
  | argument _ slot ih =>
    obtain ⟨_, evaluation⟩ := ih
    exact subterms_of_evaluation evaluation slot

theorem closure_push (book : DemandBook R X) (map : DiagramMap X Y)
    {scope : DemandScope.{u,v,s} J} {env : scope.Env X} {test : DemandTest R scope}
    (recorded : book.close.records env test) : (book.push map).close.records (env.map map) test := by
  induction recorded with
  | seed premise => exact .seed (book.records_push map premise)
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | restrict _ ih => exact .restrict ih
  | project _ ih => exact .project ih
  | argument _ slot ih => exact .argument ih slot

theorem close_sound_over (book : DemandBook R X) (map : DiagramMap X Y)
    (target : DemandInterpretation R Y)
    (sound : ∀ {scope : DemandScope.{u,v,s} J} {env : scope.Env X} {test : DemandTest R scope},
      book.records env test → test.Holds target (env.map map))
    {scope : DemandScope.{u,v,s} J} {env : scope.Env X} {test : DemandTest R scope}
    (recorded : book.close.records env test) : test.Holds target (env.map map) := by
  apply (book.push map).close_sound target _ (book.closure_push map recorded)
  intro scope lifted claim seed
  obtain ⟨original, premise, image⟩ := seed
  rw [← image]
  exact sound premise

end DemandBook

/-- Domain test syntax, independent of how its calls are serviced. -/
structure ReverseTemplates where
  Index : R.Operation → Type h
  test : ∀ op, Index op → DemandTest R (R.scopeOf op)

namespace DemandBook

variable {R} {X : Diagram.{u,v,x} J} {Y : Diagram.{u,v,y} J}

inductive ReverseSeed (templates : ReverseTemplates R) (rows : DemandInterpretation R Y) :
    ∀ {scope : DemandScope.{u,v,s} J}, scope.Env Y → DemandTest R scope → Prop where
  | onRow {op} (row : rows.Row op) (check : templates.Index op) :
      ReverseSeed templates rows (scope := R.scopeOf op) (fun slot => rows.input row slot) (templates.test op check)

def reverse (templates : ReverseTemplates R) (rows : DemandInterpretation R Y) : DemandBook R Y where
  records env test := ReverseSeed templates rows env test

/-- Carry old obligations across the quotient, add every new reverse-domain
    test, and close the resulting book under syntactic decomposition. -/
def successor (prior : DemandBook R X) (map : DiagramMap X Y)
    (templates : ReverseTemplates R) (rows : DemandInterpretation R Y) : DemandBook R Y :=
  ((prior.push map).join (reverse templates rows)).close

variable (prior : DemandBook R X) (map : DiagramMap X Y)
  (templates : ReverseTemplates R) (rows : DemandInterpretation R Y)

theorem successor_retains {scope : DemandScope.{u,v,s} J} {env : scope.Env X} {test : DemandTest R scope}
    (recorded : prior.records env test) :
    (prior.successor map templates rows).records (env.map map) test :=
  .seed (Or.inl (prior.records_push map recorded))

theorem successor_reverse {op} (row : rows.Row op) (check : templates.Index op) :
    (prior.successor map templates rows).records (scope := R.scopeOf op)
      (fun slot => rows.input row slot) (templates.test op check) :=
  .seed (Or.inr (.onRow row check))

theorem successor_arguments {scope : DemandScope.{u,v,s} J} {env : scope.Env Y} {op}
    {terms : ∀ slot, DemandTerm R scope (R.inputSort op slot) (R.inputCube op slot)}
    (recorded : (prior.successor map templates rows).records env (.defined (.call op terms))) :
    ∀ slot, (prior.successor map templates rows).records env (.defined (terms slot)) :=
  fun slot => .argument recorded slot

theorem successor_equality_arguments {scope : DemandScope.{u,v,s} J} {env : scope.Env Y} {i d}
    {left right : DemandTerm R scope i d}
    (recorded : (prior.successor map templates rows).records env (.equal left right)) :
    (prior.successor map templates rows).records env (.defined left) ∧
      (prior.successor map templates rows).records env (.defined right) :=
  ⟨.left recorded, .right recorded⟩

/-- The new book is sound in any target that receives the old obligations
    and whose images of the assigned rows satisfy their domain tests. -/
theorem successor_sound_over {Z : Diagram.{u,v,k} J} (toTarget : DiagramMap Y Z)
    (target : DemandInterpretation R Z) (mappedRows : DemandInterpretation.Map rows target toTarget)
    (oldSound : ∀ {scope : DemandScope.{u,v,s} J} {env : scope.Env X} {test : DemandTest R scope},
      prior.records env test → test.Holds target ((env.map map).map toTarget))
    (reverseSound : ∀ {op} (row : target.Row op) check,
      (templates.test op check).Holds target (fun slot => target.input row slot))
    {scope : DemandScope.{u,v,s} J} {env : scope.Env Y} {test : DemandTest R scope}
    (recorded : (prior.successor map templates rows).records env test) :
    test.Holds target (env.map toTarget) := by
  apply ((prior.push map).join (reverse templates rows)).close_sound_over toTarget target _ recorded
  intro scope env test seed
  rcases seed with carried | generated
  · obtain ⟨original, premise, image⟩ := carried
    rw [← image]
    exact oldSound premise
  · cases generated with
    | @onRow op row check =>
      have same : (DemandScope.Env.map (scope := R.scopeOf op) toTarget (fun slot => rows.input row slot)) =
          (fun slot => target.input (mappedRows.row row) slot) :=
        funext fun slot => (mappedRows.input row slot).symm
      rw [same]
      exact reverseSound (mappedRows.row row) check

end DemandBook

/-- The interpreted inputs of one concrete attachment step. -/
structure LedgerStep (X : Diagram.{u,v,x} J) where
  prior : DemandBook R X
  records : DemandInterpretation.{u,v,w,z,o,s,r,x,q} R X
  templates : ReverseTemplates.{u,v,w,z,o,s,r,h} R

namespace LedgerStep

variable {R} {X : Diagram.{u,v,x} J} (step : LedgerStep R X)

def oldRows : ApplicationRows X where
  Operation := R.Operation
  Slot := R.Slot
  Row := step.records.Row
  inputSort := R.inputSort
  inputCube := R.inputCube
  outputSort := R.outputSort
  outputCube := R.outputCube
  input := step.records.input
  output := step.records.output

/-- Ordinary eligibility and an evaluated demand each suffice for attachment. -/
def ready : StageAttachment.Ready step.oldRows :=
  fun op values =>
    (∀ check, (step.templates.test op check).Holds step.records values) ∨
    ∃ (scope : DemandScope.{u,v,s} J) (env : scope.Env X)
      (terms : ∀ slot : R.Slot op, DemandTerm R scope (R.inputSort op slot) (R.inputCube op slot)),
      step.prior.records env (.defined (.call op terms)) ∧
        ∀ slot, DemandTerm.Eval step.records env (terms slot) (values slot)

/-- The pending equations whose endpoints already evaluate supply actual
    seeds for the generated congruence. -/
def ledgerEquations : Equations (StageAttachment.diagram step.oldRows step.ready) :=
  fun i d first last =>
    ∃ (scope : DemandScope.{u,v,s} J) (env : scope.Env X)
      (left right : DemandTerm R scope i d) (leftValue rightValue : (X.carrier i).At d),
      step.prior.records env (.equal left right) ∧
      DemandTerm.Eval step.records env left leftValue ∧
      DemandTerm.Eval step.records env right rightValue ∧
      ((StageAttachment.includeOld step.oldRows step.ready).component i).apply leftValue = first ∧
      ((StageAttachment.includeOld step.oldRows step.ready).component i).apply rightValue = last

variable (charts : Equations (StageAttachment.diagram step.oldRows step.ready))

def seeds : Equations (StageAttachment.diagram step.oldRows step.ready) :=
  fun i d left right => charts i d left right ∨ step.ledgerEquations i d left right

def next : Diagram J := StageAttachment.next step.oldRows step.ready (step.seeds charts)

def transition : DiagramMap X (step.next charts) :=
  StageAttachment.transition step.oldRows step.ready (step.seeds charts)

def afterRows : ApplicationRows (step.next charts) :=
  StageAttachment.nextRows step.oldRows step.ready (step.seeds charts)

def afterInterpretation : DemandInterpretation R (step.next charts) where
  Row := (step.afterRows charts).Row
  input := (step.afterRows charts).input
  output := (step.afterRows charts).output

def interpretationMap : DemandInterpretation.Map step.records
    (step.afterInterpretation charts) (step.transition charts) where
  row record := StageAttachment.transportRow step.oldRows step.ready (step.seeds charts) record
  input record slot := StageAttachment.transported_input step.oldRows step.ready (step.seeds charts) record slot
  output record := StageAttachment.transported_output step.oldRows step.ready (step.seeds charts) record

def afterBook : DemandBook R (step.next charts) :=
  step.prior.successor (step.transition charts) step.templates (step.afterInterpretation charts)

theorem retains {scope : DemandScope.{u,v,s} J} {env : scope.Env X} {test : DemandTest R scope}
    (recorded : step.prior.records env test) :
    (step.afterBook charts).records (env.map (step.transition charts)) test :=
  step.prior.successor_retains _ _ _ recorded

theorem reverse_obligation {op} (row : (step.afterInterpretation charts).Row op) (check : step.templates.Index op) :
    (step.afterBook charts).records (scope := R.scopeOf op)
      (fun slot => (step.afterInterpretation charts).input row slot) (step.templates.test op check) :=
  step.prior.successor_reverse _ _ _ row check

theorem settles_equation {scope : DemandScope.{u,v,s} J} {env : scope.Env X} {i d}
    {left right : DemandTerm R scope i d} {first last : (X.carrier i).At d}
    (recorded : step.prior.records env (.equal left right))
    (fromLeft : DemandTerm.Eval step.records env left first) (fromRight : DemandTerm.Eval step.records env right last) :
    ((step.transition charts).component i).apply first = ((step.transition charts).component i).apply last :=
  StageAttachment.stage_equation step.oldRows step.ready (step.seeds charts)
    (Or.inr ⟨scope, env, left, right, first, last, recorded, fromLeft, fromRight, rfl, rfl⟩)

theorem services_recorded {scope : DemandScope.{u,v,s} J} {env : scope.Env X} {op}
    {terms : ∀ slot, DemandTerm R scope (R.inputSort op slot) (R.inputCube op slot)}
    (recorded : step.prior.records env (.defined (.call op terms)))
    (values : ∀ slot, (X.carrier (R.inputSort op slot)).At (R.inputCube op slot))
    (witnesses : ∀ slot, DemandTerm.Eval step.records env (terms slot) (values slot)) :
    ∃ row : (step.afterInterpretation charts).Row op,
      ∀ slot, (step.afterInterpretation charts).input row slot =
        ((step.transition charts).component (R.inputSort op slot)).apply (values slot) := by
  obtain ⟨row, same, _⟩ := StageAttachment.services step.oldRows step.ready (step.seeds charts) op values
    (Or.inr ⟨scope, env, terms, recorded, witnesses⟩)
  exact ⟨row, same⟩

theorem services_eligible {op} (values : (R.scopeOf op).Env X)
    (holds : ∀ check, (step.templates.test op check).Holds step.records values) :
    ∃ row : (step.afterInterpretation charts).Row op,
      ∀ slot, (step.afterInterpretation charts).input row slot =
        ((step.transition charts).component (R.inputSort op slot)).apply (values slot) := by
  obtain ⟨row, same, _⟩ := StageAttachment.services step.oldRows step.ready (step.seeds charts) op values (Or.inl holds)
  exact ⟨row, same⟩

/-- This successor is another interpreted stage with the same external syntax. -/
def successor : LedgerStep R (step.next charts) where
  prior := step.afterBook charts
  records := step.afterInterpretation charts
  templates := step.templates

end LedgerStep

namespace LedgerIteration

variable {S : DirectedStages.{m}} {J : SortCategory.{m,m}}
    {C : DiagramChain.{m,m,m,m} S J} (R : SupportBoundRowChain.{m,m,m,m,m,m,m} C)

/-- The common ambient universe contains both old and newly indexed values. -/
structure State where
  carrier : Diagram.{m,m,m} J
  live : LedgerStep.{m,m,m,m,m,m,m,m,m,m} R carrier

variable {R}

abbrev Charts :=
  ∀ stage : State R, Equations (StageAttachment.diagram stage.live.oldRows stage.live.ready)

def nextState (select : Charts (R := R)) (current : State R) : State R where
  carrier := current.live.next (select current)
  live := current.live.successor (select current)

def atStage (select : Charts (R := R)) (initial : State R) : Nat → State R
  | 0 => initial
  | n + 1 => nextState select (atStage select initial n)

def sequence (select : Charts (R := R)) (initial : State R) : SuccessorSequence.{m,m,m} J where
  stage n := (atStage select initial n).carrier
  next n := (atStage select initial n).live.transition (select (atStage select initial n))

theorem retained_at_successor (select : Charts (R := R)) (initial : State R) {n}
    {scope : DemandScope.{m,m,m} J} {env : scope.Env ((sequence select initial).stage n)}
    {test : DemandTest R scope}
    (recorded : (atStage select initial n).live.prior.records env test) :
    (atStage select initial (n + 1)).live.prior.records
      (env.map ((sequence select initial).next n)) test :=
  (atStage select initial n).live.retains (select _) recorded

theorem reverse_at_successor (select : Charts (R := R)) (initial : State R) {n op}
    (row : (atStage select initial (n + 1)).live.records.Row op)
    (check : (atStage select initial (n + 1)).live.templates.Index op) :
    (atStage select initial (n + 1)).live.prior.records (scope := R.scopeOf op)
      (fun slot => (atStage select initial (n + 1)).live.records.input row slot)
      ((atStage select initial (n + 1)).live.templates.test op check) :=
  (atStage select initial n).live.reverse_obligation (select _) row check

theorem settles_at_successor (select : Charts (R := R)) (initial : State R) {n}
    {scope : DemandScope.{m,m,m} J} {env : scope.Env ((sequence select initial).stage n)} {i d}
    {left right : DemandTerm R scope i d} {first last : (((sequence select initial).stage n).carrier i).At d}
    (recorded : (atStage select initial n).live.prior.records env (.equal left right))
    (fromLeft : DemandTerm.Eval (atStage select initial n).live.records env left first)
    (fromRight : DemandTerm.Eval (atStage select initial n).live.records env right last) :
    (((sequence select initial).next n).component i).apply first =
      (((sequence select initial).next n).component i).apply last :=
  (atStage select initial n).live.settles_equation (select _) recorded fromLeft fromRight

theorem services_at_successor (select : Charts (R := R)) (initial : State R) {n op}
    {scope : DemandScope.{m,m,m} J} {env : scope.Env ((sequence select initial).stage n)}
    {terms : ∀ slot, DemandTerm R scope (R.inputSort op slot) (R.inputCube op slot)}
    (recorded : (atStage select initial n).live.prior.records env (.defined (.call op terms)))
    (values : ∀ slot, (((sequence select initial).stage n).carrier (R.inputSort op slot)).At (R.inputCube op slot))
    (witnesses : ∀ slot, DemandTerm.Eval (atStage select initial n).live.records env (terms slot) (values slot)) :
    ∃ row : (atStage select initial (n + 1)).live.records.Row op,
      ∀ slot, (atStage select initial (n + 1)).live.records.input row slot =
        (((sequence select initial).next n).component (R.inputSort op slot)).apply (values slot) :=
  (atStage select initial n).live.services_recorded (select _) recorded values witnesses

theorem retained_along_sequence (select : Charts (R := R)) (initial : State R) {a b : Nat}
    (moves : a ≤ b) {scope : DemandScope.{m,m,m} J} {env : scope.Env ((sequence select initial).stage a)}
    {test : DemandTest R scope} (recorded : (atStage select initial a).live.prior.records env test) :
    (atStage select initial b).live.prior.records (env.map ((sequence select initial).advance a b moves)) test := by
  induction moves with
  | refl =>
    have same : env.map ((sequence select initial).advance a a (Nat.le_refl a)) = env :=
      funext fun name => (sequence select initial).advance_refl (env name)
    exact same.symm ▸ recorded
  | @step prior earlier ih =>
    have next := retained_at_successor select initial ih
    have envMove :
        (env.map ((sequence select initial).advance a prior earlier)).map ((sequence select initial).next prior) =
          env.map ((sequence select initial).advance a (prior + 1) (Nat.le_succ_of_le earlier)) :=
      funext fun name => ((sequence select initial).advance_step earlier (env name)).symm
    exact envMove ▸ next

end LedgerIteration
end NatCubical.Glue.Sections.PrincipalMatching
