import CubicalLocalSemantics

namespace NatCubical.DependentVectors

open SimpleFunctions (ReductionJoin ReductionPath SymbolicValuation Ty)

/-- A suspension keeps the later family under its Nat binder. The resolved
    state stores the index and an actual term of the specialized family. -/
inductive ObservationState (Γ : List Ty) (d : Nat) (ctx : LocalContext Γ d) (motive : Family (.nat :: Γ) d) where
  | suspended (index : LocalTerm Γ d ctx (.base .nat)) (body : LocalTerm (.nat :: Γ) d ctx.weakenNat motive)
  | resolved (index : NatIndex Γ d) (term : LocalTerm Γ d ctx (motive.instantiate index))

def ObservedTerm.suspend {family : ObservedFamily Γ d ctx} (term : ObservedTerm family) :
    ObservationState Γ d ctx family.motive := .suspended family.index term.body

inductive ObservationStep {Γ : List Ty} {d : Nat} {ctx : LocalContext Γ d} {motive : Family (.nat :: Γ) d} :
    ObservationState Γ d ctx motive → ObservationState Γ d ctx motive → Prop
  | index {left right : LocalTerm Γ d ctx (.base .nat)} (move : LocalContextStep left right)
      (body : LocalTerm (.nat :: Γ) d ctx.weakenNat motive) :
      ObservationStep (.suspended left body) (.suspended right body)
  | body (index : LocalTerm Γ d ctx (.base .nat))
      {left right : LocalTerm (.nat :: Γ) d ctx.weakenNat motive} (move : LocalContextStep left right) :
      ObservationStep (.suspended index left) (.suspended index right)
  | resolve (index : NatIndex Γ d) (body : LocalTerm (.nat :: Γ) d ctx.weakenNat motive) :
      ObservationStep (.suspended (.inherited (.base index)) body) (.resolved index (body.headCut index))
  | resolved (index : NatIndex Γ d) {left right : LocalTerm Γ d ctx (motive.instantiate index)}
      (move : LocalContextStep left right) : ObservationStep (.resolved index left) (.resolved index right)

abbrev ObservationSteps {Γ : List Ty} {d : Nat} {ctx : LocalContext Γ d} {motive : Family (.nat :: Γ) d} :=
  ReductionPath (ObservationStep : ObservationState Γ d ctx motive → ObservationState Γ d ctx motive → Prop)

def ObservationState.measure : ObservationState Γ d ctx motive → Nat × Nat
  | .suspended index body => (1, index.contextMeasure + body.contextMeasure)
  | .resolved _ term => (0, term.contextMeasure)

theorem ObservationStep.measure_decreases {first next : ObservationState Γ d ctx motive}
    (step : ObservationStep first next) : Prod.Lex Nat.lt Nat.lt next.measure first.measure := by
  cases step with
  | index move body => exact .right _ (Nat.add_lt_add_right move.measure_decreases _)
  | body index move => exact .right _ (Nat.add_lt_add_left move.measure_decreases _)
  | resolve index body => exact .left _ _ (by decide : 0 < 1)
  | resolved index move => exact .right _ move.measure_decreases

theorem observationStep_wellFounded (ctx : LocalContext Γ d) (motive : Family (.nat :: Γ) d) :
    WellFounded (fun (next first : ObservationState Γ d ctx motive) => ObservationStep first next) :=
  Subrelation.wf (fun step => step.measure_decreases)
    (InvImage.wf ObservationState.measure (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)

def ordinaryIndex : LocalTerm Γ d ctx (.base .nat) → Option (NatIndex Γ d)
  | .inherited (.base index) => some index
  | _ => none

theorem ordinaryIndex_sound {term : LocalTerm Γ d ctx (.base .nat)} {index : NatIndex Γ d}
    (found : ordinaryIndex term = some index) : term = .inherited (.base index) := by
  unfold ordinaryIndex at found
  split at found
  · cases found
    rfl
  · cases found

private theorem inheritedIndex_normal (index : NatIndex Γ d) :
    ∀ next : LocalTerm Γ d ctx (.base .nat), ¬ LocalContextStep (.inherited (.base index)) next :=
  (nextLocalContextStep_none_iff _).mp rfl

/-- Normalize the observed term first. A visible ordinary index executes the
    dependent cut. A neutral observation retains the (normalized) body. -/
def observationNormalForm : ObservationState Γ d ctx motive → ObservationState Γ d ctx motive
  | .suspended index body =>
    let chosen := (normalizeLocalContext index).result
    match ordinaryIndex chosen with
    | some n => .resolved n (normalizeLocalContext (body.headCut n)).result
    | none => .suspended chosen (normalizeLocalContext body).result
  | .resolved n term => .resolved n (normalizeLocalContext term).result

theorem observationNormalForm_reached (state : ObservationState Γ d ctx motive) :
    ObservationSteps state (observationNormalForm state) := by
  cases state with
  | resolved n value =>
    exact (normalizeLocalContext value).reached.lift (ObservationState.resolved n)
      (fun step => .single (.resolved n step))
  | suspended index body =>
    let chosen := normalizeLocalContext index
    have first : ObservationSteps (.suspended index body) (.suspended chosen.result body) :=
      chosen.reached.lift (fun term => ObservationState.suspended term body)
        (fun step => ReductionPath.single (ObservationStep.index step body))
    unfold observationNormalForm
    change ObservationSteps _ (match ordinaryIndex chosen.result with
      | some n => .resolved n (normalizeLocalContext (body.headCut n)).result
      | none => .suspended chosen.result (normalizeLocalContext body).result)
    split
    · rename_i n found
      have exposed := ordinaryIndex_sound found
      rw [exposed] at first
      exact first.trans (.more (.resolve n body) ((normalizeLocalContext (body.headCut n)).reached.lift
        (ObservationState.resolved n) (fun step => .single (.resolved n step))))
    · exact first.trans ((normalizeLocalContext body).reached.lift (ObservationState.suspended chosen.result)
        (fun step => ReductionPath.single (ObservationStep.body chosen.result step)))

private theorem resolved_normal {n : NatIndex Γ d} {value : LocalTerm Γ d ctx (motive.instantiate n)}
    (normal : ∀ next, ¬ LocalContextStep value next) :
    ∀ next : ObservationState Γ d ctx motive, ¬ ObservationStep (.resolved n value) next := by
  intro next step
  cases step with
  | resolved _ inner => exact normal _ inner

private theorem suspended_normal {index : LocalTerm Γ d ctx (.base .nat)}
    {body : LocalTerm (.nat :: Γ) d ctx.weakenNat motive} (missing : ordinaryIndex index = none)
    (normalIndex : ∀ next, ¬ LocalContextStep index next) (normalBody : ∀ next, ¬ LocalContextStep body next) :
    ∀ next : ObservationState Γ d ctx motive, ¬ ObservationStep (.suspended index body) next := by
  intro next step
  cases step with
  | index move _ => exact normalIndex _ move
  | body _ move => exact normalBody _ move
  | resolve n _ => cases missing

theorem observationNormalForm_normal (state : ObservationState Γ d ctx motive) :
    ∀ next, ¬ ObservationStep (observationNormalForm state) next := by
  cases state with
  | resolved n value => exact resolved_normal (normalizeLocalContext value).normal
  | suspended index body =>
    cases found : ordinaryIndex (normalizeLocalContext index).result with
    | some n =>
      simp only [observationNormalForm, found]
      exact resolved_normal (normalizeLocalContext (body.headCut n)).normal
    | none =>
      simp only [observationNormalForm, found]
      exact suspended_normal found (normalizeLocalContext index).normal (normalizeLocalContext body).normal

theorem ObservationStep.normalForms_eq {first next : ObservationState Γ d ctx motive}
    (step : ObservationStep first next) : observationNormalForm first = observationNormalForm next := by
  cases step with
  | index move body => simp only [observationNormalForm, localContextSteps_normalForms_eq (.single move)]
  | body index move =>
    simp only [observationNormalForm]
    split
    · rename_i n _
      rw [localContextSteps_normalForms_eq (.single (move.headCut n))]
    · rw [localContextSteps_normalForms_eq (.single move)]
  | resolve index body =>
    simp only [observationNormalForm, normalizeLocalContext_eq_of_normal _ (inheritedIndex_normal index)]
    rfl
  | resolved index move => simp only [observationNormalForm, localContextSteps_normalForms_eq (.single move)]

theorem observationSteps_normalForms_eq {first next : ObservationState Γ d ctx motive}
    (path : ObservationSteps first next) : observationNormalForm first = observationNormalForm next := by
  induction path with
  | refl => rfl
  | more move _ ih => exact move.normalForms_eq.trans ih

theorem observationSteps_confluent {source left right : ObservationState Γ d ctx motive}
    (first : ObservationSteps source left) (second : ObservationSteps source right) :
    ReductionJoin ObservationStep left right := by
  have same := (observationSteps_normalForms_eq first).symm.trans (observationSteps_normalForms_eq second)
  exact ⟨_, observationNormalForm_reached left, same.symm ▸ observationNormalForm_reached right⟩

theorem observationNormalForm_unique {source result : ObservationState Γ d ctx motive}
    (path : ObservationSteps source result) (normal : ∀ next, ¬ ObservationStep result next) :
    observationNormalForm source = result :=
  (observationSteps_normalForms_eq path).trans ((observationNormalForm_reached result).eq_of_normal normal).symm

structure ObservationNormalization (source : ObservationState Γ d ctx motive) where
  result : ObservationState Γ d ctx motive
  reached : ObservationSteps source result
  normal : ∀ next, ¬ ObservationStep result next

def normalizeObservation (state : ObservationState Γ d ctx motive) : ObservationNormalization state :=
  ⟨observationNormalForm state, observationNormalForm_reached state, observationNormalForm_normal state⟩

def ObservationState.evalType (state : ObservationState Γ d ctx motive) (numbers : Fin v → Nat)
    (ordinary : SymbolicValuation v d Γ) (locals : LocalValuation numbers ordinary ctx) : Type :=
  match state with
  | .suspended index _ => (ObservedFamily.mk index motive).eval numbers ordinary locals
  | .resolved n _ => (motive.instantiate n).eval numbers ordinary

def ObservationState.eval (state : ObservationState Γ d ctx motive) (numbers : Fin v → Nat)
    (ordinary : SymbolicValuation v d Γ) (locals : LocalValuation numbers ordinary ctx) :
    state.evalType numbers ordinary locals :=
  match state with
  | .suspended index body => (⟨body⟩ : ObservedTerm (ObservedFamily.mk index motive)).eval numbers ordinary locals
  | .resolved _ term => term.eval numbers ordinary locals

theorem ObservationStep.evalType_eq {first next : ObservationState Γ d ctx motive}
    (step : ObservationStep first next) (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ)
    (locals : LocalValuation numbers ordinary ctx) :
    first.evalType numbers ordinary locals = next.evalType numbers ordinary locals := by
  cases step with
  | index move _ => exact ObservedFamily.eval_index_steps (.single move) motive numbers ordinary locals
  | body _ _ => rfl
  | resolve index _ => exact (motive.eval_instantiate index numbers ordinary).symm
  | resolved _ _ => rfl

theorem ObservationStep.eval_heq {first next : ObservationState Γ d ctx motive}
    (step : ObservationStep first next) (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ)
    (locals : LocalValuation numbers ordinary ctx) : HEq (first.eval numbers ordinary locals) (next.eval numbers ordinary locals) := by
  cases step with
  | @index first next move body =>
    let use (argument : SimpleFunctions.OpenNativeCode v d) :=
      body.eval numbers (ordinary.extend (A := .nat) argument) (LocalValuation.weaken locals argument)
    change HEq (use (first.eval numbers ordinary locals)) (use (next.eval numbers ordinary locals))
    exact application_heq rfl (f := use) (g := use) HEq.rfl (move.eval_eq numbers ordinary locals)
  | body index move =>
    let argument := index.eval numbers ordinary locals
    exact heq_of_eq (move.eval_eq numbers (ordinary.extend (A := .nat) argument) (LocalValuation.weaken locals argument))
  | resolve n body => exact (body.eval_headCut n numbers ordinary locals).symm
  | resolved _ move => exact heq_of_eq (move.eval_eq numbers ordinary locals)

theorem observationSteps_evalType_eq {first next : ObservationState Γ d ctx motive}
    (path : ObservationSteps first next) (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ)
    (locals : LocalValuation numbers ordinary ctx) :
    first.evalType numbers ordinary locals = next.evalType numbers ordinary locals := by
  induction path with
  | refl => rfl
  | more move _ ih => exact (move.evalType_eq numbers ordinary locals).trans ih

theorem observationSteps_eval_heq {first next : ObservationState Γ d ctx motive}
    (path : ObservationSteps first next) (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ)
    (locals : LocalValuation numbers ordinary ctx) : HEq (first.eval numbers ordinary locals) (next.eval numbers ordinary locals) := by
  induction path with
  | refl => rfl
  | more move _ ih => exact (move.eval_heq numbers ordinary locals).trans ih

theorem normalizeObservation_eval {state : ObservationState Γ d ctx motive}
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ) (locals : LocalValuation numbers ordinary ctx) :
    cast (observationSteps_evalType_eq (normalizeObservation state).reached numbers ordinary locals)
      (state.eval numbers ordinary locals) = (normalizeObservation state).result.eval numbers ordinary locals :=
  eq_of_heq ((cast_heq _ _).trans (observationSteps_eval_heq (normalizeObservation state).reached numbers ordinary locals))

section ComputationExamples

private def one : NatIndex [] 0 := natSucc natZero
private def vectorOfOne : Family [] 0 := .vec one
private def observedLength : Family [.nat] 0 := .vec (.var .here)

private def replicaBody {ctx : LocalContext [] 0} : LocalTerm [.nat] 0 ctx.weakenNat observedLength :=
  .replicate (.var .here) (.inherited (.base (.var .here)))

private def concreteHead : LocalTerm [] 0 [] (.base .nat) :=
  .head (.cons (.inherited (.base one)) (.inherited Term.nil))

private def resolvedSingleton : Bool :=
  match (normalizeObservation (.suspended concreteHead replicaBody)).result with
  | .resolved _ (.cons _ (.inherited (.nilOf _ _))) => true
  | _ => false

private def staysSuspended : Bool :=
  let index : LocalTerm [] 0 [vectorOfOne] (.base .nat) := .head (.var .here)
  match (normalizeObservation (.suspended index replicaBody)).result with
  | .suspended (.head (.var _)) _ => true
  | _ => false

#guard resolvedSingleton
#guard staysSuspended

end ComputationExamples

end NatCubical.DependentVectors
