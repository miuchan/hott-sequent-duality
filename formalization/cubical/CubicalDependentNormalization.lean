import CubicalDependentTermSoundness
import CubicalLiteralTermEquality

namespace NatCubical.DependentVectors

open BoundSides (CubeSub)
open SimpleFunctions (Environment OpenNativeCode ReductionPath SymbolicValuation SymbolicValue Ty)

/-- Contextual closure of the dependent contractions. The simple terms
    in base values and in Nat indices are treated as checked inputs. -/
inductive ContextStep : {Γ : List Ty} → {d : Nat} → {family : Family Γ d} →
    Term Γ d family → Term Γ d family → Prop
  | root {left right : Term Γ d family} : Step left right → ContextStep left right
  | lam {left right : Term (.nat :: Γ) d body} :
      ContextStep left right → ContextStep (.lam left) (.lam right)
  | appOf {left right : Term Γ d (.piNat body)} (index : NatIndex Γ d) (cut : body.instantiate index = result) :
      ContextStep left right → ContextStep (.appOf left index cut) (.appOf right index cut)
  | replicate {left right : Term Γ d (.base .nat)} (length : NatIndex Γ d) :
      ContextStep left right → ContextStep (.replicate length left) (.replicate length right)
  | consHead {left right : Term Γ d (.base .nat)} (tail : Term Γ d (.vec length)) :
      ContextStep left right → ContextStep (.cons left tail) (.cons right tail)
  | consTail {left right : Term Γ d (.vec length)} (head : Term Γ d (.base .nat)) :
      ContextStep left right → ContextStep (.cons head left) (.cons head right)
  | head {left right : Term Γ d (.vec (natSucc length))} :
      ContextStep left right → ContextStep (.head left) (.head right)
  | tail {left right : Term Γ d (.vec (natSucc length))} :
      ContextStep left right → ContextStep (.tail left) (.tail right)

abbrev ContextSteps {Γ : List Ty} {d : Nat} {family : Family Γ d} :=
  ReductionPath (ContextStep : Term Γ d family → Term Γ d family → Prop)

theorem ContextStep.reindex {left right : Term Γ d family} (step : ContextStep left right) (sub : CubeSub d e) :
    ContextStep (left.reindex sub) (right.reindex sub) := by
  induction step with
  | root step => exact .root (step.reindex sub)
  | lam _ ih => exact .lam (ih sub)
  | appOf index cut _ ih => exact .appOf _ _ (ih sub)
  | replicate length _ ih => exact .replicate _ (ih sub)
  | consHead tail _ ih => exact .consHead _ (ih sub)
  | consTail head _ ih => exact .consTail _ (ih sub)
  | head _ ih => exact .head (ih sub)
  | tail _ ih => exact .tail (ih sub)

theorem ContextStep.subst {left right : Term Γ d family} (step : ContextStep left right) (env : Environment Γ Δ d) :
    ContextStep (left.subst env) (right.subst env) := by
  induction step generalizing Δ with
  | root step => exact .root (step.subst env)
  | lam _ ih => exact .lam (ih env.lift)
  | appOf index cut _ ih => exact .appOf _ _ (ih env)
  | replicate length _ ih => exact .replicate _ (ih env)
  | consHead tail _ ih => exact .consHead _ (ih env)
  | consTail head _ ih => exact .consTail _ (ih env)
  | head _ ih => exact .head (ih env)
  | tail _ ih => exact .tail (ih env)

private def pushInput (first : OpenNativeCode v d) (rest : Nat → OpenNativeCode v d) : Nat → OpenNativeCode v d
  | 0 => first
  | n+1 => rest n

/-- A potential evaluated with a stream of future Nat arguments. A lambda
    consumes one entry and an application supplies one entry. Each charges
    one unit. Replication charges for all copies of its value. -/
def Term.contextCost (numbers : Fin v → Nat) :
    (values : SymbolicValuation v d Γ) → (future : Nat → OpenNativeCode v d) → Term Γ d family → Nat
  | _, _, .base _ => 1
  | _, _, .nilOf _ _ => 1
  | values, future, .replicate length value =>
    (indexValue numbers values length + 1) * (value.contextCost numbers values future + 2) + 1
  | values, future, .cons first rest =>
    first.contextCost numbers values future + rest.contextCost numbers values future + 1
  | values, future, .head value => value.contextCost numbers values future + 1
  | values, future, .tail value => value.contextCost numbers values future + 1
  | values, future, .lam body =>
    body.contextCost numbers (values.extend (A := .nat) (future 0)) (fun n => future (n+1)) + 1
  | values, future, .appOf function index _ =>
    function.contextCost numbers values (pushInput (index.evalSymbolic values) future) + 1

theorem Term.contextCost_subst (term : Term Γ d family) (env : Environment Γ Δ d) (numbers : Fin v → Nat)
    (values : SymbolicValuation v d Δ) (future : Nat → OpenNativeCode v d) :
    (term.subst env).contextCost numbers values future =
      term.contextCost numbers (fun {_} name => (env name).evalSymbolic values) future := by
  induction term generalizing Δ with
  | base => rfl
  | nilOf => rfl
  | replicate length value ih =>
    simp only [Term.subst, Term.contextCost, indexValue_subst]
    erw [ih env values future]
  | cons first rest ihFirst ihRest =>
    simp only [Term.subst, Term.contextCost]
    erw [ihFirst env values future, ihRest env values future]
  | head value ih =>
    simp only [Term.subst, Term.contextCost]
    erw [ih env values future]
  | tail value ih =>
    simp only [Term.subst, Term.contextCost]
    erw [ih env values future]
  | lam body ih =>
    simp only [Term.subst, Term.contextCost]
    erw [ih env.lift (values.extend (A := .nat) (future 0)) (fun n => future (n+1)),
      SimpleFunctions.SymbolicValuation.subst_extend (A := .nat) values env (future 0)]
  | appOf function index cut ih =>
    simp only [Term.subst, Term.contextCost]
    erw [ih env values _, SimpleFunctions.Term.evalSymbolic_subst]

private theorem evalSingle_eq (index : NatIndex Γ d) (values : SymbolicValuation v d Γ) :
    (fun {_} name => ((Environment.single index) name).evalSymbolic values :
      SymbolicValuation v d (.nat :: Γ)) =
        @SymbolicValuation.extend v d Γ .nat values (index.evalSymbolic values) := by
  funext type name
  cases name <;> rfl

private theorem Step.contextCost_decreases {left right : Term Γ d family} (step : Step left right)
    (numbers : Fin v → Nat) (values : SymbolicValuation v d Γ) (future : Nat → OpenNativeCode v d) :
    right.contextCost numbers values future < left.contextCost numbers values future := by
  cases step with
  | beta body index =>
    change (body.subst (Environment.single index)).contextCost numbers values future < _
    rw [Term.contextCost_subst, evalSingle_eq]
    simp only [Term.app, Term.contextCost, pushInput]
    let cost := body.contextCost numbers (values.extend (A := .nat) (index.evalSymbolic values)) future
    change cost < cost + 1 + 1
    omega
  | replicateZero length atZero value =>
    subst length
    simp only [Term.contextCost, indexValue_zero, Nat.zero_add, Nat.one_mul]
    omega
  | replicateSucc length value =>
    simp only [Term.contextCost, indexValue_succ, Nat.add_mul, Nat.one_mul]
    omega
  | headCons first rest => simp only [Term.contextCost]; omega
  | tailCons first rest => simp only [Term.contextCost]; omega

/-- Each contextual reduction strictly decreases the potential for every
    valuation and every stream of future inputs. -/
theorem ContextStep.contextCost_decreases {left right : Term Γ d family} (step : ContextStep left right)
    (numbers : Fin v → Nat) (values : SymbolicValuation v d Γ) (future : Nat → OpenNativeCode v d) :
    right.contextCost numbers values future < left.contextCost numbers values future := by
  induction step with
  | root step => exact step.contextCost_decreases numbers values future
  | lam step ih => exact Nat.add_lt_add_right (ih _ _) 1
  | appOf index cut step ih => exact Nat.add_lt_add_right (ih _ _) 1
  | replicate length step ih =>
    apply Nat.add_lt_add_right
    apply Nat.mul_lt_mul_of_pos_left
    · exact Nat.add_lt_add_right (ih values future) 2
    · exact Nat.zero_lt_succ _
  | consHead tail step ih => simp only [Term.contextCost]; have := ih values future; omega
  | consTail head step ih => simp only [Term.contextCost]; have := ih values future; omega
  | head step ih => exact Nat.add_lt_add_right (ih values future) 1
  | tail step ih => exact Nat.add_lt_add_right (ih values future) 1

private def zeroCode : OpenNativeCode 0 d := ⟨.zero, .zero⟩

private def zeroValue (d : Nat) : (type : Ty) → SymbolicValue 0 d type
  | .nat => zeroCode
  | .arrow _ result => fun _ => zeroValue d result

def Term.contextMeasure (term : Term Γ d family) : Nat :=
  term.contextCost Fin.elim0 (fun {type} _ => zeroValue d type) (fun _ => zeroCode)

theorem ContextStep.measure_decreases {left right : Term Γ d family} (step : ContextStep left right) :
    right.contextMeasure < left.contextMeasure :=
  step.contextCost_decreases Fin.elim0 (fun {type} _ => zeroValue d type) (fun _ => zeroCode)

theorem contextStep_wellFounded (family : Family Γ d) :
    WellFounded (fun next current : Term Γ d family => ContextStep current next) :=
  Subrelation.wf (fun step => step.measure_decreases) (measure Term.contextMeasure).wf

/-- The interpretation is preserved at every position of a dependent term. -/
theorem ContextStep.eval_eq {left right : Term Γ d family} (step : ContextStep left right)
    (numbers : Fin v → Nat) (values : SymbolicValuation v d Γ) :
    left.eval numbers values = right.eval numbers values := by
  induction step with
  | root step => exact step.eval_eq numbers values
  | lam step ih =>
    funext arg
    exact ih (values.extend (A := .nat) arg)
  | appOf index cut step ih =>
    simp only [Term.eval]
    erw [ih values]
  | replicate length step ih =>
    simp only [Term.eval]
    erw [ih values]
  | consHead tail step ih =>
    simp only [Term.eval]
    erw [ih values]
  | consTail head step ih =>
    simp only [Term.eval]
    erw [ih values]
  | head step ih =>
    simp only [Term.eval]
    erw [ih values]
  | tail step ih =>
    simp only [Term.eval]
    erw [ih values]

theorem contextSteps_eval_eq {left right : Term Γ d family} (steps : ContextSteps left right)
    (numbers : Fin v → Nat) (values : SymbolicValuation v d Γ) :
    left.eval numbers values = right.eval numbers values := by
  induction steps with
  | refl => rfl
  | more step rest ih => exact (step.eval_eq numbers values).trans ih

abbrev ContextReduct (term : Term Γ d family) :=
  { next : Term Γ d family // ContextStep term next }

private def candidatePredecessor : NatIndex Γ d → Option (NatIndex Γ d)
  | @SimpleFunctions.Term.natOp arity _ _ _ _ args =>
    if positive : 0 < arity then some (args ⟨0, positive⟩) else none
  | _ => none

private def replicateReduct (length : NatIndex Γ d) (value : Term Γ d (.base .nat)) :
    Option (ContextReduct (.replicate length value)) :=
  letI : DecidableEq (NatIndex Γ d) := SimpleFunctions.termDecidableEq
  if atZero : natZero = length then
    some ⟨.nilOf length atZero, .root (.replicateZero length atZero value)⟩
  else
    match candidatePredecessor length with
    | none => none
    | some before =>
      if atSucc : natSucc before = length then
        some (atSucc ▸ (⟨.cons value (.replicate before value), .root (.replicateSucc before value)⟩ :
          ContextReduct (.replicate (natSucc before) value)))
      else none

private def betaReduct (body : Term (.nat :: Γ) d family) (index : NatIndex Γ d)
    (cut : family.instantiate index = result) : ContextReduct (.appOf (.lam body) index cut) := by
  cases cut
  exact ⟨beta body index, .root (.beta body index)⟩

private def appReduct (function : Term Γ d (.piNat family)) (index : NatIndex Γ d)
    (cut : family.instantiate index = result) : Option (ContextReduct (.appOf function index cut)) :=
  match function with
  | .lam body => some (betaReduct body index cut)
  | _ => none

private theorem natSucc_inj {left right : NatIndex Γ d} (equal : natSucc left = natSucc right) :
    left = right := by
  have ⟨_, _, args⟩ := SimpleFunctions.Term.natOp.inj equal
  exact congrFun (eq_of_heq args) (0 : Fin 1)

private def headReductAux (length : NatIndex Γ d) :
    (value : Term Γ d family) → (fits : family = .vec (natSucc length)) →
    Option (ContextReduct (.head (fits ▸ value)))
  | .cons (length := before) first rest, fits => some (by
    have indices := natSucc_inj (Family.vec.inj fits)
    subst length
    exact ⟨first, .root (.headCons first rest)⟩)
  | _, _ => none

private def tailReductAux (length : NatIndex Γ d) :
    (value : Term Γ d family) → (fits : family = .vec (natSucc length)) →
    Option (ContextReduct (.tail (fits ▸ value)))
  | .cons (length := before) first rest, fits => some (by
    have indices := natSucc_inj (Family.vec.inj fits)
    subst length
    exact ⟨rest, .root (.tailCons first rest)⟩)
  | _, _ => none

/-- Search a dependent term for the next contextual contraction. -/
def nextContextStep : (term : Term Γ d family) → Option (ContextReduct term)
  | .base _ => none
  | .nilOf _ _ => none
  | .replicate length value => (replicateReduct length value).orElse fun _ =>
    (nextContextStep value).map fun found => ⟨.replicate length found.val, .replicate length found.property⟩
  | .cons first tail =>
    ((nextContextStep first).map fun found => ⟨.cons found.val tail, .consHead tail found.property⟩).orElse fun _ =>
      (nextContextStep tail).map fun found => ⟨.cons first found.val, .consTail first found.property⟩
  | .head value => (headReductAux _ value rfl).orElse fun _ =>
    (nextContextStep value).map fun found => ⟨.head found.val, .head found.property⟩
  | .tail value => (tailReductAux _ value rfl).orElse fun _ =>
    (nextContextStep value).map fun found => ⟨.tail found.val, .tail found.property⟩
  | .lam body => (nextContextStep body).map fun found => ⟨.lam found.val, .lam found.property⟩
  | .appOf function index cut => (appReduct function index cut).orElse fun _ =>
    (nextContextStep function).map fun found => ⟨.appOf found.val index cut, .appOf index cut found.property⟩

private theorem hasLeft {α : Type u} {left : Option α} (right : Unit → Option α)
    (found : left.isSome = true) : (left.orElse right).isSome = true := by
  cases left <;> simp_all [Option.orElse]

private theorem hasRight {α : Type u} (left : Option α) {right : Unit → Option α}
    (found : (right ()).isSome = true) : (left.orElse right).isSome = true := by
  cases left <;> simp_all [Option.orElse]

private theorem replicateReduct_zero (length : NatIndex Γ d) (atZero : natZero = length)
    (value : Term Γ d (.base .nat)) : (replicateReduct length value).isSome = true := by
  simp [replicateReduct, atZero]

private theorem replicateReduct_succ (length : NatIndex Γ d) (value : Term Γ d (.base .nat)) :
    (replicateReduct (natSucc length) value).isSome = true := by
  have notZero : natZero ≠ natSucc length := by
    intro impossible
    exact Nat.noConfusion (SimpleFunctions.Term.natOp.inj impossible).1
  have candidate : candidatePredecessor (natSucc length) = some length := rfl
  simp [replicateReduct, notZero, candidate]

theorem nextContextStep_isSome {left right : Term Γ d family} (step : ContextStep left right) :
    (nextContextStep left).isSome = true := by
  induction step with
  | root step =>
    cases step with
    | beta body index => rfl
    | replicateZero length atZero value =>
      rw [nextContextStep]
      exact hasLeft _ (replicateReduct_zero length atZero value)
    | replicateSucc length value =>
      rw [nextContextStep]
      exact hasLeft _ (replicateReduct_succ length value)
    | headCons first rest => rfl
    | tailCons first rest => rfl
  | lam step ih => simpa only [nextContextStep, Option.isSome_map] using ih
  | appOf index cut step ih =>
    rw [nextContextStep]
    exact hasRight _ (by simpa only [Option.isSome_map] using ih)
  | replicate length step ih =>
    rw [nextContextStep]
    exact hasRight _ (by simpa only [Option.isSome_map] using ih)
  | consHead tail step ih =>
    rw [nextContextStep]
    exact hasLeft _ (by simpa only [Option.isSome_map] using ih)
  | consTail head step ih =>
    rw [nextContextStep]
    exact hasRight _ (by simpa only [Option.isSome_map] using ih)
  | head step ih =>
    rw [nextContextStep]
    exact hasRight _ (by simpa only [Option.isSome_map] using ih)
  | tail step ih =>
    rw [nextContextStep]
    exact hasRight _ (by simpa only [Option.isSome_map] using ih)

theorem nextContextStep_none_iff (term : Term Γ d family) :
    nextContextStep term = none ↔ ∀ next, ¬ ContextStep term next := by
  constructor
  · intro noneFound next move
    simpa [noneFound] using nextContextStep_isSome move
  · intro normal
    cases found : nextContextStep term with
    | none => rfl
    | some move => exact (normal _ move.property).elim

structure ContextNormalization (term : Term Γ d family) where
  result : Term Γ d family
  reached : ContextSteps term result
  normal : ∀ next, ¬ ContextStep result next

/-- A certified strategy follows the searched contraction until no
    contextual contraction is available. -/
def normalizeContext (term : Term Γ d family) : ContextNormalization term :=
  match found : nextContextStep term with
  | none => ⟨term, .refl term, (nextContextStep_none_iff term).mp found⟩
  | some move =>
    let rest := normalizeContext move.val
    ⟨rest.result, .more move.property rest.reached, rest.normal⟩
termination_by term.contextMeasure
decreasing_by exact move.property.measure_decreases

/-- Every term has a reachable contextual normal form. -/
theorem exists_contextNormalForm (term : Term Γ d family) :
    ∃ normal, ContextSteps term normal ∧ ∀ next, ¬ ContextStep normal next :=
  let computed := normalizeContext term
  ⟨computed.result, computed.reached, computed.normal⟩

namespace Examples

private def oneIndex : NatIndex [] 0 := natSucc natZero

private def replicateSuccessor : Term [] 0 (.piNat (.vec (natSucc (.var .here)))) :=
  .lam (.replicate (natSucc (.var .here)) (.base (.var .here)))

private def tailOfApplication : Term [] 0 (.vec oneIndex) :=
  .tail (replicateSuccessor.app oneIndex)

private def singletonForm : Term Γ d family → Bool
  | .cons (.base _) (.nilOf _ _) => true
  | _ => false

#guard singletonForm (normalizeContext tailOfApplication).result

end Examples

end NatCubical.DependentVectors
