import CubicalOpenNatMixedReduction

namespace NatCubical.Glue.Sections.OpenNatElimination

open RecursiveAnnotatedNat (Affine Environment)

/-- The recursion retains the cost of its previous result even when the
successor method discards it. At zero the dormant method is charged once. -/
private def recCost (atZero : Nat) (method : Nat → Nat → Nat) : Nat → Nat
  | 0 => atZero + method 0 0 + 1
  | predecessor + 1 =>
    let previous := recCost atZero method predecessor
    previous + method predecessor previous + 1

private theorem recCost_lt_succ (atZero : Nat) (method : Nat → Nat → Nat) (input : Nat) :
    recCost atZero method input < recCost atZero method (input + 1) := by
  simp only [recCost]
  omega

private theorem recCost_le_input (atZero : Nat) (method : Nat → Nat → Nat) {first next : Nat}
    (order : first ≤ next) : recCost atZero method first ≤ recCost atZero method next := by
  induction order with
  | refl => exact Nat.le_refl _
  | step _ previous => exact Nat.le_trans previous (Nat.le_of_lt (recCost_lt_succ _ _ _))

private theorem recCost_lt_input (atZero : Nat) (method : Nat → Nat → Nat) {first next : Nat}
    (order : first < next) : recCost atZero method first < recCost atZero method next :=
  Nat.lt_of_lt_of_le (recCost_lt_succ _ _ _) (recCost_le_input _ _ order)

private theorem recCost_mono {atZero nextZero : Nat} {method nextMethod : Nat → Nat → Nat}
    (base : atZero + method 0 0 ≤ nextZero + nextMethod 0 0)
    (methods : ∀ {predecessor first next}, first ≤ next → method predecessor first ≤ nextMethod predecessor next) :
    ∀ input, recCost atZero method input ≤ recCost nextZero nextMethod input
  | 0 => Nat.add_le_add_right base _
  | input + 1 => by
    have previous := recCost_mono base methods input
    exact Nat.add_le_add_right (Nat.add_le_add previous (methods previous)) _

private theorem recCost_lt_components {atZero nextZero : Nat} {method nextMethod : Nat → Nat → Nat}
    (base : atZero + method 0 0 < nextZero + nextMethod 0 0)
    (methods : ∀ {predecessor first next}, first ≤ next → method predecessor first ≤ nextMethod predecessor next) :
    ∀ input, recCost atZero method input < recCost nextZero nextMethod input
  | 0 => Nat.add_lt_add_right base _
  | input + 1 => by
    have previous := recCost_lt_components base methods input
    have methodBound := @methods input _ _ (Nat.le_of_lt previous)
    simp only [recCost]
    omega

/-- A monotone natural-valued interpretation for raw scoped source
reductions. Expanding a checked affine leaf removes one unit of cost. -/
def Source.cost (values : Environment scope) : Source d scope → Nat
  | .var name => values name
  | .zero => 0
  | .succ predecessor => predecessor.cost values + 1
  | .annotated term _ => term.affineRead.eval values + 1
  | .eliminate input atZero method =>
    recCost (atZero.cost values) (fun predecessor result => method.cost (bind values predecessor result))
      (input.cost values)

private theorem bind_pointwise {first next : Environment scope}
    (related : ∀ name, first name ≤ next name) {predecessor nextPred result nextResult : Nat}
    (predBound : predecessor ≤ nextPred) (resultBound : result ≤ nextResult) :
    ∀ name, bind first predecessor result name ≤ bind next nextPred nextResult name :=
  Fin.cases resultBound (Fin.cases predBound related)

private theorem Affine.eval_mono {first next : Environment scope}
    (related : ∀ name, first name ≤ next name) (form : Affine scope) : form.eval first ≤ form.eval next := by
  cases form with
  | constant => exact Nat.le_refl _
  | shifted name _ => exact Nat.add_le_add_right (related name) _

theorem Source.cost_mono :
    ∀ {d a : Nat} (term : Source d a) {first next : Environment a},
      (∀ name, first name ≤ next name) → term.cost first ≤ term.cost next
  | _, _, .var name, _, _, related => related name
  | _, _, .zero, _, _, _ => Nat.le_refl _
  | _, _, .succ child, _, _, related => Nat.add_le_add_right (Source.cost_mono child related) _
  | _, _, .annotated term _, _, _, related => Nat.add_le_add_right (Affine.eval_mono related term.affineRead) _
  | _, _, .eliminate input atZero method, first, next, related => by
    simp only [Source.cost]
    have methodLe {p r s : Nat} (order : r ≤ s) :
        method.cost (bind first p r) ≤ method.cost (bind next p s) :=
      Source.cost_mono method (bind_pointwise related (Nat.le_refl _) order)
    apply Nat.le_trans (recCost_mono (Nat.add_le_add (Source.cost_mono atZero related) (methodLe (Nat.le_refl _)))
      (@methodLe) (input.cost first))
    exact recCost_le_input _ _ (Source.cost_mono input related)
termination_by _ _ term _ _ _ => sizeOf term

private theorem Source.cost_addOffset (base : Source d a) (values : Environment a) (offset : Nat) :
    (base.addOffset offset).cost values = base.cost values + offset := by
  induction offset with
  | zero => rfl
  | succ _ ih => exact congrArg (fun n : Nat => n + 1) ih

private theorem Source.cost_ofAffine (arguments : SourceEnv d a b) (values : Environment b) (form : Affine a) :
    (Source.ofAffine arguments form).cost values = form.eval (fun name => (arguments name).cost values) := by
  cases form <;> simp only [Source.ofAffine, Source.cost_addOffset, Source.cost, Affine.eval, Nat.zero_add]

private theorem bind_renaming (values : Environment b) (rename : Renaming a b) (predecessor result : Nat) :
    (fun name => bind values predecessor result (rename.lift name)) =
      bind (fun name => values (rename name)) predecessor result := by
  funext name
  exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) name

/-- Moving free variables may erase annotation nodes, so the useful
naturality law for the decreasing interpretation is an inequality. -/
theorem Source.cost_rename_le :
    ∀ {d a b : Nat} (term : Source d a) (rename : Renaming a b) (values : Environment b),
      (term.rename rename).cost values ≤ term.cost (fun name => values (rename name))
  | _, _, _, .var _, _, _ => Nat.le_refl _
  | _, _, _, .zero, _, _ => Nat.le_refl _
  | _, _, _, .succ child, rename, values => Nat.add_le_add_right (Source.cost_rename_le child rename values) _
  | _, _, _, .annotated term _, rename, values => by
    simp only [Source.rename, Source.cost_ofAffine, Source.cost]
    omega
  | _, _, _, .eliminate input atZero method, rename, values => by
    simp only [Source.rename, Source.cost]
    let oldValues := fun name => values (rename name)
    have methodLe {p r s : Nat} (order : r ≤ s) :
        (method.rename rename.lift).cost (bind values p r) ≤ method.cost (bind oldValues p s) := by
      refine Nat.le_trans (Source.cost_rename_le method rename.lift (bind values p r)) ?_
      rw [bind_renaming]
      exact method.cost_mono (bind_pointwise (fun _ => Nat.le_refl _) (Nat.le_refl _) order)
    apply Nat.le_trans (recCost_mono (Nat.add_le_add (Source.cost_rename_le atZero rename values)
      (methodLe (Nat.le_refl _))) (@methodLe) ((input.rename rename).cost values))
    exact recCost_le_input _ _ (Source.cost_rename_le input rename values)
termination_by _ _ _ term _ _ => sizeOf term

private theorem SourceEnv.lift_cost_le (arguments : SourceEnv d a b) (values : Environment b)
    (predecessor result : Nat) :
    ∀ name, (arguments.lift name).cost (bind values predecessor result) ≤
      bind (fun name => (arguments name).cost values) predecessor result name := by
  intro name
  refine Fin.cases (Nat.le_refl _) (Fin.cases (Nat.le_refl _) (fun old => ?_)) name
  exact (arguments old).cost_rename_le (fun name => name.succ.succ) (bind values predecessor result)

/-- Substitution may erase annotations. It never adds cost beyond
running the original term on the costs of the substituted arguments. -/
theorem Source.cost_plug_le :
    ∀ {d a b : Nat} (term : Source d a) (arguments : SourceEnv d a b) (values : Environment b),
      (term.plug arguments).cost values ≤ term.cost (fun name => (arguments name).cost values)
  | _, _, _, .var _, _, _ => Nat.le_refl _
  | _, _, _, .zero, _, _ => Nat.le_refl _
  | _, _, _, .succ child, arguments, values => Nat.add_le_add_right (Source.cost_plug_le child arguments values) _
  | _, _, _, .annotated term _, arguments, values => by
    simp only [Source.plug, Source.cost_ofAffine, Source.cost]
    omega
  | _, _, _, .eliminate input atZero method, arguments, values => by
    simp only [Source.plug, Source.cost]
    let oldValues := fun name => (arguments name).cost values
    have methodLe {p r s : Nat} (order : r ≤ s) :
        (method.plug arguments.lift).cost (bind values p r) ≤ method.cost (bind oldValues p s) := by
      refine Nat.le_trans (Source.cost_plug_le method arguments.lift (bind values p r)) ?_
      refine Nat.le_trans (method.cost_mono (SourceEnv.lift_cost_le arguments values p r)) ?_
      exact method.cost_mono (bind_pointwise (fun _ => Nat.le_refl _) (Nat.le_refl _) order)
    apply Nat.le_trans (recCost_mono (Nat.add_le_add (Source.cost_plug_le atZero arguments values)
      (methodLe (Nat.le_refl _))) (@methodLe) ((input.plug arguments).cost values))
    exact recCost_le_input _ _ (Source.cost_plug_le input arguments values)
termination_by _ _ _ term _ _ => sizeOf term

theorem Source.cost_reindex :
    ∀ {d e scope : Nat} (term : Source d scope) (sub : BoundSides.CubeSub d e) (values : Environment scope),
      (term.reindex sub).cost values = term.cost values
  | _, _, _, .var _, _, _ => rfl
  | _, _, _, .zero, _, _ => rfl
  | _, _, _, .succ child, sub, values =>
    congrArg (fun cost => cost + 1) (Source.cost_reindex child sub values)
  | _, _, _, .annotated term _, sub, _ => by
    simp only [Source.reindex, Source.cost, affineRead_reindex term sub]
  | _, _, _, .eliminate input atZero method, sub, values => by
    simp only [Source.reindex, Source.cost, Source.cost_reindex input sub values,
      Source.cost_reindex atZero sub values, Source.cost_reindex method sub (bind values _ _)]
termination_by _ _ _ term _ _ => sizeOf term

/-- Every compatible cut or annotation step strictly decreases the cost
at every ordinary valuation, even in a method unused by the current cut. -/
theorem Step.cost_decreases (step : Step d (scope := scope) first next) (values : Environment scope) :
    next.cost values < first.cost values := by
  induction step with
  | annotation term _ =>
    simp only [Source.cost_ofAffine, Source.cost]
    exact Nat.lt_succ_self _
  | zeroCut atZero method =>
    simp only [Source.cost, recCost]
    omega
  | successorCut predecessor atZero method =>
    let previous := (Source.eliminate predecessor atZero method).cost values
    have contraction := method.cost_plug_le
      (bind Source.var predecessor (.eliminate predecessor atZero method)) values
    have bindCosts :
        (fun name => (bind Source.var predecessor (.eliminate predecessor atZero method) name).cost values) =
          bind values (predecessor.cost values) previous := by
      funext name
      exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) name
    rw [bindCosts] at contraction
    change (Source.contractSuccessor predecessor atZero method).cost values ≤
      method.cost (bind values (predecessor.cost values) previous) at contraction
    have bound : method.cost (bind values (predecessor.cost values) previous) <
        (Source.eliminate (.succ predecessor) atZero method).cost values := by
      change _ < previous + method.cost (bind values (predecessor.cost values) previous) + 1
      omega
    exact Nat.lt_of_le_of_lt contraction bound
  | succ _ decreases => exact Nat.add_lt_add_right (decreases values) _
  | eliminateInput atZero method _ decreases =>
    exact recCost_lt_input (atZero.cost values) (fun p r => method.cost (bind values p r)) (decreases values)
  | eliminateZero input method _ decreases =>
    apply recCost_lt_components (Nat.add_lt_add_right (decreases values) _)
    intro predecessor first next order
    exact method.cost_mono (bind_pointwise (fun _ => Nat.le_refl _) (Nat.le_refl _) order)
  | eliminateMethod input atZero _ decreases =>
    apply recCost_lt_components (Nat.add_lt_add_left (decreases (bind values 0 0)) _)
    intro predecessor first next order
    refine Nat.le_of_lt (Nat.lt_of_le_of_lt ?_ (decreases (bind values predecessor next)))
    exact Source.cost_mono _ (bind_pointwise (fun _ => Nat.le_refl _) (Nat.le_refl _) order)

def Source.reductionCost (term : Source d scope) : Nat := term.cost (fun _ => 0)

theorem Source.reductionCost_reindex (term : Source d scope) (sub : BoundSides.CubeSub d e) :
    (term.reindex sub).reductionCost = term.reductionCost :=
  term.cost_reindex sub _

theorem Step.reductionCost_decreases (step : Step d (scope := scope) first next) :
    next.reductionCost < first.reductionCost :=
  step.cost_decreases _

/-- No compatible sequence contracts more steps than the initial cost. -/
theorem trace_length_le_cost (trace : Nat → Source d scope) (count : Nat)
    (edges : ∀ index < count, Step d (trace index) (trace (index + 1))) :
    (trace count).reductionCost + count ≤ (trace 0).reductionCost := by
  induction count with
  | zero => exact Nat.le_refl _
  | succ count inductionHypothesis =>
    have prior := inductionHypothesis (fun index before => edges index (Nat.lt_trans before (Nat.lt_succ_self _)))
    have decrease := (edges count (Nat.lt_succ_self _)).reductionCost_decreases
    omega

theorem step_wellFounded (d scope : Nat) :
    WellFounded (fun next first : Source d scope => Step d first next) :=
  Subrelation.wf (fun step => Step.reductionCost_decreases step) (measure Source.reductionCost).wf

/-- The compatible source calculus reaches the same irreducible code as
the independent hereditary evaluator, for all ordinary contexts. -/
theorem Source.reduces_to_normal (term : Source d scope) :
    Steps term (term.normalize.quote d) :=
  term.steps_quote_normalize (step_wellFounded _ _)

theorem source_confluence {term first next : Source d scope}
    (left : Steps term first) (right : Steps term next) : ∃ join, Steps first join ∧ Steps next join :=
  steps_confluent (step_wellFounded _ _) left right

theorem source_joinable_iff_conversion (first next : Source d scope) :
    (∃ join, Steps first join ∧ Steps next join) ↔ Conversion d first next :=
  steps_joinable_iff_conversion (step_wellFounded _ _) first next

end NatCubical.Glue.Sections.OpenNatElimination
