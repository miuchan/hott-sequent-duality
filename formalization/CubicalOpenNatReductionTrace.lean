import CubicalOpenNatStrongNormalization

namespace NatCubical.Glue.Sections.OpenNatElimination

/-- An executable trace carries each chosen reduct. Its source, length,
and target make every adjacent pair a certified compatible step. -/
inductive ReductionTrace (d scope : Nat) : Source d scope → Nat → Source d scope → Type
  | refl (term : Source d scope) : ReductionTrace d scope term 0 term
  | more (move : Reduct first) (rest : ReductionTrace d scope move.val length result) :
      ReductionTrace d scope first (length + 1) result

def ReductionTrace.targets : ReductionTrace d scope term length result → List (Source d scope)
  | .refl _ => []
  | .more move rest => move.val :: rest.targets

theorem ReductionTrace.targets_length (trace : ReductionTrace d scope term length result) :
    trace.targets.length = length := by
  induction trace with
  | refl => rfl
  | more _ _ prior => exact congrArg (fun n => n + 1) prior

theorem ReductionTrace.steps (trace : ReductionTrace d scope term length result) : Steps term result := by
  induction trace with
  | refl term => exact .refl term
  | more move _ rest => exact .more move.property rest

theorem ReductionTrace.cost_bound (trace : ReductionTrace d scope term length result) :
    length + result.reductionCost ≤ term.reductionCost := by
  induction trace with
  | refl => simp
  | more move _ prior =>
    have descends := move.property.reductionCost_decreases
    omega

structure CheckedReduction {d scope : Nat} (term : Source d scope) where
  result : Source d scope
  length : Nat
  trace : ReductionTrace d scope term length result
  irreducible : Irreducible result

/-- Repeatedly run the certified head-first step search. The all-contexts
reduction cost ensures termination regardless of the starting scope. -/
def Source.executeReduction (term : Source d scope) : CheckedReduction term :=
  match search : term.nextStep with
  | none => ⟨term, 0, .refl term, (term.nextStep_none_iff).mp search⟩
  | some reduct =>
    let further := reduct.val.executeReduction
    ⟨further.result, further.length + 1, .more reduct further.trace, further.irreducible⟩
termination_by term.reductionCost
decreasing_by exact reduct.property.reductionCost_decreases

theorem CheckedReduction.result_eq_readback {term : Source d scope}
    (run : CheckedReduction term) : run.result = term.normalize.quote d := by
  calc
    run.result = run.result.normalize.quote d := (Source.irreducible_quote run.irreducible).symm
    _ = term.normalize.quote d := congrArg (Normal.quote d) (steps_conversion run.trace.steps).normalize.symm

theorem Source.executeReduction_result (term : Source d scope) :
    term.executeReduction.result = term.normalize.quote d :=
  term.executeReduction.result_eq_readback

theorem Source.executeReduction_count (term : Source d scope) :
    term.executeReduction.length ≤ term.reductionCost :=
  Nat.le_trans (Nat.le_add_right _ _) term.executeReduction.trace.cost_bound

namespace Example

private def openSuccessors : Source 1 1 :=
  .eliminate (.succ (.succ (.var 0))) .zero (.succ (.var 0))

#guard openSuccessors.executeReduction.length == 2
#guard openSuccessors.executeReduction.trace.targets.length == 2
#guard openSuccessors.executeReduction.result.eval (fun _ => 5) == 7

end Example

end NatCubical.Glue.Sections.OpenNatElimination
