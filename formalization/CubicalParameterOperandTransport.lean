import CubicalParameterContextPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw.Operator

private theorem buildOn {scope : RawScope} (head : Operator scope) {rule : RootRule}
    (indices : List (Fin head.arity)) (before after : head.Operands)
    (moves : ∀ i, i ∈ indices → ContextSteps rule (before i) (after i))
    (fixed : ∀ i, i ∉ indices → before i = after i) :
    ContextSteps rule (head.build before) (head.build after) := by
  induction indices generalizing before with
  | nil =>
    have equal : before = after := funext fun i => fixed i (by simp)
    subst before
    exact .refl _
  | cons index rest ih =>
    let updated := Operator.replace before index (after index)
    have current := head.replacePaths before index (moves index List.mem_cons_self)
    rw [Operator.replace_original before index] at current
    refine current.trans (ih updated ?_ ?_)
    · intro i remaining
      by_cases same : i = index
      · subst i
        have exact := Operator.replace_same before index (after index)
        change ContextSteps rule (Operator.replace before index (after index) index) (after index)
        rw [exact]
        exact .refl _
      · change ContextSteps rule (Operator.replace before index (after index) i) (after i)
        rw [Operator.replace_other before same]
        exact moves i (List.mem_cons_of_mem _ remaining)
    · intro i outside
      by_cases same : i = index
      · subst i
        exact Operator.replace_same before index (after index)
      · change Operator.replace before index (after index) i = after i
        rw [Operator.replace_other before same]
        exact fixed i (fun member => (List.mem_cons.mp member).elim same outside)

/-- Reduce every operand in its own actual scope, then reassemble
the same written head. The finite traversal includes each whole wall. -/
theorem buildPointwise {scope : RawScope} (head : Operator scope) {rule : RootRule}
    (before after : head.Operands) (moves : ∀ i, ContextSteps rule (before i) (after i)) :
    ContextSteps rule (head.build before) (head.build after) :=
  buildOn head (List.finRange head.arity) before after (fun i _ => moves i)
    (fun _ outside => (outside (List.mem_finRange _)).elim)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw.Operator
