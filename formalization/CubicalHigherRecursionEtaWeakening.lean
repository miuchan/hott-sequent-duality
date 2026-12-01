import CubicalHigherRecursionEtaSubstitution
import CubicalHigherRecursionSupport

namespace NatCubical.HigherRecursion

open Glue.Sections

private theorem Step.subst_agrees {source target : Term Γ d A} (move : Step source target) :
    ∀ (left right : Environment Γ Δ d), source.subst left = source.subst right →
      target.subst left = target.subst right := by
  induction move generalizing Δ with
  | beta body argument =>
    intro left right same
    have fields := Term.app.inj same
    have bodies := Term.lam.inj (eq_of_heq fields.2.1)
    rw [beta_subst, beta_subst, bodies, eq_of_heq fields.2.2]
  | firstCut first second =>
    intro left right same
    exact (Term.pair.inj (eq_of_heq (Term.first.inj same).2)).1
  | secondCut first second =>
    intro left right same
    exact (Term.pair.inj (eq_of_heq (Term.second.inj same).2)).2
  | zeroCut z method =>
    intro left right same
    exact (Term.eliminate.inj same).2.1
  | successorCut n z method =>
    intro left right same
    have fields := Term.eliminate.inj same
    change successorContract _ _ _ = successorContract _ _ _
    rw [Term.succ.inj fields.1, fields.2.1, fields.2.2]
  | annotation code checked args =>
    intro left right same
    rw [Term.ofAffine_subst, Term.ofAffine_subst, eq_of_heq (Term.annotated.inj same).2.2]
  | lam _ ih =>
    intro left right same
    exact congrArg Term.lam (ih left.lift right.lift (Term.lam.inj same))
  | appFun argument _ ih =>
    intro left right same
    have fields := Term.app.inj same
    change Term.app _ _ = Term.app _ _
    rw [(ih left right (eq_of_heq fields.2.1)), (eq_of_heq fields.2.2)]
  | appArg function _ ih =>
    intro left right same
    have fields := Term.app.inj same
    change Term.app _ _ = Term.app _ _
    rw [(eq_of_heq fields.2.1), (ih left right (eq_of_heq fields.2.2))]
  | pairLeft other _ ih =>
    intro left right same
    have fields := Term.pair.inj same
    change Term.pair _ _ = Term.pair _ _
    rw [(ih left right fields.1), fields.2]
  | pairRight other _ ih =>
    intro left right same
    have fields := Term.pair.inj same
    change Term.pair _ _ = Term.pair _ _
    rw [fields.1, (ih left right fields.2)]
  | firstArg _ ih =>
    intro left right same
    exact congrArg Term.first (ih left right (eq_of_heq (Term.first.inj same).2))
  | secondArg _ ih =>
    intro left right same
    exact congrArg Term.second (ih left right (eq_of_heq (Term.second.inj same).2))
  | succ _ ih =>
    intro left right same
    exact congrArg Term.succ (ih left right (Term.succ.inj same))
  | eliminateInput z method _ ih =>
    intro left right same
    have fields := Term.eliminate.inj same
    change Term.eliminate _ _ _ = Term.eliminate _ _ _
    rw [ih left right fields.1, fields.2.1, fields.2.2]
  | eliminateZero input method _ ih =>
    intro left right same
    have fields := Term.eliminate.inj same
    change Term.eliminate _ _ _ = Term.eliminate _ _ _
    rw [fields.1, ih left right fields.2.1, fields.2.2]
  | eliminateMethod input z _ ih =>
    intro left right same
    have fields := Term.eliminate.inj same
    change Term.eliminate _ _ _ = Term.eliminate _ _ _
    rw [fields.1, fields.2.1, ih left right fields.2.2]
  | annotatedArg code checked args index _ ih =>
    intro left right same
    have fields := eq_of_heq (Term.annotated.inj same).2.2
    simp only [Term.subst]
    apply congrArg (Term.annotated code checked)
    funext i
    have field : (args i).subst left = (args i).subst right := congrFun fields i
    by_cases atIndex : i = index
    · subst i
      simpa [updateArg] using ih left right field
    · simpa [updateArg, atIndex] using field

private theorem EtaStep.subst_agrees {source target : Term Γ d A} (move : EtaStep source target) :
    ∀ (left right : Environment Γ Δ d), source.subst left = source.subst right →
      target.subst left = target.subst right := by
  induction move generalizing Δ with
  | function term =>
    intro left right same
    have fields := Term.app.inj (Term.lam.inj same)
    have weakened := eq_of_heq fields.2.1
    rw [Term.subst_weaken, Term.subst_weaken] at weakened
    have follows := congrArg Term.strengthen weakened
    simpa only [Term.strengthen_weaken, Option.some.injEq] using follows
  | product term =>
    intro left right same
    exact eq_of_heq (Term.first.inj (Term.pair.inj same).1).2
  | lam _ ih =>
    intro left right same
    exact congrArg Term.lam (ih left.lift right.lift (Term.lam.inj same))
  | appFun argument _ ih =>
    intro left right same
    have fields := Term.app.inj same
    change Term.app _ _ = Term.app _ _
    rw [(ih left right (eq_of_heq fields.2.1)), (eq_of_heq fields.2.2)]
  | appArg function _ ih =>
    intro left right same
    have fields := Term.app.inj same
    change Term.app _ _ = Term.app _ _
    rw [(eq_of_heq fields.2.1), (ih left right (eq_of_heq fields.2.2))]
  | pairLeft other _ ih =>
    intro left right same
    have fields := Term.pair.inj same
    change Term.pair _ _ = Term.pair _ _
    rw [(ih left right fields.1), fields.2]
  | pairRight other _ ih =>
    intro left right same
    have fields := Term.pair.inj same
    change Term.pair _ _ = Term.pair _ _
    rw [fields.1, (ih left right fields.2)]
  | firstArg _ ih =>
    intro left right same
    exact congrArg Term.first (ih left right (eq_of_heq (Term.first.inj same).2))
  | secondArg _ ih =>
    intro left right same
    exact congrArg Term.second (ih left right (eq_of_heq (Term.second.inj same).2))
  | succ _ ih =>
    intro left right same
    exact congrArg Term.succ (ih left right (Term.succ.inj same))
  | eliminateInput z method _ ih =>
    intro left right same
    have fields := Term.eliminate.inj same
    change Term.eliminate _ _ _ = Term.eliminate _ _ _
    rw [ih left right fields.1, fields.2.1, fields.2.2]
  | eliminateZero input method _ ih =>
    intro left right same
    have fields := Term.eliminate.inj same
    change Term.eliminate _ _ _ = Term.eliminate _ _ _
    rw [fields.1, ih left right fields.2.1, fields.2.2]
  | eliminateMethod input z _ ih =>
    intro left right same
    have fields := Term.eliminate.inj same
    change Term.eliminate _ _ _ = Term.eliminate _ _ _
    rw [fields.1, fields.2.1, ih left right fields.2.2]
  | annotatedArg code checked args index _ ih =>
    intro left right same
    have fields := eq_of_heq (Term.annotated.inj same).2.2
    simp only [Term.subst]
    apply congrArg (Term.annotated code checked)
    funext i
    have field : (args i).subst left = (args i).subst right := congrFun fields i
    by_cases atIndex : i = index
    · subst i
      simpa [updateArg] using ih left right field
    · simpa [updateArg, atIndex] using field

private def inhabitant (type : Ty) : Term Γ d type :=
  match type with
  | .nat => .zero
  | .arrow _ output => .lam (inhabitant output)
  | .product left right => .pair (inhabitant left) (inhabitant right)

/-- A step leaving a weakened term cannot introduce the omitted name.
The retraction substitutes a closed inhabitant; the agreement lemma
shows that resetting the unused name also fixes the reduct. -/
theorem StepWithEta.reflect_weaken {term : Term Γ d A} {next : Term (B :: Γ) d A}
    (move : StepWithEta term.weaken next) :
    ∃ candidate, StepWithEta term candidate ∧ candidate.weaken = next := by
  let retract : Environment (B :: Γ) Γ d := Environment.single (inhabitant B)
  let reset : Environment (B :: Γ) (B :: Γ) d := fun {_} name => (retract name).weaken
  have retractSource : term.weaken.subst retract = term := by
    rw [Term.weaken, Term.subst_rename]
    exact term.subst_identity
  have sourceAgrees : term.weaken.subst reset = term.weaken.subst Environment.identity := by
    change term.weaken.subst (fun {_} name => (retract name).rename Var.there) = _
    rw [← Term.rename_subst, retractSource, Term.subst_identity]
    rfl
  have targetAgrees : next.subst reset = next.subst Environment.identity :=
    move.elim (fun cut => cut.subst_agrees reset Environment.identity sourceAgrees)
      (fun extensional => extensional.subst_agrees reset Environment.identity sourceAgrees)
  refine ⟨next.subst retract, ?_, ?_⟩
  · simpa only [retractSource] using move.subst retract
  · rw [Term.weaken, Term.rename_subst]
    exact targetAgrees.trans next.subst_identity

end NatCubical.HigherRecursion
