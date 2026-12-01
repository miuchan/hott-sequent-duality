import CubicalHigherRecursionEtaNormalization
import CubicalHigherRecursionEtaConfluence
import CubicalHigherRecursionNormalReindex

namespace NatCubical.HigherRecursion

open BoundSides (CubeSub)
open SimpleFunctions (ReductionPath)

private theorem MixedIrreducible.computational {term : Term Γ d A} (normal : MixedIrreducible term) :
    Irreducible term :=
  fun _ step => normal _ (.inl step)

theorem EtaNormalization.unique {term : Term Γ d A} (left right : EtaNormalization term) :
    left.result = right.result := by
  obtain ⟨_, l, r⟩ := left.reached.confluent right.reached
  exact (ReductionPath.eq_of_normal left.normal l).trans (ReductionPath.eq_of_normal right.normal r).symm

theorem joinWithEta_iff_normalize (first next : Term Γ d A) :
    JoinWithEta first next ↔ first.normalizeWithEta.result = next.normalizeWithEta.result := by
  constructor
  · rintro ⟨join, left, right⟩
    let normal := join.normalizeWithEta
    exact (first.normalizeWithEta.unique ⟨normal.result, left.trans normal.reached, normal.normal⟩).trans
      (next.normalizeWithEta.unique ⟨normal.result, right.trans normal.reached, normal.normal⟩).symm
  · intro same
    exact ⟨first.normalizeWithEta.result, first.normalizeWithEta.reached, same ▸ next.normalizeWithEta.reached⟩

/-- The generated extensional conversion also permits simultaneous
ordinary substitution in equations. -/
inductive ExtensionalConversion : {Γ : List Ty} → {d : Nat} → {A : Ty} →
    Term Γ d A → Term Γ d A → Prop
  | refl (term : Term Γ d A) : ExtensionalConversion term term
  | symm : ExtensionalConversion first next → ExtensionalConversion next first
  | trans : ExtensionalConversion first middle → ExtensionalConversion middle next → ExtensionalConversion first next
  | step : StepWithEta first next → ExtensionalConversion first next
  | subst (env : Environment Γ Δ d) : ExtensionalConversion (first : Term Γ d A) next →
      ExtensionalConversion (first.subst env) (next.subst env)

theorem StepsWithEta.conversion {first next : Term Γ d A} (path : StepsWithEta first next) :
    ExtensionalConversion first next := by
  induction path with
  | refl => exact .refl _
  | more move _ tail => exact .trans (.step move) tail

theorem ExtensionalConversion.joinable {first next : Term Γ d A} (eq : ExtensionalConversion first next) :
    JoinWithEta first next := by
  induction eq with
  | refl => exact ⟨_, .refl _, .refl _⟩
  | symm _ ih =>
    obtain ⟨join, left, right⟩ := ih
    exact ⟨join, right, left⟩
  | trans _ _ leftIH rightIH =>
    obtain ⟨before, left, across⟩ := leftIH
    obtain ⟨after, last, right⟩ := rightIH
    obtain ⟨join, beforeJoin, afterJoin⟩ := across.confluent last
    exact ⟨join, left.trans beforeJoin, right.trans afterJoin⟩
  | step move => exact ⟨_, .single move, .refl _⟩
  | subst env _ ih =>
    obtain ⟨join, left, right⟩ := ih
    exact ⟨join.subst env, left.subst env, right.subst env⟩

theorem joinWithEta_iff_conversion (first next : Term Γ d A) :
    JoinWithEta first next ↔ ExtensionalConversion first next :=
  ⟨fun ⟨_, left, right⟩ => left.conversion.trans right.conversion.symm, ExtensionalConversion.joinable⟩

def checkConversionWithEta (first next : Term Γ d A) : Bool :=
  decide (first.normalizeWithEta.result.print = next.normalizeWithEta.result.print)

/-- Finite code equality decides the generated computational and eta
equations, also when they occur inside substitutions. -/
theorem checkConversionWithEta_iff (first next : Term Γ d A) :
    checkConversionWithEta first next = true ↔ ExtensionalConversion first next := by
  rw [checkConversionWithEta, decide_eq_true_eq,
    Term.print_eq_iff first.normalizeWithEta.normal.computational next.normalizeWithEta.normal.computational]
  exact (joinWithEta_iff_normalize first next).symm.trans (joinWithEta_iff_conversion first next)

private theorem Term.reindex_back (term : Term Γ d A) (normal : Irreducible term)
    (sub : CubeSub d e) (back : CubeSub e d) : (term.reindex sub).reindex back = term :=
  (Term.print_eq_iff ((normal.reindex sub).reindex back) normal).mp (by
    rw [Term.print_reindex, Term.print_reindex])

theorem MixedIrreducible.reindex {term : Term Γ d A} (normal : MixedIrreducible term) (sub : CubeSub d e) :
    MixedIrreducible (term.reindex sub) := by
  intro next step
  let back : CubeSub e d := fun _ => .bottom
  have lifted := step.reindex back
  rw [term.reindex_back normal.computational sub back] at lifted
  exact normal _ lifted

/-- The result, rather than just its conversion class, is preserved by signed reindexing. -/
theorem Term.normalizeWithEta_reindex (term : Term Γ d A) (sub : CubeSub d e) :
    (term.reindex sub).normalizeWithEta.result = term.normalizeWithEta.result.reindex sub := by
  exact (term.reindex sub).normalizeWithEta.unique ⟨term.normalizeWithEta.result.reindex sub,
    term.normalizeWithEta.reached.lift (Term.reindex sub) (fun move => .single (move.reindex sub)),
    term.normalizeWithEta.normal.reindex sub⟩

theorem checkConversionWithEta_reindex (first next : Term Γ d A) (sub : CubeSub d e) :
    checkConversionWithEta (first.reindex sub) (next.reindex sub) = checkConversionWithEta first next := by
  unfold checkConversionWithEta
  rw [first.normalizeWithEta_reindex, next.normalizeWithEta_reindex, Term.print_reindex, Term.print_reindex]

namespace Examples

private def fn : Term [.arrow .nat .nat] 1 (.arrow .nat .nat) := .var .here
private def opened : Term [.arrow .nat .nat] 1 (.arrow .nat .nat) :=
  .lam (.app fn.weaken (.var .here))

private def value : Term [.product .nat .nat] 1 (.product .nat .nat) := .var .here
private def rebuilt : Term [.product .nat .nat] 1 (.product .nat .nat) :=
  .pair (.first value) (.second value)

#guard checkConversionWithEta opened fn
#guard checkConversionWithEta rebuilt value
#guard checkConversionWithEta (.first rebuilt) (.first value)

private def captures : Term [.arrow .nat (.arrow .nat .nat)] 1 (.arrow .nat .nat) :=
  .lam (.app (.app (.var (.there .here)) (.var .here)) (.var .here))

private def constantInput : Term [.arrow .nat (.arrow .nat .nat)] 1 (.arrow .nat .nat) :=
  .app (.var .here) .zero

#guard !checkConversionWithEta captures constantInput

end Examples
end NatCubical.HigherRecursion
