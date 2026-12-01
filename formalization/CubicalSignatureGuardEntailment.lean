import CubicalSignatureComputedGuards

namespace NatCubical.Glue.Sections.PrincipalMatching

open BoundSides (CubeSub)
open LedgerIteration

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C} {scope : DemandScope.{m,m,m} J}

namespace DemandTerm

private theorem positive_comp {middle last : DemandScope.{m,m,m} J}
    (before : DemandSubstitution R scope middle) (after : DemandSubstitution R middle last)
    {i d} (term : DemandTerm R scope i d) :
    (term.substitutePositive before).substitutePositive after =
      term.substitutePositive (fun name => (before name).substitutePositive after) := by
  induction term with
  | var name => rfl
  | restrict sub _ body => exact congrArg (DemandTerm.restrict sub) body
  | project arrow _ body => exact congrArg (DemandTerm.project arrow) body
  | call op _ children => exact congrArg (DemandTerm.call (R := R) op) (funext children)

end DemandTerm

namespace DemandTest

/-- Guard proofs are sorted and preserve definedness. Congruence for a
    constructor needs an existing application row, or a proof of
    definedness built from its actual instantiated domain. -/
inductive Entails (templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R)
    (assumptions : DemandTest R scope → Prop) : DemandTest R scope → Prop
  | hyp {test} : assumptions test → Entails templates assumptions test
  | lexical (slot : scope.Variable) : Entails templates assumptions (.defined (.var slot))
  | leftDefined {i d} {first next : DemandTerm R scope i d} :
      Entails templates assumptions (.equal first next) → Entails templates assumptions (.defined first)
  | rightDefined {i d} {first next : DemandTerm R scope i d} :
      Entails templates assumptions (.equal first next) → Entails templates assumptions (.defined next)
  | reflexive {i d} {term : DemandTerm R scope i d} :
      Entails templates assumptions (.defined term) → Entails templates assumptions (.equal term term)
  | symmetric {i d} {first next : DemandTerm R scope i d} :
      Entails templates assumptions (.equal first next) → Entails templates assumptions (.equal next first)
  | transitive {i d} {first middle next : DemandTerm R scope i d} :
      Entails templates assumptions (.equal first middle) → Entails templates assumptions (.equal middle next) →
      Entails templates assumptions (.equal first next)
  | restrict {i d e} (sub : CubeSub d e) {first next : DemandTerm R scope i d} :
      Entails templates assumptions (.equal first next) →
      Entails templates assumptions (.equal (.restrict sub first) (.restrict sub next))
  | project {i k d} (arrow : J.Hom i k) {first next : DemandTerm R scope i d} :
      Entails templates assumptions (.equal first next) →
      Entails templates assumptions (.equal (.project arrow first) (.project arrow next))
  | application (op : R.Operation) (args : DemandSubstitution R (R.scopeOf op) scope) :
      (∀ slot, Entails templates assumptions (.defined (args slot))) →
      (∀ guard, Entails templates assumptions ((templates.test op guard).substitutePositive args)) →
      Entails templates assumptions (.defined (.call op args))
  | congruence (op : R.Operation) (first next : DemandSubstitution R (R.scopeOf op) scope) :
      Entails templates assumptions (.defined (.call op first)) →
      (∀ slot, Entails templates assumptions (.equal (first slot) (next slot))) →
      Entails templates assumptions (.equal (.call op first) (.call op next))

/-- Entailment is sound in every full functional interpretation of
    the exact constructor domains. -/
theorem Entails.sound {templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R}
    {assumptions : DemandTest R scope → Prop} {Y : Diagram.{m,m,m} J}
    {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y}
    (full : FullTarget records templates) (env : scope.Env Y)
    (valid : ∀ test, assumptions test → test.Holds records env)
    {test : DemandTest R scope} (proof : Entails templates assumptions test) : test.Holds records env := by
  induction proof with
  | hyp datum => exact valid _ datum
  | lexical slot => exact ⟨env slot, .var slot⟩
  | leftDefined _ given =>
    obtain ⟨value, first, _⟩ := given
    exact ⟨value, first⟩
  | rightDefined _ given =>
    obtain ⟨value, _, next⟩ := given
    exact ⟨value, next⟩
  | reflexive _ given =>
    obtain ⟨value, evaluated⟩ := given
    exact ⟨value, evaluated, evaluated⟩
  | symmetric _ given =>
    obtain ⟨value, first, next⟩ := given
    exact ⟨value, next, first⟩
  | transitive _ _ previous following =>
    obtain ⟨value, first, bridge⟩ := previous
    obtain ⟨other, bridgeAgain, next⟩ := following
    have connects := TargetEvaluation.unique records env full.functional _ bridgeAgain bridge
    exact ⟨value, first, connects ▸ next⟩
  | restrict sub _ given =>
    obtain ⟨value, first, next⟩ := given
    exact ⟨_, .restrict sub first, .restrict sub next⟩
  | project arrow _ given =>
    obtain ⟨value, first, next⟩ := given
    exact ⟨_, .project arrow first, .project arrow next⟩
  | application op args _ _ defined guarded =>
    exact DemandTerm.Licensed.evaluate full env (fun _ reading => reading)
      (.call op args (fun slot => .hypothesis (args slot) (defined slot)) guarded)
  | congruence op first next _ _ read agreement =>
    obtain ⟨value, evaluated⟩ := read
    obtain ⟨row, inputs, returns⟩ := TargetEvaluation.inspect records env evaluated
    refine ⟨value, evaluated, returns ▸ DemandTerm.Eval.call next row (fun slot => ?_)⟩
    obtain ⟨earlier, fromEarlier, fromNext⟩ := agreement slot
    have same := TargetEvaluation.unique records env full.functional _ fromEarlier (inputs slot)
    exact same ▸ fromNext

private theorem positive_comp {middle last : DemandScope.{m,m,m} J}
    (before : DemandSubstitution R scope middle) (after : DemandSubstitution R middle last)
    (test : DemandTest R scope) :
    (test.substitutePositive before).substitutePositive after =
      test.substitutePositive (fun name => (before name).substitutePositive after) := by
  cases test with
  | defined term => exact congrArg DemandTest.defined (term.positive_comp before after)
  | equal left right =>
    simp only [DemandTest.substitutePositive, DemandTerm.positive_comp]

/-- Simultaneous substitution preserves every guard proof when the
    replacement expressions are defined and the written premises
    have proofs in the new scope. -/
theorem Entails.substitute {templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R}
    {assumptions : DemandTest R scope → Prop} {target : DemandScope.{m,m,m} J}
    {newAssumptions : DemandTest R target → Prop} (entries : DemandSubstitution R scope target)
    (defined : ∀ name, Entails templates newAssumptions (.defined (entries name)))
    (available : ∀ old, assumptions old → Entails templates newAssumptions (old.substitutePositive entries))
    {test : DemandTest R scope} (proof : Entails templates assumptions test) :
    Entails templates newAssumptions (test.substitutePositive entries) := by
  induction proof with
  | hyp datum => exact available _ datum
  | lexical slot => exact defined slot
  | leftDefined _ prev => exact .leftDefined prev
  | rightDefined _ prev => exact .rightDefined prev
  | reflexive _ prev => exact .reflexive prev
  | symmetric _ prev => exact .symmetric prev
  | transitive _ _ first next => exact .transitive first next
  | restrict sub _ prev => exact .restrict sub prev
  | project arrow _ prev => exact .project arrow prev
  | application op args _ _ known guards =>
    refine .application op (fun slot => (args slot).substitutePositive entries) known ?_
    intro guard
    rw [← positive_comp args entries]
    exact guards guard
  | congruence op first next _ _ read equals =>
    exact .congruence op (fun slot => (first slot).substitutePositive entries)
      (fun slot => (next slot).substitutePositive entries) read equals

/-- Reversal leaves a definedness test unchanged and reverses the
    sides of an equality. Its inverse is itself. -/
def reverse : DemandTest R scope → DemandTest R scope
  | .defined term => .defined term
  | .equal first next => .equal next first

def FromSymmetric (assumptions : DemandTest R scope → Prop) (test : DemandTest R scope) : Prop :=
  assumptions test ∨ assumptions test.reverse

theorem FromSymmetric.entails {templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R}
    {assumptions : DemandTest R scope → Prop} {test : DemandTest R scope}
    (proved : FromSymmetric assumptions test) : Entails templates assumptions test := by
  rcases proved with written | reversed
  · exact .hyp written
  · cases test with
    | defined term => exact .hyp reversed
    | equal first next => exact .symmetric (.hyp reversed)

def decideSymmetric (assumptions : DemandTest R scope → Prop)
    (lookup : ∀ test, Decidable (assumptions test)) (test : DemandTest R scope) :
    Decidable (FromSymmetric assumptions test) :=
  letI _direct := lookup test
  letI _reverse := lookup test.reverse
  inferInstanceAs (Decidable (_ ∨ _))

end DemandTest

end NatCubical.Glue.Sections.PrincipalMatching
