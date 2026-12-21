import CubicalSignatureNativePrefixDirectedRecursiveCells
import CubicalSignatureNativePrefixRecursiveCellAcyclic

namespace NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower.Directed

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativePrefixCellAttachment (seed)
open PrincipalMatching (DirectedStages)
open SignatureNativePrefixDirectedSlice (Chain)
open SignatureNativePrefixRecursiveCellAcyclic (WeakClass Laws IsPushout attaching_weak guardChange_mono)

universe u

noncomputable section

/-- Exact ambient weak-equivalence laws used by a relative transfinite
    attachment. Directed unions concern the degreewise mono chains. -/
structure WeakLaws (weak : WeakClass.{u}) where
  step : Laws weak
  identity : ∀ X : Context.{u}, weak (Map.identityMap X)
  compose : ∀ {X Y Z : Context.{u}} (f : Map X Y) (g : Map Y Z), weak f → weak g → weak (f.thenMap g)
  directed : ∀ {I : DirectedStages.{u}} (chain : Chain.{u,u+1} I),
    (∀ {a b} (step : I.reaches a b), Mono (chain.advance step)) →
    (∀ {a b} (step : I.reaches a b), weak (chain.advance step)) →
    ∀ a, weak (chain.inclusion a)

variable {A : Context.{u}} {I : DirectedStages.{u}} {theory : Signature A} {weak : WeakClass.{u}}
  (laws : WeakLaws weak) (past : History theory I)

/-- The incoming part of a directed relative tower retains both weak
    carrier maps and the individual weak cellular inclusions. -/
structure WeakStages (weak : WeakClass.{u}) (past : History theory I) : Prop where
  includes : ∀ a, weak (past.stages a).inclusion.val
  before : ∀ {a b} (step : I.reaches a b), weak (past.advance step).before.val
  after : ∀ {a b} (step : I.reaches a b), weak (past.advance step).after.val

variable (tested : WeakStages weak past)

include laws tested in
theorem afterLeg_weak (a : I.Stage) : weak (past.after.leg a).val :=
  laws.directed past.after.chain (fun step => (past.advance step).monoAfter) (fun step => tested.after step) a

include laws tested in
theorem retained_weak (a : I.Stage) : weak (past.retained.leg a).val :=
  laws.compose _ _ (tested.includes a) (afterLeg_weak laws past tested a)

variable (stable : SignatureNativePrefixRecursiveCellAcyclic.Preserves theory weak)

include laws tested stable in
private theorem input_old_weak (a : I.Stage) :
    weak ((past.before.map theory.input).leg a).val :=
  laws.directed (past.before.map theory.input).chain
    (fun step => theory.input_mono _ (past.advance step).monoBefore)
    (fun step => stable.input _ (past.advance step).monoBefore (tested.before step)) a

include laws tested stable in
private theorem guard_old_weak (a : I.Stage) :
    weak ((past.before.map theory.guard).leg a).val :=
  laws.directed (past.before.map theory.guard).chain
    (fun step => guardChange_mono _ (past.advance step).monoBefore)
    (fun step => stable.guard _ (past.advance step).monoBefore (tested.before step)) a

include laws tested stable in
private theorem input_to_limit_weak : weak past.evaluatedInputs.factor.val :=
  laws.step.cancelLeft ((past.before.map theory.input).leg I.start).val past.evaluatedInputs.factor.val
    (input_old_weak laws past tested stable I.start)
    ((past.evaluatedInputs.reads I.start).symm ▸ stable.input _ (past.retained_mono I.start)
      (retained_weak laws past tested I.start))

include laws tested stable in
private theorem guard_to_limit_weak : weak past.evaluatedGuards.factor.val :=
  laws.step.cancelLeft ((past.before.map theory.guard).leg I.start).val past.evaluatedGuards.factor.val
    (guard_old_weak laws past tested stable I.start)
    ((past.evaluatedGuards.reads I.start).symm ▸ stable.guard _ (past.retained_mono I.start)
      (retained_weak laws past tested I.start))

private abbrev inclusion :=
  SignatureNativePrefixRecursiveCellStep.inclusion (theory.includeGuard past.accumulated).val past.evaluatedInputs.factor.val
    past.evaluatedGuards.factor.val past.guardedInput.factor.val past.overlap_square

private abbrev assigned :=
  SignatureNativePrefixRecursiveCellStep.assigned past.evaluatedGuards.factor.val past.guardedInput.factor.val
    (theory.boundary past.accumulated).val past.oldOperations.factor.val past.operations_agree

include laws tested stable in
/-- Even at a cut where the arity is discontinuous, its actual
    accumulating input and guard maps are weak by cancellation.
    The next attaching union and carrier inclusion are then test-trivial. -/
theorem attach_weak : weak past.attach.inclusion.val := by
  have unionWeak : weak (inclusion past) :=
    attaching_weak laws.step (theory.includeGuard past.accumulated).val past.evaluatedInputs.factor.val
      past.evaluatedGuards.factor.val past.guardedInput.factor.val past.overlap_square
      (past.evaluatedGuards.factor_mono (fun a => guardChange_mono _ (past.retained_mono a)))
      (guard_to_limit_weak laws past tested stable) (input_to_limit_weak laws past tested stable)
  exact laws.step.pushout (IsPushout.literal (inclusion past) (assigned past))
    (SignatureNativePrefixRecursiveCellStep.inclusion_mono
      (theory.includeGuard past.accumulated).val past.evaluatedInputs.factor.val past.evaluatedGuards.factor.val
      past.guardedInput.factor.val past.overlap_square (theory.guard_mono past.accumulated)
      (past.evaluatedInputs.factor_mono (fun a => theory.input_mono _ (past.retained_mono a))) past.complete_overlap)
    unionWeak

include laws tested in
theorem include_before_weak (a : I.Stage) : weak (past.includeStage a).before.val :=
  retained_weak laws past tested a

include laws tested stable in
theorem include_after_weak (a : I.Stage) : weak (past.includeStage a).after.val :=
  laws.compose _ _ (afterLeg_weak laws past tested a) (attach_weak laws past tested stable)

end
end NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower.Directed
