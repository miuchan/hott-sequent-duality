import CubicalNativeContextualPathComputation

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open FormationCompiler (Comparison Derivation)
open NativeJudgement (CompatibleStep RuleTree tree)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath ReductionJoin)
open DependentPaths (Ambient Interval computedEndpoints line)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}

private def pathIntro (proof : NativeJudgement mode s a) : Bool :=
  match proof with
  | .path _ => true
  | _ => false

private def mayCompute :
    {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} → {A : Small c} → {a : Section A} →
      NativeJudgement mode s a → Bool
  | _, _, _, _, _, .supplied .. | _, _, _, _, _, .variable .. => false
  | _, _, _, _, _, .path child | _, _, _, _, _, .convert _ _ child
  | _, _, _, _, _, .substitute _ _ child => mayCompute child
  | _, _, _, _, _, .pathApply _ _ child _ => pathIntro child || mayCompute child
  | _, _, _, _, _, _ => true

private theorem ComputedPathBeta.hasHead {first next : NativeCutProof s} (step : ComputedPathBeta first next) :
    mayCompute first.proof = true := by
  cases step
  rfl

private theorem CompatibleStep.mayCompute {first next : NativeJudgement true s a}
    (step : CompatibleStep computedPathRoots first next) : mayCompute first = true := by
  induction step
  case root move => exact ComputedPathBeta.hasHead move
  case pathApply form data position nested ih =>
    exact Bool.or_eq_true_iff.mpr (.inr ih)
  all_goals first | rfl | assumption

private theorem pathIntro_allowCuts (proof : NativeJudgement false s a) :
    pathIntro proof.allowCuts = pathIntro proof := by
  cases proof with
  | substitute impossible => contradiction
  | _ => rfl

private theorem mayCompute_allowCuts_aux (proof : NativeJudgement mode s a) :
    ∀ disabled : mode = false,
      mayCompute (disabled ▸ proof : NativeJudgement false s a).allowCuts = mayCompute proof := by
  induction proof <;> intro disabled <;> try subst mode
  all_goals try contradiction
  all_goals simp_all only [NativeJudgement.allowCuts, mayCompute, pathIntro_allowCuts]

private theorem mayCompute_allowCuts (proof : NativeJudgement false s a) :
    mayCompute proof.allowCuts = mayCompute proof :=
  mayCompute_allowCuts_aux proof rfl

private theorem mayCompute_small_tree (proof : NativeJudgement mode s a) :
    (proof.tree = .node .leaf [] → mayCompute proof = false) ∧
    (proof.tree = .node .path [.node .leaf []] → mayCompute proof = false) := by
  induction proof
  case path premise ih =>
    constructor
    · intro impossible
      cases impossible
    · intro same
      exact ih.1 ((List.cons.inj (RuleTree.node.inj same).2).1)
  all_goals simp_all [tree, mayCompute]

private theorem mayCompute_cast {first next : Section A} (same : first = next)
    (proof : NativeJudgement mode s first) :
    mayCompute (same ▸ proof : NativeJudgement mode s next) = mayCompute proof := by
  subst next
  rfl

private theorem mayCompute_finish {old : Presheaf.{0}} {source : Small old} {change : Map c old}
    (comparison : Comparison A source change) {original : Section source}
    (form : Derivation old source) (built : NativeJudgement false s a)
    (agrees : Section.Compares comparison original a) :
    mayCompute (NativeJudgement.finish comparison form built agrees) = mayCompute built := by
  unfold NativeJudgement.finish
  rw [mayCompute_cast]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem pulled_supplied_path_is_masked {ambient : Ambient c} (form : Derivation _ ambient)
    (value : Section ambient) (position : Map c Interval) {new : Presheaf.{0}}
    (target : Telescope new count) (change : Map new c) :
    mayCompute ((NativeJudgement.pathApply (scope := s) (cuts := false) form (line (computedEndpoints value))
      (.path (.supplied form value)) position).eliminateAlong target change) = false := by
  rw [NativeJudgement.eliminateAlong]
  unfold NativeJudgement.pullPathApply
  rw [mayCompute_finish]
  · change mayCompute ((NativeJudgement.path (.supplied form value) : NativeJudgement false s _).eliminateAlong target change) = false
    apply (mayCompute_small_tree _).2
    rw [NativeJudgement.eliminateAlong_tree]
    rfl
  · exact DependentPaths.substitute_application _ _ _ _ (CutFreeJudgement.localize_compares _ _) _


private theorem compatible_index {roots : NativeJudgement.RootRelation} {first next : NativeCutProof s}
    (move : Compatible roots first next) :
    ∃ result : NativeJudgement true s first.member,
      next = ⟨first.type, first.member, result⟩ ∧ CompatibleStep roots first.proof result := by
  cases move with
  | atProof step => exact ⟨_, rfl, step⟩

private theorem packed_mayCompute {first next : NativeCutProof s}
    (step : Compatible computedPathRoots first next) : mayCompute first.proof = true := by
  cases step with
  | atProof move => exact CompatibleStep.mayCompute move

private theorem structural_decreases_count {first next : NativeCutProof s} (step : Step first next) :
    next.proof.explicitCuts < first.proof.explicitCuts := by
  cases step with
  | atProof move => exact move.decreases

private theorem structural_preserves_tree {first next : NativeCutProof s} (step : Step first next) :
    first.proof.tree = next.proof.tree := by
  cases step with
  | atProof move => exact move.tree_eq

private theorem contextual_path_tree_le {first next : NativeCutProof s}
    (path : ReductionPath ContextualPathComputation first next) :
    sizeOf next.proof.tree ≤ sizeOf first.proof.tree := by
  induction path with
  | refl => exact Nat.le_refl _
  | more edge _ remaining =>
    refine Nat.le_trans remaining ?_
    rcases edge with structural | computed
    · exact (structural_preserves_tree structural) ▸ Nat.le_refl _
    · exact Nat.le_of_lt (computed.decreases_tree computedPathRoots_decreasesTree)

/-- Structural contraction across a visible computed Path β redex can
mask the head with its own certified conversion. Reducing β first
spends those Path constructors, and the blocked structural branch
has no common reduct with that smaller proof. -/
theorem suppliedPath_underCut_nonjoinable {new : Presheaf.{0}} (target : Telescope new count)
    {change : Map new c} (outer : MixedSubstitution.Code new s change)
    {ambient : Ambient c} (form : Derivation _ ambient) (value : Section ambient)
    (position : Map c Interval) :
    let body := NativeJudgement.supplied (scope := s.dimension) (cuts := false) form value
    let redex := NativeJudgement.pathApply form (line (computedEndpoints value)) (.path body) position
    let source : NativeCutProof target := ⟨_, _, NativeJudgement.substitute rfl outer redex.allowCuts⟩
    let structural : NativeCutProof target := ⟨_, _, (redex.eliminateAlong target change).allowCuts⟩
    ∃ beta : NativeCutProof target,
      ContextualPathComputation source structural ∧ ContextualPathComputation source beta ∧
        ¬ ReductionJoin ContextualPathComputation structural beta := by
  intro body redex source structural
  let code := MixedSubstitution.Code.dimension (MixedSubstitution.Code.factor s (Map.identityMap c)) position
  let step : ComputedPathBeta (computedPathRedex body position) (computedPathCut body code) :=
    .contract body position code
  obtain ⟨result, _, betaStep⟩ := compatible_index step.compatible
  let beta : NativeCutProof target := ⟨_, _, NativeJudgement.substitute rfl outer result⟩
  have structuralStep : Step source structural := .atProof (.contract outer redex)
  have compute : Compatible computedPathRoots source beta :=
    .atProof (.underCut outer betaStep)
  refine ⟨beta, .inl structuralStep, .inr compute, ?_⟩
  have terminal : ∀ next, ¬ ContextualPathComputation structural next := by
    intro next move
    rcases move with structuralMove | computeMove
    · have zero : structural.proof.explicitCuts = 0 := NativeJudgement.allowCuts_count _
      have smaller := structural_decreases_count structuralMove
      omega
    · have none : mayCompute structural.proof = false :=
        (mayCompute_allowCuts _).trans (pulled_supplied_path_is_masked (s := s) form value position target change)
      exact Bool.noConfusion ((packed_mayCompute computeMove).symm.trans none)
  have smaller := compute.decreases_tree computedPathRoots_decreasesTree
  rw [structural_preserves_tree structuralStep] at smaller
  rintro ⟨joined, fromStructural, fromBeta⟩
  have same := fromStructural.eq_of_normal terminal
  subst joined
  exact (Nat.not_lt_of_ge (contextual_path_tree_le fromBeta)) smaller


end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof
