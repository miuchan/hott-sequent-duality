import CubicalNativeContextualIdentityErasure
import CubicalNativeBoundarySpecializationReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open DependentPaths (Ambient BoundaryMatches Endpoints endpointPosition endpointSite)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {c : Presheaf.{0}} {s : Telescope c n}

/-- The two declared Path computations refer to one literal checked
line, the same endpoint table, and the actual endpoint substitution. -/
structure DeclaredEndpointFork (s : Telescope c n) where
  family : Ambient c
  value : Section family
  ends : Endpoints family
  body : NativeJudgement false s.dimension value
  boundary : ∀ side, NativeJudgement false s (ends side)
  fit : BoundaryMatches value ends
  side : Bool
  exactEndpoint : (boundary side).formation = .pull body.formation (endpointSite c side)
  code : MixedSubstitution.Code c s.dimension (endpointSite c side)

namespace DeclaredEndpointFork

variable (fork : DeclaredEndpointFork s)

def redex : NativeCutProof s :=
  declaredPathRedex fork.boundary fork.body fork.fit (endpointPosition c fork.side)

def cut : NativeCutProof s := computedPathCut fork.body fork.code

def beta : NativeCutProof s :=
  ⟨_, _, (fork.body.eliminateAlong s (endpointSite c fork.side)).allowCuts⟩

def endpoint : NativeCutProof s := ⟨_, fork.ends fork.side, (fork.boundary fork.side).allowCuts⟩

theorem beta_step : DeclaredPathRoot fork.redex fork.cut :=
  .beta fork.boundary fork.body fork.fit _ fork.code

theorem endpoint_step : DeclaredPathRoot fork.redex fork.endpoint :=
  .endpoint fork.boundary fork.body fork.fit fork.side fork.exactEndpoint

theorem discharge : Step fork.cut fork.beta := .atProof (.contract fork.code fork.body)

theorem beta_branch : ReductionPath (ContextualComputation specializedBoundaryRoots) fork.redex fork.beta :=
  .more (repairedBoundary_in_specialized (boundaryComputation_in_repaired
    (boundaryComputation_of_principal fork.beta_step.contextual))) (.single (.inl fork.discharge))

theorem endpoint_branch : ReductionPath (ContextualComputation specializedBoundaryRoots) fork.redex fork.endpoint :=
  .single (repairedBoundary_in_specialized (boundaryComputation_in_repaired
    (boundaryComputation_of_principal fork.endpoint_step.contextual)))

/-- Select an orientation of the witnessed fork. The Boolean chooses
which of the two actual reducts is the source of the replay. -/
def branch (isBeta : Bool) : NativeCutProof s := if isBeta then fork.beta else fork.endpoint

theorem branch_path (isBeta : Bool) :
    ReductionPath (ContextualComputation specializedBoundaryRoots) fork.redex (fork.branch isBeta) := by
  cases isBeta
  · exact fork.endpoint_branch
  · exact fork.beta_branch

theorem branch_same_inferred (isBeta : Bool) :
    fork.redex.inferredMember = (fork.branch isBeta).inferredMember := by
  cases isBeta
  · exact fork.endpoint_step.preserves_inferredMember
  · exact fork.beta_step.preserves_inferredMember.trans
      (repairedBoundaryComputation_preserves_inferredMember (.inl fork.discharge))

theorem branch_cutFree (isBeta : Bool) : (fork.branch isBeta).proof.explicitCuts = 0 := by
  cases isBeta <;> exact NativeJudgement.allowCuts_count _

end DeclaredEndpointFork

/-- The larger logical branch contracts to the smaller branch of an
actual declared Path fork. It may retain any required conversions. -/
inductive EndpointTreeReplay : NativeCutProof s → NativeCutProof s → Prop where
  | witnessed (fork : DeclaredEndpointFork s) (fromBeta : Bool)
      (smaller : sizeOf (fork.branch (!fromBeta)).proof.tree < sizeOf (fork.branch fromBeta).proof.tree) :
      EndpointTreeReplay (fork.branch fromBeta) (fork.branch (!fromBeta))

/-- For equal logical tree sizes, the same witnessed orientation deletes
conversions while retaining the precise formation. -/
inductive EndpointConversionReplay : NativeCutProof s → NativeCutProof s → Prop where
  | witnessed (fork : DeclaredEndpointFork s) (fromBeta : Bool)
      (sameSize : sizeOf (fork.branch fromBeta).proof.tree = sizeOf (fork.branch (!fromBeta)).proof.tree)
      (smaller : (fork.branch (!fromBeta)).proof.conversionCount < (fork.branch fromBeta).proof.conversionCount) :
      EndpointConversionReplay (fork.branch fromBeta) (fork.branch (!fromBeta))

theorem EndpointTreeReplay.preserves_inferredMember {first next : NativeCutProof s}
    (move : EndpointTreeReplay first next) : first.inferredMember = next.inferredMember := by
  cases move with
  | witnessed fork direction smaller =>
    exact (fork.branch_same_inferred direction).symm.trans (fork.branch_same_inferred (!direction))

theorem EndpointConversionReplay.preserves_inferredMember {first next : NativeCutProof s}
    (move : EndpointConversionReplay first next) : first.inferredMember = next.inferredMember := by
  cases move with
  | witnessed fork direction sameTree smaller =>
    exact (fork.branch_same_inferred direction).symm.trans (fork.branch_same_inferred (!direction))

theorem EndpointTreeReplay.treeSize_lt {first next : NativeCutProof s} (move : EndpointTreeReplay first next) :
    sizeOf next.proof.tree < sizeOf first.proof.tree := by
  cases move with
  | witnessed _ _ smaller => exact smaller

theorem EndpointConversionReplay.invariants {first next : NativeCutProof s}
    (move : EndpointConversionReplay first next) :
    sizeOf first.proof.tree = sizeOf next.proof.tree ∧ first.proof.explicitCuts = next.proof.explicitCuts ∧
      next.proof.conversionCount < first.proof.conversionCount := by
  cases move with
  | witnessed fork direction sameTree smaller =>
    exact ⟨sameTree, (fork.branch_cutFree direction).trans (fork.branch_cutFree (!direction)).symm, smaller⟩

theorem EndpointTreeReplay.witnessed_span {first next : NativeCutProof s} (move : EndpointTreeReplay first next) :
    ∃ source, ReductionPath (ContextualComputation specializedBoundaryRoots) source first ∧
      ReductionPath (ContextualComputation specializedBoundaryRoots) source next := by
  cases move with
  | witnessed fork direction _ => exact ⟨fork.redex, fork.branch_path direction, fork.branch_path (!direction)⟩

theorem EndpointConversionReplay.witnessed_span {first next : NativeCutProof s}
    (move : EndpointConversionReplay first next) :
    ∃ source, ReductionPath (ContextualComputation specializedBoundaryRoots) source first ∧
      ReductionPath (ContextualComputation specializedBoundaryRoots) source next := by
  cases move with
  | witnessed fork direction _ _ => exact ⟨fork.redex, fork.branch_path direction, fork.branch_path (!direction)⟩

private theorem path_preserves_inferredMember {core : NativeJudgement.RootRelation}
    (sound : core.PreservesFormation) {first next : NativeCutProof s}
    (path : ReductionPath (ContextualComputation core) first next) : first.inferredMember = next.inferredMember := by
  induction path with
  | refl => rfl
  | more move _ ih => exact (contextualComputation_preserves_inferredMember sound move).trans ih

/-- Lift an actual packed common-predecessor certificate through all
typed proof positions. Full inferred equality recovers the dependent
type and section of the predecessor. -/
theorem PackedRoots.lift_root_span (roots : PackedRoots)
    {core : NativeJudgement.RootRelation} (sound : core.PreservesFormation)
    (witnessed : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {first next : NativeCutProof s},
      roots.moves first next → ∃ source, ReductionPath (ContextualComputation core) source first ∧
        ReductionPath (ContextualComputation core) source next)
    {first next : NativeCutProof s} (move : Compatible roots.align first next) :
    ∃ source, ReductionPath (ContextualComputation core) source first ∧
      ReductionPath (ContextualComputation core) source next := by
  cases move with
  | atProof step =>
    have typedSpan {ctx : Presheaf.{0}} {n : Nat} {site : Telescope ctx n} {type : Small ctx} {member : Section type}
        {first next : NativeJudgement true site member} (edge : roots.align.moves first next) :
        NativeJudgement.ProofSpan (NativeJudgement.innermostCutRoots.union core) first next := by
      obtain ⟨⟨oldType, oldMember, source⟩, left, right⟩ := witnessed edge
      have same := path_preserves_inferredMember sound left
      obtain ⟨types, members, _⟩ := InferredMember.mk.inj same
      change oldType = type at types
      subst oldType
      have sections : oldMember = member := eq_of_heq members
      subst oldMember
      exact ⟨source, contextualComputation_path_atProof_iff.mp left, contextualComputation_path_atProof_iff.mp right⟩
    obtain ⟨source, left, right⟩ := NativeJudgement.compatibleStep_span typedSpan step
    exact ⟨⟨_, _, source⟩, contextualComputation_path_atProof_iff.mpr left, contextualComputation_path_atProof_iff.mpr right⟩

def endpointTreePackedRoots : PackedRoots := ⟨EndpointTreeReplay⟩

def endpointConversionPackedRoots : PackedRoots := ⟨EndpointConversionReplay⟩

def declaredEndpointComputationRoots : NativeJudgement.RootRelation :=
  specializedBoundaryRoots.union (boundaryPrincipalSpecializationPackedRoots.align.union endpointTreePackedRoots.align)

def declaredEndpointCleanupRoots : NativeJudgement.RootRelation :=
  identityRoots.union endpointConversionPackedRoots.align

abbrev WithDeclaredEndpointReplay (first next : NativeCutProof s) : Prop :=
  ContextualComputation declaredEndpointComputationRoots first next ∨ Compatible declaredEndpointCleanupRoots first next

theorem EndpointTreeReplay.contextual {first next : NativeCutProof s} (move : EndpointTreeReplay first next) :
    WithDeclaredEndpointReplay first next :=
  .inl (.inr ((endpointTreePackedRoots.compatible move move.preserves_inferredMember).weakenRoots
    (larger := declaredEndpointComputationRoots) (fun edge => .inr (.inr edge))))

theorem EndpointConversionReplay.contextual {first next : NativeCutProof s} (move : EndpointConversionReplay first next) :
    WithDeclaredEndpointReplay first next :=
  .inr ((endpointConversionPackedRoots.compatible move move.preserves_inferredMember).weakenRoots
    (larger := declaredEndpointCleanupRoots) Or.inr)

theorem include_old_endpoint_computation {first next : NativeCutProof s}
    (move : RepairedBoundaryWithIdentity first next) : WithDeclaredEndpointReplay first next :=
  move.imp (fun before => before.imp id
    (fun proof => proof.weakenRoots (larger := declaredEndpointComputationRoots) Or.inl))
    (fun cleanup => cleanup.weakenRoots (larger := declaredEndpointCleanupRoots) Or.inl)

theorem include_boundary_specialization {first next : NativeCutProof s}
    (move : ContextualComputation (specializedBoundaryRoots.union boundaryPrincipalSpecializationPackedRoots.align) first next) :
    WithDeclaredEndpointReplay first next :=
  .inl (move.imp id (fun root => root.weakenRoots
    (roots := specializedBoundaryRoots.union boundaryPrincipalSpecializationPackedRoots.align)
    (larger := declaredEndpointComputationRoots)
    (fun edge => edge.elim Or.inl (fun residual => .inr (.inl residual)))))

theorem withDeclaredEndpointReplay_preserves_inferredMember {first next : NativeCutProof s}
    (move : WithDeclaredEndpointReplay first next) : first.inferredMember = next.inferredMember :=
  move.elim (contextualComputation_preserves_inferredMember
    (NativeJudgement.RootRelation.union_preservesFormation specializedBoundaryRoots_preservesFormation
      (NativeJudgement.RootRelation.union_preservesFormation boundaryPrincipalSpecialization_preservesFormation
        (endpointTreePackedRoots.align_preservesFormation EndpointTreeReplay.preserves_inferredMember))))
    (Compatible.preserves_inferredMember
      (NativeJudgement.RootRelation.union_preservesFormation identityRoots_preservesFormation
        (endpointConversionPackedRoots.align_preservesFormation EndpointConversionReplay.preserves_inferredMember)))

private theorem table_treeSizes_eq {arity : Nat} {before after : Fin arity → NativeJudgement.RuleTree}
    (equal : ∀ i, sizeOf (before i) = sizeOf (after i)) :
    sizeOf (List.ofFn before) = sizeOf (List.ofFn after) := by
  induction arity with
  | zero => rfl
  | succ arity ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [List.cons.sizeOf_spec, equal 0, ih (fun i => equal i.succ)]

theorem compatible_preserves_treeSize_and_cuts {roots : NativeJudgement.RootRelation}
    (invariants : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {type : Small c} {member : Section type}
      {first next : NativeJudgement true s member}, roots.moves first next →
        sizeOf first.tree = sizeOf next.tree ∧ first.explicitCuts = next.explicitCuts)
    {type : Small c} {member : Section type} {first next : NativeJudgement true s member}
    (move : NativeJudgement.CompatibleStep roots first next) :
    sizeOf first.tree = sizeOf next.tree ∧ first.explicitCuts = next.explicitCuts := by
  induction move
  case root edge => exact invariants edge
  case pathEndpoint body fit before after side step others ih =>
    cases side
    · simp only [NativeJudgement.tree, NativeJudgement.RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec,
        NativeJudgement.explicitCuts, ih.1, ih.2, others true (by decide), and_self]
    · simp only [NativeJudgement.tree, NativeJudgement.RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec,
        NativeJudgement.explicitCuts, ih.1, ih.2, others false (by decide), and_self]
  case kanWall faces ambient form cap sides base fit before after row step others ih =>
    have sizeEq : ∀ i, sizeOf (before i).tree = sizeOf (after i).tree := by
      intro i
      by_cases chosen : i = row
      · subst i
        exact ih.1
      · rw [others i chosen]
    have cutEq : (fun i => (before i).explicitCuts) = fun i => (after i).explicitCuts := by
      funext i
      by_cases chosen : i = row
      · subst i
        exact ih.2
      · rw [others i chosen]
    simp only [NativeJudgement.tree, NativeJudgement.RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec,
      NativeJudgement.explicitCuts, table_treeSizes_eq sizeEq, cutEq, and_self]
  all_goals simp_all only [NativeJudgement.tree, NativeJudgement.RuleTree.node.sizeOf_spec,
    List.cons.sizeOf_spec, NativeJudgement.explicitCuts, and_self]

private theorem endpointCleanup_invariants {first next : NativeCutProof s}
    (move : Compatible declaredEndpointCleanupRoots first next) :
    sizeOf first.proof.tree = sizeOf next.proof.tree ∧ first.proof.explicitCuts = next.proof.explicitCuts ∧
      next.proof.conversionCount < first.proof.conversionCount := by
  cases move with
  | atProof step =>
    rcases step.splitUnion with identity | replay
    · obtain ⟨tree, cuts, smaller⟩ := (Compatible.atProof identity : Compatible identityRoots _ _).identity_invariants
      exact ⟨congrArg sizeOf tree, cuts, smaller⟩
    · have invariant := compatible_preserves_treeSize_and_cuts (fun edge =>
        (EndpointConversionReplay.invariants edge).imp_right And.left) replay
      exact ⟨invariant.1, invariant.2, replay.decreases_conversions (fun edge =>
        (EndpointConversionReplay.invariants edge).2.2)⟩

noncomputable def endpointReplayRank (proof : NativeCutProof s) : (Nat × Nat) × Nat :=
  ((sizeOf proof.proof.tree, proof.proof.explicitCuts), proof.proof.conversionCount)

theorem withDeclaredEndpointReplay_rank_lt {first next : NativeCutProof s} (move : WithDeclaredEndpointReplay first next) :
    Prod.Lex (Prod.Lex Nat.lt Nat.lt) Nat.lt next.endpointReplayRank first.endpointReplayRank := by
  rcases move with (structural | compute) | cleanup
  · cases structural with
    | atProof cutting =>
      apply Prod.Lex.left
      change Prod.Lex (· < ·) (· < ·) (sizeOf (NativeJudgement.tree _), NativeJudgement.explicitCuts _)
        (sizeOf (NativeJudgement.tree _), NativeJudgement.explicitCuts _)
      rw [cutting.tree_eq]
      exact Prod.Lex.right _ cutting.decreases
  · exact Prod.Lex.left _ _ (Prod.Lex.left _ _ (compute.decreases_tree
      (NativeJudgement.RootRelation.union_decreasesTree specializedBoundaryRoots_decreasesTree
        (NativeJudgement.RootRelation.union_decreasesTree boundaryPrincipalSpecialization_decreasesTree
          (endpointTreePackedRoots.align_decreasesTree EndpointTreeReplay.treeSize_lt)))))
  · obtain ⟨tree, cuts, smaller⟩ := endpointCleanup_invariants cleanup
    change Prod.Lex (Prod.Lex (· < ·) (· < ·)) (· < ·)
      ((sizeOf next.proof.tree, next.proof.explicitCuts), next.proof.conversionCount)
      ((sizeOf first.proof.tree, first.proof.explicitCuts), first.proof.conversionCount)
    rw [tree, cuts]
    exact Prod.Lex.right _ smaller

theorem withDeclaredEndpointReplay_stronglyNormalizing :
    WellFounded (fun next first : NativeCutProof s => WithDeclaredEndpointReplay first next) :=
  Subrelation.wf (fun step => withDeclaredEndpointReplay_rank_lt step)
    (InvImage.wf endpointReplayRank (Prod.lex (Prod.lex Nat.lt_wfRel Nat.lt_wfRel) Nat.lt_wfRel).wf)

private theorem endpoint_span_expands {first next : NativeCutProof s}
    (span : ∃ source, ReductionPath (ContextualComputation specializedBoundaryRoots) source first ∧
      ReductionPath (ContextualComputation specializedBoundaryRoots) source next) :
    SymmetricConversion RepairedBoundaryWithIdentity first next := by
  obtain ⟨source, before, after⟩ := span
  exact (SymmetricConversion.of_path (before.lift id (fun step => .single (.inl step)))).reverse.trans
    (SymmetricConversion.of_path (after.lift id (fun step => .single (.inl step))))

private theorem endpoint_step_expands {first next : NativeCutProof s} (move : WithDeclaredEndpointReplay first next) :
    SymmetricConversion RepairedBoundaryWithIdentity first next := by
  rcases move with (cut | compute) | cleanup
  · exact .single (.inl (.inl (.inl cut)))
  · cases compute with
    | @atProof type member before after step =>
      rcases step.splitUnion with old | added
      · exact .single (.inl (.inl (.inr (.atProof old))))
      · rcases added.splitUnion with specialize | replay
        · let larger := specializedBoundaryRoots.union boundaryPrincipalSpecializationPackedRoots.align
          have inLarger : SymmetricConversion (ContextualComputation larger)
              ⟨type, member, before⟩ ⟨type, member, after⟩ :=
            .single (.inl (.inr (.atProof (specialize.weakenRoots (nextRules := larger) Or.inr))))
          have base := (boundaryPrincipalSpecialization_conservative (core := specializedBoundaryRoots)
            (fun root => .inl (.inl root))).mp inLarger
          exact base.lift id (fun move => .single (move.imp Or.inl Or.inl))
        · exact endpoint_span_expands (endpointTreePackedRoots.lift_root_span specializedBoundaryRoots_preservesFormation
            EndpointTreeReplay.witnessed_span (.atProof replay))
  · cases cleanup with
    | atProof step =>
      rcases step.splitUnion with old | replay
      · exact .single (.inl (.inr (.atProof old)))
      · exact endpoint_span_expands (endpointConversionPackedRoots.lift_root_span specializedBoundaryRoots_preservesFormation
          EndpointConversionReplay.witnessed_span (.atProof replay))

/-- The endpoint replays add orientations but preserve the finite
symmetric conversion, even below a typed endpoint or wall premise. -/
theorem withDeclaredEndpointReplay_conversion_iff {first next : NativeCutProof s} :
    SymmetricConversion WithDeclaredEndpointReplay first next ↔
      SymmetricConversion RepairedBoundaryWithIdentity first next := by
  constructor
  · intro path
    exact path.lift id (fun edge => edge.elim endpoint_step_expands (fun reverse => (endpoint_step_expands reverse).reverse))
  · intro path
    exact path.lift id (fun edge => .single (edge.imp include_old_endpoint_computation include_old_endpoint_computation))

/-- The same reduction joins every checked primitive versus an
outer structural cut, as well as the ranked endpoint forks below. -/
theorem boundarySpecialization_joins_withDeclaredEndpointReplay
    {first next : NativeCutProof s} (principal : boundaryPrincipalPackedRoots.moves first next)
    {new : Presheaf.{0}} (target : Telescope new m) {change : Map new c}
    (outer : MixedSubstitution.Code new s change) :
    ReductionJoin WithDeclaredEndpointReplay (first.structuralSpecialization target change)
      (next.underSubstitution target outer) := by
  obtain ⟨_, _, common, left, right⟩ :=
    boundaryPrincipal_specialization_peak_joins (core := specializedBoundaryRoots) principal target outer
  exact ⟨common, left.lift id (fun step => .single (include_boundary_specialization step)),
    right.lift id (fun step => .single (include_boundary_specialization step))⟩

/-- Orient a declared fork whenever the two logical tree sizes differ
or those sizes coincide and a conversion can be saved. -/
theorem DeclaredEndpointFork.joins_of_rank (fork : DeclaredEndpointFork s)
    (ranked : sizeOf fork.beta.proof.tree ≠ sizeOf fork.endpoint.proof.tree ∨
      (sizeOf fork.beta.proof.tree = sizeOf fork.endpoint.proof.tree ∧
        fork.beta.proof.conversionCount ≠ fork.endpoint.proof.conversionCount)) :
    ReductionJoin WithDeclaredEndpointReplay fork.beta fork.endpoint := by
  rcases ranked with different | ⟨sameTree, different⟩
  · rcases Nat.lt_or_gt_of_ne different with smaller | smaller
    · exact ⟨fork.beta, .refl _, .single (EndpointTreeReplay.witnessed fork false smaller).contextual⟩
    · exact ⟨fork.endpoint, .single (EndpointTreeReplay.witnessed fork true smaller).contextual, .refl _⟩
  · rcases Nat.lt_or_gt_of_ne different with smaller | smaller
    · exact ⟨fork.beta, .refl _, .single (EndpointConversionReplay.witnessed fork false sameTree.symm smaller).contextual⟩
    · exact ⟨fork.endpoint, .single (EndpointConversionReplay.witnessed fork true sameTree smaller).contextual, .refl _⟩

open FormationCompiler (Derivation)

/-- The original supplied-body obstruction, with arbitrary checked
section, endpoint presentation, orientation and endpoint code. -/
def suppliedRetaggedFork {family : Ambient c}
    (formation : Derivation _ family) (value : Section family)
    (presented : ∀ side, Derivation c (family.reindex (endpointSite c side)))
    (side : Bool) (code : MixedSubstitution.Code c s.dimension (endpointSite c side)) :
    DeclaredEndpointFork s where
  family := family
  value := value
  ends := DependentPaths.computedEndpoints value
  body := .supplied formation value
  boundary face := .convert (.pull formation (endpointSite c face)) (FibrantIso.identity _)
    (.supplied (presented face) (value.pull (endpointSite c face)))
  fit _ := rfl
  side := side
  exactEndpoint := rfl
  code := code

/-- The witnessed replay keeps the required pullback formation.
Unlike deleting the wrapper, it rejoins the checked endpoint branch
to the exact specialized body. -/
theorem suppliedRetaggedEndpoint_joins {family : Ambient c}
    (formation : Derivation _ family) (value : Section family)
    (presented : ∀ side, Derivation c (family.reindex (endpointSite c side)))
    (side : Bool) (code : MixedSubstitution.Code c s.dimension (endpointSite c side)) :
    let fork := suppliedRetaggedFork formation value presented side code
    WithDeclaredEndpointReplay fork.endpoint fork.beta ∧
      (fork.beta).inferredMember = ⟨_, value.pull (endpointSite c side), .pull formation (endpointSite c side)⟩ := by
  intro fork
  exact ⟨(EndpointConversionReplay.witnessed fork false rfl (show (0 : Nat) < 1 by decide)).contextual, rfl⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof
