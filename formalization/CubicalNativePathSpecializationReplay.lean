import CubicalNativeContextualPathObstruction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open FormationCompiler (Derivation)
open NativeJudgement (CompatibleStep RuleTree)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath ReductionJoin)
open DependentPaths (Ambient Interval computedEndpoints line siteMap)

variable {c new : Presheaf.{0}} {n m : Nat} {s : Telescope c n} {target : Telescope new m}

private theorem allowCuts_formation {A : Small c} {value : Section A} (proof : NativeJudgement false s value) :
    proof.allowCuts.formation = proof.formation := by
  rw [← proof.allowCuts.eliminate_formation, NativeJudgement.allowCuts_eliminate]

private theorem allowCuts_tree {A : Small c} {value : Section A} (proof : NativeJudgement false s value) :
    proof.allowCuts.tree = proof.tree := by
  rw [← proof.allowCuts.eliminate_tree, NativeJudgement.allowCuts_eliminate]

def underSubstitution (input : NativeCutProof s) (target : Telescope new m) {change : Map new c}
    (code : MixedSubstitution.Code new s change) : NativeCutProof target :=
  ⟨_, _, NativeJudgement.substitute rfl code input.proof⟩

/-- The native result first contracts the operand's old cuts and then
executes the outer mixed substitution at its actual target telescope. -/
def structuralSpecialization (input : NativeCutProof s) (target : Telescope new m) (change : Map new c) :
    NativeCutProof target :=
  ⟨_, _, (input.proof.normalizeCuts.eliminateAlong target change).allowCuts⟩

theorem structuralSpecialization_inferred (input : NativeCutProof s) (target : Telescope new m) (change : Map new c) :
    (input.structuralSpecialization target change).inferredMember =
      ⟨input.type.reindex change, input.member.pull change, .pull input.proof.formation change⟩ := by
  change InferredMember.mk _ _ ((input.proof.normalizeCuts.eliminateAlong target change).allowCuts.formation) = _
  rw [allowCuts_formation, NativeJudgement.eliminateAlong_formation, NativeJudgement.normalizeCuts_formation]
  rfl

theorem structuralSpecialization_tree (input : NativeCutProof s) (target : Telescope new m) (change : Map new c) :
    (input.structuralSpecialization target change).proof.tree = input.proof.tree := by
  change (input.proof.normalizeCuts.eliminateAlong target change).allowCuts.tree = input.proof.tree
  rw [allowCuts_tree, NativeJudgement.eliminateAlong_tree, NativeJudgement.normalizeCuts_tree]

theorem structuralSpecialization_reaches (input : NativeCutProof s) (target : Telescope new m) {change : Map new c}
    (code : MixedSubstitution.Code new s change) :
    ReductionPath Step (input.underSubstitution target code) (input.structuralSpecialization target change) := by
  have path := (input.underSubstitution target code).reaches_normalReading
  rw [ofReading_normalReading] at path
  exact path

theorem Compatible.underSubstitution {roots : NativeJudgement.RootRelation} {first next : NativeCutProof s}
    (move : Compatible roots first next) (target : Telescope new m) {change : Map new c}
    (code : MixedSubstitution.Code new s change) :
    Compatible roots (first.underSubstitution target code) (next.underSubstitution target code) := by
  cases move with
  | atProof edge => exact .atProof (.underCut code edge)

/-- Replay computed Path β from the exact structural-first proof.
The witness holds the original cut-free proof, the selected dimension
cut and the outer substitution. It does not remove isolated
conversion proofs. -/
inductive PathSpecializationReplay : NativeCutProof target → NativeCutProof target → Prop where
  | afterCut {old : Presheaf.{0}} {oldCount : Nat} {s : Telescope old oldCount} {change : Map new old}
      (outer : MixedSubstitution.Code new s change)
      {ambient : Ambient old} {value : Section ambient} (body : NativeJudgement false s.dimension value)
      (position : Map old Interval) (inner : MixedSubstitution.Code old s.dimension (siteMap position)) :
      PathSpecializationReplay ((computedPathRedex body position).structuralSpecialization target change)
        ((computedPathCut body inner).structuralSpecialization target change)

/-- The input of the repair is the literal proof built by
`pullPathApply`, including the comparison on the operand and the
outer comparison returning to the exact inferred result. -/
theorem specializedPathRedex_proof {ambient : Ambient c} {value : Section ambient}
    (body : NativeJudgement false s.dimension value) (position : Map c Interval)
    (target : Telescope new m) (change : Map new c) :
    ((computedPathRedex body position).structuralSpecialization target change).proof =
      (NativeJudgement.pullPathApply body.formation (line (computedEndpoints value)) position target change
        ((NativeJudgement.path body).eliminateAlong target change)).allowCuts := by
  let original := NativeJudgement.pathApply body.formation (line (computedEndpoints value))
    (NativeJudgement.path body) position
  change (original.allowCuts.normalizeCuts.eliminateAlong target change).allowCuts = _
  rw [NativeJudgement.normalizeCuts_allowCuts]
  rfl

theorem computedPathRedex_specializes {ambient : Ambient c} {value : Section ambient}
    (body : NativeJudgement false s.dimension value) (position : Map c Interval)
    (target : Telescope new m) {change : Map new c} (outer : MixedSubstitution.Code new s change) :
    Step ((computedPathRedex body position).underSubstitution target outer)
      ((computedPathRedex body position).structuralSpecialization target change) := by
  let free := NativeJudgement.pathApply body.formation (line (computedEndpoints value))
    (NativeJudgement.path body) position
  have actual : (computedPathRedex body position).structuralSpecialization target change =
      ⟨_, _, (free.eliminateAlong target change).allowCuts⟩ := by
    change NativeCutProof.mk _ _ (free.allowCuts.normalizeCuts.eliminateAlong target change).allowCuts = _
    rw [NativeJudgement.normalizeCuts_allowCuts]
  rw [actual]
  exact .atProof (.contract outer free)

/-- In the beta-first schedule, first contract the actual dimension
cut and then the actual outer substitution. The second result is the
exact right endpoint of the proposed residual. -/
theorem computedPathCut_specializes_two_steps {ambient : Ambient c} {value : Section ambient}
    (body : NativeJudgement false s.dimension value) (position : Map c Interval)
    (inner : MixedSubstitution.Code c s.dimension (siteMap position)) (target : Telescope new m)
    {change : Map new c} (outer : MixedSubstitution.Code new s change) :
    ∃ middle : NativeCutProof target,
      Step ((computedPathCut body inner).underSubstitution target outer) middle ∧
      Step middle ((computedPathCut body inner).structuralSpecialization target change) := by
  let evaluated := body.eliminateAlong s (siteMap position)
  let middle : NativeCutProof target := ⟨_, _, NativeJudgement.substitute rfl outer evaluated.allowCuts⟩
  refine ⟨middle, .atProof (.underCut outer (.contract inner body)), ?_⟩
  have actual : (computedPathCut body inner).structuralSpecialization target change =
      ⟨_, _, (evaluated.eliminateAlong target change).allowCuts⟩ := by
    change NativeCutProof.mk _ _
      ((body.allowCuts.normalizeCuts.eliminateAlong s (siteMap position)).eliminateAlong target change).allowCuts = _
    rw [NativeJudgement.normalizeCuts_allowCuts]
  rw [actual]
  exact .atProof (.contract outer evaluated)

theorem PathSpecializationReplay.preserves_inferredMember {first next : NativeCutProof target}
    (move : PathSpecializationReplay first next) : first.inferredMember = next.inferredMember := by
  cases move with
  | afterCut outer body position inner =>
    rw [structuralSpecialization_inferred, structuralSpecialization_inferred]
    have calculated := (ComputedPathBeta.contract body position inner).preserves_inferredMember
    exact congrArg (fun read : InferredMember _ =>
      InferredMember.mk _ (read.member.pull _) (.pull read.formation _)) calculated

theorem PathSpecializationReplay.decreases_tree {first next : NativeCutProof target}
    (move : PathSpecializationReplay first next) : sizeOf next.proof.tree < sizeOf first.proof.tree := by
  cases move with
  | afterCut outer body position inner =>
    rw [structuralSpecialization_tree, structuralSpecialization_tree]
    change sizeOf body.allowCuts.tree <
      sizeOf (RuleTree.node .pathApply [RuleTree.node .path [body.allowCuts.tree]])
    simp only [RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]
    omega

/-- Each oriented repair is witnessed by a fork in the old actual
reduction relation. Its input is the immediate structural branch
and its output is the result of the other branch's structural steps. -/
theorem PathSpecializationReplay.witnessed {first next : NativeCutProof target}
    (move : PathSpecializationReplay first next) :
    ∃ source beta : NativeCutProof target, Step source first ∧ Compatible computedPathRoots source beta ∧
      ReductionPath Step beta next := by
  cases move with
  | @afterCut old oldCount scope change outer ambient value body position inner =>
    let original := computedPathRedex body position
    let reduct := computedPathCut body inner
    obtain ⟨middle, dimension, enclosing⟩ := computedPathCut_specializes_two_steps body position inner target outer
    exact ⟨original.underSubstitution target outer, reduct.underSubstitution target outer,
      computedPathRedex_specializes body position target outer,
      (ComputedPathBeta.contract body position inner).compatible.underSubstitution target outer,
      .more dimension (.single enclosing)⟩

def pathSpecializationReplayPackedRoots : PackedRoots := ⟨PathSpecializationReplay⟩

def pathSpecializationRepairRoots : NativeJudgement.RootRelation :=
  computedPathRoots.union pathSpecializationReplayPackedRoots.align

abbrev RepairedPathComputation := ContextualComputation (scope := target) pathSpecializationRepairRoots

theorem pathSpecializationRepairRoots_preservesFormation : pathSpecializationRepairRoots.PreservesFormation :=
  NativeJudgement.RootRelation.union_preservesFormation computedPathRoots_preservesFormation
    (pathSpecializationReplayPackedRoots.align_preservesFormation PathSpecializationReplay.preserves_inferredMember)

theorem pathSpecializationRepairRoots_decreasesTree : pathSpecializationRepairRoots.DecreasesTree :=
  NativeJudgement.RootRelation.union_decreasesTree computedPathRoots_decreasesTree
    (pathSpecializationReplayPackedRoots.align_decreasesTree PathSpecializationReplay.decreases_tree)

theorem repairedPathComputation_stronglyNormalizing :
    WellFounded (fun next first : NativeCutProof target => RepairedPathComputation first next) :=
  contextualComputation_stronglyNormalizing pathSpecializationRepairRoots_decreasesTree

theorem RepairedPathComputation.preserves_inferredMember {first next : NativeCutProof target}
    (move : RepairedPathComputation first next) : first.inferredMember = next.inferredMember :=
  contextualComputation_preserves_inferredMember pathSpecializationRepairRoots_preservesFormation move

theorem ContextualPathComputation.repaired {first next : NativeCutProof target}
    (move : ContextualPathComputation first next) : RepairedPathComputation first next :=
  move.imp id (fun compute => compute.weakenRoots (larger := pathSpecializationRepairRoots) (fun root => Or.inl root))

theorem PathSpecializationReplay.repaired {first next : NativeCutProof target}
    (move : PathSpecializationReplay first next) : RepairedPathComputation first next := by
  have checked := pathSpecializationReplayPackedRoots.compatible move move.preserves_inferredMember
  exact .inr (checked.weakenRoots (larger := pathSpecializationRepairRoots) (fun root => Or.inr root))

/-- The two actual schedules for one outer structural cut and an
inner computed Path β step are joined by the repair. The body may
be an arbitrary cut-free native derivation. -/
theorem computedPath_specialization_peak_joins {ambient : Ambient c} {value : Section ambient}
    (body : NativeJudgement false s.dimension value) (position : Map c Interval)
    (inner : MixedSubstitution.Code c s.dimension (siteMap position)) (target : Telescope new m)
    {change : Map new c} (outer : MixedSubstitution.Code new s change) :
    let redex := computedPathRedex body position
    let reduct := computedPathCut body inner
    let source := redex.underSubstitution target outer
    let structural := redex.structuralSpecialization target change
    let beta := reduct.underSubstitution target outer
    Step source structural ∧ Compatible computedPathRoots source beta ∧
      ReductionJoin RepairedPathComputation structural beta := by
  intro redex reduct source structural beta
  have betaStep : Compatible computedPathRoots source beta :=
    (ComputedPathBeta.contract body position inner).compatible.underSubstitution target outer
  let completed := reduct.structuralSpecialization target change
  have replay : PathSpecializationReplay structural completed := .afterCut outer body position inner
  obtain ⟨_, dimension, enclosing⟩ := computedPathCut_specializes_two_steps body position inner target outer
  exact ⟨computedPathRedex_specializes body position target outer, betaStep, completed, .single replay.repaired,
    .more (.inl dimension) (.single (.inl enclosing))⟩

namespace SignedPathSpecialization

open DependentPaths (scopedPosition)
open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalEndpoint intervalProduct)

private abbrev destination := Telescope.empty terminal
private abbrev original := destination.dimension
private def outer := LexicalSubstitution.Geometry.singleDimension destination .bottom
private def position : Map (intervalProduct terminal) Interval :=
  scopedPosition original (.literal (0 : Fin 1) false)

private def ambient : Ambient (intervalProduct terminal) :=
  fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩

private def numeral : Section ambient :=
  ⟨⟨fun point => ⟨point, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def body : NativeJudgement false original.dimension numeral :=
  .supplied (.given ambient) numeral

private def inner := MixedSubstitution.Code.dimension (MixedSubstitution.Code.factor original (Map.identityMap _)) position

theorem specialized_position : position.apply (d := 0) (outer.map.apply ()) = intervalEndpoint true := by
  apply Quot.sound
  intro index value
  rfl

/-- The actual outer cut sets the exterior name to zero, but the
selected inner position is its reversal. Both orders reach the same
literal proof at the inferred formation of that signed substitution. -/
theorem signed_native_peak_rejoined :
    let structural := (computedPathRedex body position).structuralSpecialization destination outer.map
    let beta := (computedPathCut body inner).underSubstitution destination outer.code
    let joined := (computedPathCut body inner).structuralSpecialization destination outer.map
    position.apply (d := 0) (outer.map.apply ()) = intervalEndpoint true ∧
      ReductionPath RepairedPathComputation structural joined ∧
      ReductionPath RepairedPathComputation beta joined ∧
      structural.inferredMember = joined.inferredMember ∧
      (joined.member.member.apply (d := 0) ()).2 = (7 : Nat) := by
  intro structural beta joined
  have replay : PathSpecializationReplay structural joined := .afterCut outer.code body position inner
  obtain ⟨_, dimension, enclosing⟩ := computedPathCut_specializes_two_steps body position inner destination outer.code
  exact ⟨specialized_position, .single replay.repaired, .more (.inl dimension) (.single (.inl enclosing)),
    replay.preserves_inferredMember, rfl⟩

end SignedPathSpecialization

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof
