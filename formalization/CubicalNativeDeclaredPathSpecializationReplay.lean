import CubicalNativeDeclaredPathComputation
import CubicalNativeOrdinarySpecializationReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin ReductionPath)
open DependentPaths (Ambient BoundaryMatches Endpoints Interval computedEndpoints endpointPosition endpointSite line siteMap)

variable {c new : Presheaf.{0}} {n m : Nat} {s : Telescope c n} {target : Telescope new m}

def PackedRoots.PreservesJudgement (roots : PackedRoots) : Prop :=
  ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {first next : NativeCutProof s},
    roots.moves first next → first.inferredMember = next.inferredMember

def PackedRoots.ShrinksTree (roots : PackedRoots) : Prop :=
  ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {first next : NativeCutProof s},
    roots.moves first next → sizeOf next.proof.tree < sizeOf first.proof.tree

def PackedRoots.CutFreeSources (roots : PackedRoots) : Prop :=
  ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {first next : NativeCutProof s},
    roots.moves first next → ∃ ready : NativeJudgement false s first.member, first.proof = ready.allowCuts

/-- A specialization repair follows an actual principal root under a
typed outer substitution. Its source is the literal structural-first
result and its target is the exact principal-first result. -/
inductive PrincipalSpecializationReplay (primitive : PackedRoots) : NativeCutProof target → NativeCutProof target → Prop where
  | afterCut {old : Presheaf.{0}} {oldCount : Nat} {source : Telescope old oldCount} {change : Map new old}
      (outer : MixedSubstitution.Code new source change) {first next : NativeCutProof source}
      (principal : primitive.moves first next) :
      PrincipalSpecializationReplay primitive (first.structuralSpecialization target change)
        (next.structuralSpecialization target change)

def principalSpecializationPackedRoots (primitive : PackedRoots) : PackedRoots :=
  ⟨PrincipalSpecializationReplay primitive⟩

theorem PrincipalSpecializationReplay.preserves_inferredMember {primitive : PackedRoots}
    (sound : primitive.PreservesJudgement) {first next : NativeCutProof target}
    (move : PrincipalSpecializationReplay primitive first next) : first.inferredMember = next.inferredMember := by
  cases move with
  | afterCut outer principal =>
    rw [structuralSpecialization_inferred, structuralSpecialization_inferred]
    exact congrArg (fun read : InferredMember _ =>
      InferredMember.mk _ (read.member.pull _) (.pull read.formation _)) (sound principal)

theorem PrincipalSpecializationReplay.decreases_tree {primitive : PackedRoots}
    (decreases : primitive.ShrinksTree) {first next : NativeCutProof target}
    (move : PrincipalSpecializationReplay primitive first next) : sizeOf next.proof.tree < sizeOf first.proof.tree := by
  cases move with
  | afterCut outer principal =>
    rw [structuralSpecialization_tree, structuralSpecialization_tree]
    exact decreases principal

theorem PackedRoots.specialization_fork (primitive : PackedRoots)
    (sound : primitive.PreservesJudgement) (ready : primitive.CutFreeSources)
    {first next : NativeCutProof s} (principal : primitive.moves first next)
    (target : Telescope new m) {change : Map new c} (outer : MixedSubstitution.Code new s change) :
    Step (first.underSubstitution target outer) (first.structuralSpecialization target change) ∧
      Compatible primitive.align (first.underSubstitution target outer) (next.underSubstitution target outer) ∧
      ReductionPath Step (next.underSubstitution target outer) (next.structuralSpecialization target change) := by
  obtain ⟨free, same⟩ := ready principal
  refine ⟨?_, (primitive.compatible principal (sound principal)).underSubstitution target outer,
    next.structuralSpecialization_reaches target outer⟩
  have reduced : first.structuralSpecialization target change =
      ⟨_, _, (free.eliminateAlong target change).allowCuts⟩ := by
    change NativeCutProof.mk _ _ (first.proof.normalizeCuts.eliminateAlong target change).allowCuts = _
    rw [same, NativeJudgement.normalizeCuts_allowCuts]
  rw [reduced]
  change Step ⟨_, _, NativeJudgement.substitute rfl outer first.proof⟩ _
  rw [same]
  exact .atProof (.contract outer free)

theorem PrincipalSpecializationReplay.witnessed {primitive : PackedRoots}
    (sound : primitive.PreservesJudgement) (ready : primitive.CutFreeSources)
    {first next : NativeCutProof target} (move : PrincipalSpecializationReplay primitive first next) :
    ∃ source branch : NativeCutProof target, Step source first ∧ Compatible primitive.align source branch ∧
      ReductionPath Step branch next := by
  cases move with
  | afterCut outer principal =>
    exact ⟨_, _, primitive.specialization_fork sound ready principal target outer⟩

theorem PrincipalSpecializationReplay.contextual {primitive : PackedRoots} {core : NativeJudgement.RootRelation}
    (sound : primitive.PreservesJudgement) {first next : NativeCutProof target}
    (move : PrincipalSpecializationReplay primitive first next) :
    ContextualComputation (core.union (principalSpecializationPackedRoots primitive).align) first next := by
  have checked := (principalSpecializationPackedRoots primitive).compatible move (move.preserves_inferredMember sound)
  exact .inr (checked.weakenRoots (larger := core.union (principalSpecializationPackedRoots primitive).align) Or.inr)

theorem PackedRoots.specialization_fork_joins (primitive : PackedRoots) {core : NativeJudgement.RootRelation}
    (sound : primitive.PreservesJudgement) (ready : primitive.CutFreeSources)
    {first next : NativeCutProof s} (principal : primitive.moves first next)
    (target : Telescope new m) {change : Map new c} (outer : MixedSubstitution.Code new s change) :
    let source := first.underSubstitution target outer
    let structural := first.structuralSpecialization target change
    let branch := next.underSubstitution target outer
    Step source structural ∧ Compatible primitive.align source branch ∧
      ReductionJoin (ContextualComputation (core.union (principalSpecializationPackedRoots primitive).align)) structural branch := by
  intro source structural branch
  obtain ⟨left, right, trail⟩ := primitive.specialization_fork sound ready principal target outer
  have replay : PrincipalSpecializationReplay primitive structural (next.structuralSpecialization target change) :=
    .afterCut outer principal
  exact ⟨left, right, _, .single (replay.contextual sound), trail.lift id (fun edge => .single (.inl edge))⟩

private theorem structuralCut_source_fibre {first next : NativeCutProof s} (move : Step first next) :
    ∃ source : NativeJudgement true s next.member, first = ⟨next.type, next.member, source⟩ ∧
      NativeJudgement.InnermostCut source next.proof := by
  cases move with
  | atProof step => exact ⟨_, rfl, step⟩

private theorem principalSpecialization_root_span {primitive : PackedRoots} (sound : primitive.PreservesJudgement)
    (ready : primitive.CutFreeSources) {A : Small c} {a : Section A}
    {first next : NativeJudgement true s a} (replay : (principalSpecializationPackedRoots primitive).align.moves first next) :
    NativeJudgement.ProofSpan (NativeJudgement.innermostCutRoots.union primitive.align) first next := by
  change PrincipalSpecializationReplay primitive ⟨A, a, first⟩ ⟨A, a, next⟩ at replay
  obtain ⟨source, branch, cut, compute, finish⟩ := replay.witnessed sound ready
  obtain ⟨ancestor, rfl, firstEdge⟩ := structuralCut_source_fibre cut
  have before : ReductionPath (ContextualComputation primitive.align) ⟨A, a, ancestor⟩ ⟨A, a, first⟩ :=
    .single (.inl (.atProof firstEdge))
  have after : ReductionPath (ContextualComputation primitive.align) ⟨A, a, ancestor⟩ ⟨A, a, next⟩ :=
    .more (.inr compute) (finish.lift id (fun edge => .single (.inl edge)))
  exact ⟨ancestor, contextualComputation_path_atProof_iff.mp before, contextualComputation_path_atProof_iff.mp after⟩

theorem principalSpecialization_contextual_span {primitive : PackedRoots} (sound : primitive.PreservesJudgement)
    (ready : primitive.CutFreeSources) {first next : NativeCutProof s}
    (move : Compatible (principalSpecializationPackedRoots primitive).align first next) :
    ∃ ancestor, ReductionPath (ContextualComputation primitive.align) ancestor first ∧
      ReductionPath (ContextualComputation primitive.align) ancestor next := by
  cases move with
  | atProof step =>
    obtain ⟨ancestor, left, right⟩ :=
      NativeJudgement.compatibleStep_span (principalSpecialization_root_span sound ready) step
    exact ⟨⟨_, _, ancestor⟩, contextualComputation_path_atProof_iff.mpr left,
      contextualComputation_path_atProof_iff.mpr right⟩

private theorem principalSpecialization_extension_conversion {primitive : PackedRoots}
    {core : NativeJudgement.RootRelation} (sound : primitive.PreservesJudgement) (ready : primitive.CutFreeSources)
    (retains : primitive.align.Subset core) {first next : NativeCutProof s}
    (move : ContextualComputation (core.union (principalSpecializationPackedRoots primitive).align) first next) :
    SymmetricConversion (ContextualComputation core) first next := by
  rcases move with cut | compute
  · exact .single (.inl (.inl cut))
  cases compute with
  | atProof step =>
    rcases step.splitUnion with original | replay
    · exact .single (.inl (.inr (.atProof original)))
    · obtain ⟨ancestor, left, right⟩ := principalSpecialization_contextual_span sound ready (.atProof replay)
      have includeOld {before after : NativeCutProof s}
          (edge : ContextualComputation primitive.align before after) :
          ReductionPath (ContextualComputation core) before after :=
        .single (edge.imp id (fun head => head.weakenRoots retains))
      exact ((SymmetricConversion.of_path (left.lift id includeOld)).reverse).trans
        (SymmetricConversion.of_path (right.lift id includeOld))

/-- The new compatible steps preserve exactly the conversion already
generated by the old cuts and compatible principal roots. -/
theorem principalSpecialization_conservative {primitive : PackedRoots} {core : NativeJudgement.RootRelation}
    (sound : primitive.PreservesJudgement) (ready : primitive.CutFreeSources) (retains : primitive.align.Subset core)
    {first next : NativeCutProof s} :
    SymmetricConversion (ContextualComputation (core.union (principalSpecializationPackedRoots primitive).align)) first next ↔
      SymmetricConversion (ContextualComputation core) first next := by
  constructor
  · intro path
    exact path.lift id (fun edge => edge.elim (principalSpecialization_extension_conversion sound ready retains)
      (fun reversed => (principalSpecialization_extension_conversion sound ready retains reversed).reverse))
  · have inject {before after : NativeCutProof s} (move : ContextualComputation core before after) :
        ContextualComputation (core.union (principalSpecializationPackedRoots primitive).align) before after :=
      move.imp id (fun compute => compute.weakenRoots
        (larger := core.union (principalSpecializationPackedRoots primitive).align) Or.inl)
    intro path
    exact path.lift id (fun edge => .single (edge.imp inject inject))

/-- Both checked declared Path roots start at the same native cut-free
application, with its literal boundary and body. -/
theorem DeclaredPathRoot.cutFree_source {first next : NativeCutProof s} (move : DeclaredPathRoot first next) :
    ∃ ready : NativeJudgement false s first.member, first.proof = ready.allowCuts := by
  cases move with
  | beta boundary body fit position code =>
    exact ⟨.pathApply body.formation (line _) (.pathAt boundary body fit) position, rfl⟩
  | endpoint boundary body fit side expected =>
    exact ⟨.pathApply body.formation (line _) (.pathAt boundary body fit) (endpointPosition c side), rfl⟩

abbrev DeclaredPathSpecializationReplay := PrincipalSpecializationReplay (target := target) declaredPathPackedRoots

def declaredPathSpecializationPackedRoots : PackedRoots :=
  principalSpecializationPackedRoots declaredPathPackedRoots

theorem declaredPathSpecialization_preservesFormation :
    declaredPathSpecializationPackedRoots.align.PreservesFormation :=
  declaredPathSpecializationPackedRoots.align_preservesFormation
    (PrincipalSpecializationReplay.preserves_inferredMember DeclaredPathRoot.preserves_inferredMember)

theorem declaredPathSpecialization_decreasesTree :
    declaredPathSpecializationPackedRoots.align.DecreasesTree :=
  declaredPathSpecializationPackedRoots.align_decreasesTree
    (PrincipalSpecializationReplay.decreases_tree DeclaredPathRoot.treeSize_lt)

theorem declaredPathSpecialization_conservative {core : NativeJudgement.RootRelation}
    (retains : declaredPathPackedRoots.align.Subset core) {first next : NativeCutProof s} :
    SymmetricConversion (ContextualComputation (core.union declaredPathSpecializationPackedRoots.align)) first next ↔
      SymmetricConversion (ContextualComputation core) first next :=
  principalSpecialization_conservative DeclaredPathRoot.preserves_inferredMember
    DeclaredPathRoot.cutFree_source retains

theorem declaredPath_specialization_peak_joins {core : NativeJudgement.RootRelation}
    {first next : NativeCutProof s} (principal : DeclaredPathRoot first next)
    (target : Telescope new m) {change : Map new c} (outer : MixedSubstitution.Code new s change) :
    let source := first.underSubstitution target outer
    let structural := first.structuralSpecialization target change
    let branch := next.underSubstitution target outer
    Step source structural ∧ Compatible declaredPathPackedRoots.align source branch ∧
      ReductionJoin (ContextualComputation (core.union declaredPathSpecializationPackedRoots.align)) structural branch :=
  declaredPathPackedRoots.specialization_fork_joins DeclaredPathRoot.preserves_inferredMember
    DeclaredPathRoot.cutFree_source principal target outer

/-- The left branch is exactly the native Path application rebuilt by
mixed cut elimination. It keeps the complete pulled declared path,
including both original endpoint proofs and its checked fit. -/
theorem declaredPathSpecialized_source_proof {ambient : Ambient c} {value : Section ambient} {ends : Endpoints ambient}
    (boundary : ∀ side, NativeJudgement false s (ends side))
    (body : NativeJudgement false s.dimension value) (fit : BoundaryMatches value ends)
    (position : Map c Interval) (target : Telescope new m) (change : Map new c) :
    ((declaredPathRedex boundary body fit position).structuralSpecialization target change).proof =
      (NativeJudgement.pullPathApply body.formation (line ends) position target change
        ((NativeJudgement.pathAt boundary body fit).eliminateAlong target change)).allowCuts := by
  let original := NativeJudgement.pathApply body.formation (line ends) (NativeJudgement.pathAt boundary body fit) position
  change (original.allowCuts.normalizeCuts.eliminateAlong target change).allowCuts = _
  rw [NativeJudgement.normalizeCuts_allowCuts]
  rfl

theorem declaredEndpoint_specialized_formation {ambient : Ambient c} {value : Section ambient} {ends : Endpoints ambient}
    (boundary : ∀ side, NativeJudgement false s (ends side))
    (body : NativeJudgement false s.dimension value) (side : Bool)
    (expected : (boundary side).formation = .pull body.formation (endpointSite c side))
    (target : Telescope new m) (change : Map new c) :
    let endpoint : NativeCutProof s := ⟨_, ends side, (boundary side).allowCuts⟩
    (endpoint.structuralSpecialization target change).proof.formation =
      .pull (.pull body.formation (endpointSite c side)) change := by
  intro endpoint
  have observed := structuralSpecialization_inferred endpoint target change
  have formation := eq_of_heq (InferredMember.mk.inj observed).2.2
  have allowed : (boundary side).allowCuts.formation = (boundary side).formation := by
    rw [← (boundary side).allowCuts.eliminate_formation, NativeJudgement.allowCuts_eliminate]
  change (endpoint.structuralSpecialization target change).proof.formation =
    .pull (boundary side).allowCuts.formation change at formation
  rw [formation, allowed, expected]

/-- When the declared endpoints are the actual specializations of the
body, the structural-first branch, declared beta, and declared endpoint
all reach one literal proof. In particular the endpoint branch keeps its
selected pulled formation at both stages. -/
theorem canonicalDeclaredEndpoint_outer_peak_joins {core : NativeJudgement.RootRelation}
    {ambient : Ambient c} {value : Section ambient} (body : NativeJudgement false s.dimension value)
    (side : Bool) (inner : MixedSubstitution.Code c s.dimension (endpointSite c side))
    (target : Telescope new m) {change : Map new c} (outer : MixedSubstitution.Code new s change) :
    let boundary := fun which => body.eliminateAlong s (endpointSite c which)
    let fit : BoundaryMatches value (computedEndpoints value) := fun _ => rfl
    let redex := declaredPathRedex boundary body fit (endpointPosition c side)
    let betaRoot := computedPathCut body inner
    let endpointRoot : NativeCutProof s := ⟨_, (computedEndpoints value) side, (boundary side).allowCuts⟩
    let source := redex.underSubstitution target outer
    let structural := redex.structuralSpecialization target change
    let beta := betaRoot.underSubstitution target outer
    let endpoint := endpointRoot.underSubstitution target outer
    let merged := endpointRoot.structuralSpecialization target change
    Step source structural ∧
      Compatible declaredPathPackedRoots.align source beta ∧
      Compatible declaredPathPackedRoots.align source endpoint ∧
      ContextualComputation (core.union declaredPathSpecializationPackedRoots.align) structural merged ∧
      (∃ middle, Step beta middle ∧ Step middle merged) ∧
      Step endpoint merged ∧
      merged.proof.formation = .pull (.pull body.formation (endpointSite c side)) change := by
  intro boundary fit redex betaRoot endpointRoot source structural beta endpoint merged
  have selected : (boundary side).formation = .pull body.formation (endpointSite c side) :=
    body.eliminateAlong_formation s (endpointSite c side)
  have betaPrincipal : DeclaredPathRoot redex betaRoot := .beta boundary body fit (endpointPosition c side) inner
  have endpointPrincipal : DeclaredPathRoot redex endpointRoot := .endpoint boundary body fit side selected
  obtain ⟨first, compute, _⟩ := declaredPathPackedRoots.specialization_fork
    DeclaredPathRoot.preserves_inferredMember DeclaredPathRoot.cutFree_source betaPrincipal target outer
  obtain ⟨_, choose, _⟩ := declaredPathPackedRoots.specialization_fork
    DeclaredPathRoot.preserves_inferredMember DeclaredPathRoot.cutFree_source endpointPrincipal target outer
  have replay : DeclaredPathSpecializationReplay structural merged :=
    .afterCut outer endpointPrincipal
  have same : betaRoot.structuralSpecialization target change = merged := by
    change NativeCutProof.mk _ _
      ((body.allowCuts.normalizeCuts.eliminateAlong s (endpointSite c side)).eliminateAlong target change).allowCuts =
      NativeCutProof.mk _ _ ((boundary side).allowCuts.normalizeCuts.eliminateAlong target change).allowCuts
    simp only [NativeJudgement.normalizeCuts_allowCuts]
    rfl
  obtain ⟨middle, cutDimension, cutOuter⟩ :=
    computedPathCut_specializes_two_steps body (endpointPosition c side) inner target outer
  have cutSelected : Step endpoint merged := by
    have exactProof : merged = ⟨_, _, ((boundary side).eliminateAlong target change).allowCuts⟩ := by
      change NativeCutProof.mk _ _ ((boundary side).allowCuts.normalizeCuts.eliminateAlong target change).allowCuts = _
      rw [NativeJudgement.normalizeCuts_allowCuts]
    rw [exactProof]
    exact .atProof (.contract outer (boundary side))
  exact ⟨first, compute, choose, replay.contextual DeclaredPathRoot.preserves_inferredMember,
    ⟨middle, cutDimension, same ▸ cutOuter⟩, cutSelected,
    declaredEndpoint_specialized_formation boundary body side selected target change⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof
