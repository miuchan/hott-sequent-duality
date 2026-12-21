import CubicalNativeSpecializationOverhead

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open SimpleFunctions (ReductionJoin ReductionPath)

variable {old middle final : Presheaf.{0}} {n m k : Nat}
  {source : Telescope old n} {intermediate : Telescope middle m} {target : Telescope final k}

/-- The actual result of executing two structural substitutions in sequence. -/
def stagedStructuralSpecialization (body : NativeCutProof source) (intermediate : Telescope middle m)
    (target : Telescope final k) (first : Map middle old) (next : Map final middle) : NativeCutProof target :=
  (body.structuralSpecialization intermediate first).structuralSpecialization target next

/-- The complete selected formation on the staged branch retains two pull constructors. -/
theorem stagedStructuralSpecialization_inferred (body : NativeCutProof source) (intermediate : Telescope middle m)
    (target : Telescope final k) (first : Map middle old) (next : Map final middle) :
    (body.stagedStructuralSpecialization intermediate target first next).inferredMember =
      (body.inferredMember.onPullback first).onPullback next := by
  unfold stagedStructuralSpecialization
  rw [structuralSpecialization_inferred]
  exact congrArg (fun reading : InferredMember middle => reading.onPullback next)
    (structuralSpecialization_inferred body intermediate first)

theorem stagedStructuralSpecialization_unital_eq (body : NativeCutProof source) (intermediate : Telescope middle m)
    (target : Telescope final k) (first : Map middle old) (next : Map final middle) :
    (body.stagedStructuralSpecialization intermediate target first next).inferredMember.unital =
      (body.structuralSpecialization target (next.thenMap first)).inferredMember.unital := by
  rw [stagedStructuralSpecialization_inferred, structuralSpecialization_inferred]
  exact body.inferredMember.unital_pull_compose first next

theorem stagedStructuralSpecialization_exact_ne (body : NativeCutProof source) (intermediate : Telescope middle m)
    (target : Telescope final k) (first : Map middle old) (next : Map final middle) :
    (body.stagedStructuralSpecialization intermediate target first next).inferredMember ≠
      (body.structuralSpecialization target (next.thenMap first)).inferredMember := by
  rw [stagedStructuralSpecialization_inferred, structuralSpecialization_inferred]
  intro heq
  have sizes := congrArg (fun key : InferredMember final => key.formation.size) heq
  change body.proof.formation.size + 1 + 1 = body.proof.formation.size + 1 at sizes
  omega

/-- Fusion saves precisely the conversions that the second structural
pass would otherwise insert. This equation counts the actual chosen
proofs under Path and each ordered Kan wall. -/
theorem stagedStructuralSpecialization_conversionCount (body : NativeCutProof source)
    (intermediate : Telescope middle m) (target : Telescope final k) (first : Map middle old) (next : Map final middle) :
    (body.stagedStructuralSpecialization intermediate target first next).proof.conversionCount =
      (body.structuralSpecialization target (next.thenMap first)).proof.conversionCount +
        (body.proof.normalizeCuts.eliminateAlong intermediate first).specializationOverhead := by
  change (NativeJudgement.eliminateAlong
    (body.proof.normalizeCuts.eliminateAlong intermediate first).allowCuts.normalizeCuts target next).allowCuts.conversionCount = _
  rw [NativeJudgement.normalizeCuts_allowCuts, NativeJudgement.eliminateAlong_conversionCount]
  change (body.proof.normalizeCuts.eliminateAlong intermediate first).allowCuts.conversionCount + _ =
    (body.proof.normalizeCuts.eliminateAlong target (next.thenMap first)).allowCuts.conversionCount + _
  rw [NativeJudgement.eliminateAlong_conversionCount, NativeJudgement.eliminateAlong_conversionCount]

private theorem lift_structural_underCut {first next : NativeCutProof source} (step : Step first next)
    (target : Telescope final k) {map : Map final old} (code : MixedSubstitution.Code final source map) :
    Step (first.underSubstitution target code) (next.underSubstitution target code) := by
  cases step with
  | atProof move => exact .atProof (.underCut code move)

private theorem structural_in_administrative {first next : NativeCutProof target} (step : Step first next) :
    NativeWithAdministrativeCoherence first next := .inl (.inl (.inl (.inl (.inl step))))

/-- The two genuine native schedules of adjacent typed cuts. The staged
schedule can first contract all cuts already inside the body. The fused
schedule composes the literal code before its structural contraction. -/
theorem nativeComposite_structural_schedules (body : NativeCutProof source) (intermediate : Telescope middle m)
    (target : Telescope final k) {firstMap : Map middle old} {nextMap : Map final middle}
    (first : MixedSubstitution.Code middle source firstMap) (next : MixedSubstitution.Code final intermediate nextMap) :
    let input := (body.underSubstitution intermediate first).underSubstitution target next
    ReductionPath NativeWithAdministrativeCoherence input (body.stagedStructuralSpecialization intermediate target firstMap nextMap) ∧
      ReductionPath NativeWithAdministrativeCoherence input (body.structuralSpecialization target (nextMap.thenMap firstMap)) := by
  intro input
  have staged := (body.structuralSpecialization_reaches intermediate first).lift
    (fun proof => proof.underSubstitution target next) (fun step => .single (lift_structural_underCut step target next))
  have outer := (body.structuralSpecialization intermediate firstMap).structuralSpecialization_reaches target next
  have fused : NativeWithAdministrativeCoherence input (body.underSubstitution target (first.precompose nextMap)) :=
    .inl (.inl (.inl (.inr (LiteralNativeUnitalCut.fuse intermediate body first next).compatible)))
  refine ⟨(staged.trans outer).lift id (fun step => .single (structural_in_administrative step)), .more fused ?_⟩
  exact (body.structuralSpecialization_reaches target (first.precompose nextMap)).lift id
    (fun step => .single (structural_in_administrative step))

/-- Execute the actual composed code on the original proof to contract
an exact staged specialization at any non-leaf logical head. The
certificate also admits prior compatible retagging of supplied leaves. -/
inductive CompositeSpecializationCoherence : NativeCutProof target → NativeCutProof target → Prop where
  | witnessed {old middle : Presheaf.{0}} {n m : Nat} {source : Telescope old n}
      (intermediate : Telescope middle m) (body : NativeCutProof source)
      {firstMap : Map middle old} {nextMap : Map final middle}
      (first : MixedSubstitution.Code middle source firstMap) (next : MixedSubstitution.Code final intermediate nextMap)
      (nonleaf : body.proof.tree ≠ .node .leaf []) {retagged : NativeCutProof target}
      (prior : ReductionPath (Compatible suppliedUnitalRoots.align)
        (body.stagedStructuralSpecialization intermediate target firstMap nextMap) retagged) :
    CompositeSpecializationCoherence retagged (body.structuralSpecialization target (nextMap.thenMap firstMap))

theorem CompositeSpecializationCoherence.after_retag {first next result : NativeCutProof target}
    (move : CompositeSpecializationCoherence first result) (retag : Compatible suppliedUnitalRoots.align first next) :
    CompositeSpecializationCoherence next result := by
  cases move with
  | witnessed intermediate body inner outer nonleaf prior =>
    exact .witnessed intermediate body inner outer nonleaf (prior.trans (.single retag))

theorem CompositeSpecializationCoherence.preserves_unital {first next : NativeCutProof target}
    (move : CompositeSpecializationCoherence first next) : first.inferredMember.unital = next.inferredMember.unital := by
  cases move with
  | witnessed intermediate body inner outer nonleaf prior =>
    exact (suppliedRetagPath_unital_eq prior).symm.trans (stagedStructuralSpecialization_unital_eq body intermediate target _ _)

theorem CompositeSpecializationCoherence.rank {first next : NativeCutProof target}
    (move : CompositeSpecializationCoherence first next) : first.proof.tree = next.proof.tree ∧
      first.proof.explicitCuts = next.proof.explicitCuts ∧ next.proof.conversionCount < first.proof.conversionCount := by
  cases move with
  | witnessed intermediate body inner outer nonleaf prior =>
    obtain ⟨trees, cuts, conversions⟩ := suppliedRetagPath_invariants prior
    refine ⟨trees.symm.trans ?_, cuts.symm.trans ?_, ?_⟩
    · unfold stagedStructuralSpecialization
      rw [structuralSpecialization_tree, structuralSpecialization_tree, structuralSpecialization_tree]
    · exact (NativeJudgement.allowCuts_count _).trans (NativeJudgement.allowCuts_count _).symm
    · rw [← conversions, stagedStructuralSpecialization_conversionCount]
      apply Nat.lt_add_of_pos_right
      apply NativeJudgement.specializationOverhead_pos_of_nonleaf
      rw [NativeJudgement.eliminateAlong_tree, NativeJudgement.normalizeCuts_tree]
      exact nonleaf

def compositeSpecializationRoots : PackedRoots := ⟨CompositeSpecializationCoherence⟩

abbrev NativeWithCompositeSpecialization (first next : NativeCutProof target) : Prop :=
  NativeWithAdministrativeCoherence first next ∨ Compatible compositeSpecializationRoots.align first next

theorem CompositeSpecializationCoherence.contextual {first next : NativeCutProof target}
    (move : CompositeSpecializationCoherence first next) : NativeWithCompositeSpecialization first next :=
  .inr (compositeSpecializationRoots.compatible_of_unital move move.preserves_unital)

theorem nativeWithCompositeSpecialization_preserves_unital {first next : NativeCutProof target}
    (move : NativeWithCompositeSpecialization first next) : first.inferredMember.unital = next.inferredMember.unital :=
  move.elim nativeWithAdministrativeCoherence_preserves_unital
    (Compatible.preserves_unital_of_roots (roots := compositeSpecializationRoots) CompositeSpecializationCoherence.preserves_unital)

theorem nativeWithCompositeSpecialization_rank_lt {first next : NativeCutProof target}
    (move : NativeWithCompositeSpecialization first next) : EndpointSkeletonOrder next.endpointSkeletonRank first.endpointSkeletonRank :=
  move.elim nativeWithAdministrativeCoherence_rank_lt
    (Compatible.rank_lt_of_decreasesConversions (roots := compositeSpecializationRoots) CompositeSpecializationCoherence.rank)

theorem nativeWithCompositeSpecialization_stronglyNormalizing :
    WellFounded (fun next first : NativeCutProof target => NativeWithCompositeSpecialization first next) :=
  Subrelation.wf (fun step => nativeWithCompositeSpecialization_rank_lt step) (InvImage.wf endpointSkeletonRank
    (Prod.lex (Prod.lex (Prod.lex Nat.lt_wfRel Nat.lt_wfRel) Nat.lt_wfRel) Nat.lt_wfRel).wf)

/-- The composite and staged schedules join on the actual direct
specialization for every non-leaf proof, including Glue, Path and Kan. -/
theorem nativeComposite_structural_join_of_nonleaf (body : NativeCutProof source) (intermediate : Telescope middle m)
    (target : Telescope final k) {firstMap : Map middle old} {nextMap : Map final middle}
    (first : MixedSubstitution.Code middle source firstMap) (next : MixedSubstitution.Code final intermediate nextMap)
    (nonleaf : body.proof.tree ≠ .node .leaf []) :
    ReductionJoin NativeWithCompositeSpecialization (body.stagedStructuralSpecialization intermediate target firstMap nextMap)
      (body.structuralSpecialization target (nextMap.thenMap firstMap)) :=
  ⟨_, .single (CompositeSpecializationCoherence.witnessed intermediate body first next nonleaf (.refl _)).contextual, .refl _⟩

theorem compositeSpecialization_retag_peak {first retagged result : NativeCutProof target}
    (coherence : CompositeSpecializationCoherence first result) (retag : Compatible suppliedUnitalRoots.align first retagged) :
    ReductionJoin NativeWithCompositeSpecialization result retagged :=
  ⟨_, .refl _, .single ((coherence.after_retag retag).contextual)⟩

/-- A root span preserving the complete unital observation lifts through
all compatible positions, even when its two arms change actual formation
syntax. The unital observation retains the dependent type and section. -/
theorem PackedRoots.lift_root_span_of_unital (roots : PackedRoots) {core : NativeJudgement.RootRelation}
    (sound : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {first next : NativeCutProof s},
      Compatible core first next → first.inferredMember.unital = next.inferredMember.unital)
    (witnessed : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {first next : NativeCutProof s},
      roots.moves first next → ∃ origin, ReductionPath (Compatible core) origin first ∧
        ReductionPath (Compatible core) origin next)
    {first next : NativeCutProof target} (step : Compatible roots.align first next) :
    ∃ origin, ReductionPath (Compatible core) origin first ∧ ReductionPath (Compatible core) origin next := by
  cases step with
  | atProof move =>
    have observation {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {first next : NativeCutProof s}
        (path : ReductionPath (Compatible core) first next) : first.inferredMember.unital = next.inferredMember.unital := by
      induction path with
      | refl => rfl
      | more edge _ tail => exact (sound edge).trans tail
    have span {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : ScheduledRussellProducts.Small c}
        {a : Section A} {first next : NativeJudgement true s a} (edge : roots.align.moves first next) :
        NativeJudgement.ProofSpan core first next := by
      obtain ⟨⟨baseType, baseMember, origin⟩, left, right⟩ := witnessed edge
      obtain ⟨types, members, _⟩ := InferredMember.mk.inj (observation left)
      change baseType = A at types
      subst baseType
      have sections : baseMember = a := eq_of_heq members
      subst baseMember
      exact ⟨origin, Compatible.path_atProof_iff.mp left, Compatible.path_atProof_iff.mp right⟩
    obtain ⟨join, left, right⟩ := NativeJudgement.compatibleStep_span span move
    exact ⟨⟨_, _, join⟩, Compatible.path_atProof_iff.mpr left, Compatible.path_atProof_iff.mpr right⟩

private theorem contextual_union_iff {core extra : NativeJudgement.RootRelation} {first next : NativeCutProof target} :
    ContextualComputation (core.union extra) first next ↔
      ContextualComputation core first next ∨ Compatible extra first next := by
  constructor
  · rintro (structural | step)
    · exact .inl (.inl structural)
    · cases step with
      | atProof moved => exact moved.splitUnion.imp (fun left => .inr (.atProof left)) Compatible.atProof
  · rintro ((structural | step) | more)
    · exact .inl structural
    · exact .inr (step.weakenRoots Or.inl)
    · exact .inr (more.weakenRoots Or.inr)

/-- Package all original administrative roots with the innermost
structural-cut rule, so that typed span lifting can see every position
of the original mixed relation. -/
def administrativePackedRoots : NativeJudgement.RootRelation :=
  let core := nativeFusionRoots.union literalNativeUnitalCutPackedRoots.align
  let withRetag := core.union suppliedUnitalRoots.align
  let withIdentity := withRetag.union identitySpecializationRoots.align
  NativeJudgement.innermostCutRoots.union (withIdentity.union boundaryHeadSpecializationPackedRoots.align)

theorem nativeWithAdministrativeCoherence_iff_compatible {first next : NativeCutProof target} :
    NativeWithAdministrativeCoherence first next ↔ Compatible administrativePackedRoots first next := by
  unfold administrativePackedRoots
  rw [← contextualComputation_iff_compatible, contextual_union_iff, contextual_union_iff,
    contextual_union_iff, contextual_union_iff]

private theorem compositeSpecialization_expands {first next : NativeCutProof target}
    (step : NativeWithCompositeSpecialization first next) : SymmetricConversion NativeWithAdministrativeCoherence first next := by
  rcases step with old | composite
  · exact .single (.inl old)
  · have actual {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {first next : NativeCutProof s}
        (edge : compositeSpecializationRoots.moves first next) :
        ∃ origin, ReductionPath (Compatible administrativePackedRoots) origin first ∧
          ReductionPath (Compatible administrativePackedRoots) origin next := by
      cases edge with
      | witnessed intermediate body first next nonleaf prior =>
        have both := nativeComposite_structural_schedules body intermediate s first next
        have liftRetag {left right : NativeCutProof s} (move : Compatible suppliedUnitalRoots.align left right) :
            ReductionPath NativeWithAdministrativeCoherence left right := .single (.inl (.inl (.inr move)))
        have retags := prior.lift id liftRetag
        refine ⟨_, (both.1.trans retags).lift id (fun move => .single (nativeWithAdministrativeCoherence_iff_compatible.mp move)),
          both.2.lift id (fun move => .single (nativeWithAdministrativeCoherence_iff_compatible.mp move))⟩
    obtain ⟨_, left, right⟩ := compositeSpecializationRoots.lift_root_span_of_unital
      (fun edge => nativeWithAdministrativeCoherence_preserves_unital (nativeWithAdministrativeCoherence_iff_compatible.mpr edge))
      actual composite
    have oldPath {left right : NativeCutProof target} (path : ReductionPath (Compatible administrativePackedRoots) left right) :
        SymmetricConversion NativeWithAdministrativeCoherence left right :=
      SymmetricConversion.of_path (path.lift id (fun move => .single (nativeWithAdministrativeCoherence_iff_compatible.mpr move)))
    exact (oldPath left).reverse.trans (oldPath right)

/-- The oriented composite repair introduces no new finite conversion
in any native dependent proof position. Both arms lift from the actual
common predecessor with its original two typed cuts. -/
theorem nativeWithCompositeSpecialization_conversion_iff {first next : NativeCutProof target} :
    SymmetricConversion NativeWithCompositeSpecialization first next ↔
      SymmetricConversion NativeWithAdministrativeCoherence first next := by
  constructor
  · intro path
    exact path.lift id (fun step => step.elim compositeSpecialization_expands
      (fun reverse => (compositeSpecialization_expands reverse).reverse))
  · intro path
    exact path.lift id (fun step => .single (step.imp Or.inl Or.inl))

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof
