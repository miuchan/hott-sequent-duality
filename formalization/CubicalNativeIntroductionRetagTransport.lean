import CubicalNativeForeignSpecializationRepair

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open FormationCompiler (Derivation UnitalPullStep)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin ReductionPath)
open NativeJudgement (IdentityAnnotationCount)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}

/-- A single actual formation retag at the supplied premise of any
finite spine of dependent lambdas and computed Path introductions. -/
inductive IntroductionRetag : {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} →
    {A : Small c} → {a : Section A} → NativeJudgement false s a → NativeJudgement false s a → Prop where
  | supplied {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c}
      (a : Section A) {first next : Derivation c A} (retag : UnitalPullStep first next) :
      IntroductionRetag (NativeJudgement.supplied (scope := s) first a) (.supplied next a)
  | lambda {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {D : Small c} {E : Small D.family.total}
      (head : Derivation c D) {a : Section E} {first next : NativeJudgement false (.term s D) a}
      (retag : IntroductionRetag first next) : IntroductionRetag (.lambda head first) (.lambda head next)
  | path {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : DependentPaths.Ambient c} {a : Section A}
      {first next : NativeJudgement false s.dimension a} (retag : IntroductionRetag first next) :
      IntroductionRetag (.path first) (.path next)

theorem IntroductionRetag.compatible {A : Small c} {a : Section A} {first next : NativeJudgement false s a}
    (retag : IntroductionRetag first next) : Compatible suppliedUnitalRoots.align (packedCutFree first) (packedCutFree next) := by
  apply Compatible.atProof
  induction retag with
  | supplied a retag =>
    simp only [NativeJudgement.allowCuts]
    exact .root (.retag a retag)
  | lambda head retag ih => simpa only [NativeJudgement.allowCuts] using NativeJudgement.CompatibleStep.lambda head ih
  | path retag ih => simpa only [NativeJudgement.allowCuts] using NativeJudgement.CompatibleStep.path ih

theorem IntroductionRetag.formation_size_lt {A : Small c} {a : Section A} {first next : NativeJudgement false s a}
    (retag : IntroductionRetag first next) : next.formation.size < first.formation.size := by
  induction retag with
  | supplied a retag => simpa only [NativeJudgement.formation] using retag.decreases
  | lambda head retag ih => simp only [NativeJudgement.formation, Derivation.size]; omega
  | path retag ih => simp only [NativeJudgement.formation, DependentPaths.formPath, Derivation.size]; omega

private theorem cast_annotations {A : Small c} {a b : Section A} (same : a = b)
    (proof : NativeJudgement false s a) (coordinate : IdentityAnnotationCount) :
    (same ▸ proof : NativeJudgement false s b).allowCuts.identityAnnotationCount coordinate =
      proof.allowCuts.identityAnnotationCount coordinate := by
  cases same
  rfl

private theorem atLine_annotations {lineContext : Presheaf.{0}} {A : Small lineContext}
    {first next : PathLine c A.family.projection} (same : first = next)
    {a : Section (first.fibrant A.kan)} (proof : NativeJudgement false s a) (coordinate : IdentityAnnotationCount) :
    (NativeJudgement.atLine same proof).allowCuts.identityAnnotationCount coordinate =
      proof.allowCuts.identityAnnotationCount coordinate := by
  cases same
  rfl

private theorem specialized_lambda_goals {old : Presheaf.{0}} {scope : Telescope old k} {D : Small old}
    {E : Small D.family.total} {a : Section E} (head : Derivation old D) (body : NativeJudgement false (.term scope D) a)
    (target : Telescope c n) (change : Map c old) :
    ((NativeJudgement.lambda head body).eliminateAlong target change).allowCuts.identityAnnotationCount .conversionGoals =
      NativeJudgement.identityAnnotationCount .conversionGoals
        (body.eliminateAlong (.term target (D.reindex change)) (FormationCompiler.Comparison.canonical D change).map.value).allowCuts +
        (Derivation.pull (.pi head body.formation) change).size := by
  simp only [NativeJudgement.eliminateAlong, NativeJudgement.finish, cast_annotations, NativeJudgement.allowCuts,
    NativeJudgement.identityAnnotationCount]

private theorem specialized_path_goals {old : Presheaf.{0}} {scope : Telescope old k} {A : DependentPaths.Ambient old}
    {a : Section A} (body : NativeJudgement false scope.dimension a)
    (target : Telescope c n) (change : Map c old) :
    ((NativeJudgement.path body).eliminateAlong target change).allowCuts.identityAnnotationCount .conversionGoals =
      (body.eliminateAlong target.dimension (MixedSubstitution.liftDimension change)).allowCuts.identityAnnotationCount .conversionGoals +
        (Derivation.pull (DependentPaths.formPath body.formation (DependentPaths.computedEndpoints a)) change).size := by
  simp only [NativeJudgement.eliminateAlong, NativeJudgement.pullPath, NativeJudgement.finish,
    cast_annotations, NativeJudgement.allowCuts, NativeJudgement.identityAnnotationCount]
  erw [atLine_annotations]
  rfl

/-- Along a spine the formed result of every ancestor is smaller;
these sizes occur at the actual conversions inserted by specialization. -/
theorem IntroductionRetag.specialized_goals {A : Small c} {a : Section A} {first next : NativeJudgement false s a}
    (move : IntroductionRetag first next) {new : Presheaf.{0}} (target : Telescope new m) (change : Map new c) :
    let before := (first.eliminateAlong target change).allowCuts.identityAnnotationCount .conversionGoals
    let after := (next.eliminateAlong target change).allowCuts.identityAnnotationCount .conversionGoals
    after ≤ before ∧ (first.tree ≠ .node .leaf [] → after < before) := by
  induction move generalizing new m with
  | supplied a retag => exact ⟨Nat.le_refl _, fun impossible => (impossible rfl).elim⟩
  | @lambda _ _ _ domain _ head _ _ _ retag ih =>
    rw [specialized_lambda_goals, specialized_lambda_goals]
    have recursive := (ih (.term target (domain.reindex change))
      (FormationCompiler.Comparison.canonical domain change).map.value).1
    have smaller := retag.formation_size_lt
    simp only [Derivation.size]
    exact ⟨by omega, fun _ => by omega⟩
  | path retag ih =>
    rw [specialized_path_goals, specialized_path_goals]
    have recursive := (ih target.dimension (MixedSubstitution.liftDimension change)).1
    have smaller := retag.formation_size_lt
    simp only [DependentPaths.formPath, Derivation.size]
    exact ⟨by omega, fun _ => by omega⟩

private theorem introduction_preserves_overhead {A : Small c} {a : Section A} {first next : NativeJudgement false s a}
    (retag : IntroductionRetag first next) : first.specializationOverhead = next.specializationOverhead := by
  induction retag with
  | supplied => rfl
  | lambda _ _ ih | path _ ih => simp only [NativeJudgement.specializationOverhead, ih]

private theorem introduction_specialized_supplied {A : Small c} {a : Section A} {first next : NativeJudgement false s a}
    (move : IntroductionRetag first next) {new : Presheaf.{0}} (target : Telescope new m) (change : Map new c) :
    (first.eliminateAlong target change).allowCuts.identityAnnotationCount .supplied =
      (next.eliminateAlong target change).allowCuts.identityAnnotationCount .supplied := by
  induction move generalizing new m with
  | supplied => rfl
  | lambda head retag ih =>
    simp only [NativeJudgement.eliminateAlong, NativeJudgement.finish, cast_annotations,
      NativeJudgement.allowCuts, NativeJudgement.identityAnnotationCount, Nat.add_zero]
    exact ih _ _
  | path retag ih =>
    simp only [NativeJudgement.eliminateAlong, NativeJudgement.pullPath, NativeJudgement.finish, cast_annotations,
      NativeJudgement.allowCuts, NativeJudgement.identityAnnotationCount, Nat.add_zero]
    erw [atLine_annotations, atLine_annotations]
    exact ih _ _

private theorem structural_steps {first next : NativeCutProof s} (path : ReductionPath Step first next) :
    ReductionPath NativeWithCutSpecialization first next :=
  path.lift id (fun move => .single (.inl (.inl (.inl (.inl (.inl (.inl (.inl move))))))))

private theorem include_retag {first next : NativeCutProof s} (retag : Compatible suppliedUnitalRoots.align first next) :
    NativeWithCutSpecialization first next := .inl (.inl (.inl (.inl (.inr retag))))

private theorem retags_preserve_annotations {first next : NativeCutProof s}
    (path : ReductionPath (Compatible suppliedUnitalRoots.align) first next) (coordinate : IdentityAnnotationCount) :
    first.proof.identityAnnotationCount coordinate = next.proof.identityAnnotationCount coordinate := by
  induction path with
  | refl => rfl
  | more step _ ih =>
    cases step with
    | atProof moved =>
      obtain ⟨_, rfl, same⟩ := moved.identityAnnotationShift coordinate (fun amount => amount = 0) (fun edge => by
        have actual : SuppliedUnitalStep _ _ := edge
        cases actual <;> cases coordinate <;> exact ⟨0, rfl, rfl⟩)
      exact (same.trans (Nat.add_zero _)).trans ih

private theorem specialization_exposes {old : Presheaf.{0}} {source : Telescope old k} {A : Small old} {a : Section A}
    (body : NativeJudgement false source a) (target : Telescope c n) (change : Map c old) :
    (packedCutFree body).structuralSpecialization target change = packedCutFree (body.eliminateAlong target change) := by
  change NativeCutProof.mk _ _ (body.allowCuts.normalizeCuts.eliminateAlong target change).allowCuts = _
  rw [NativeJudgement.normalizeCuts_allowCuts]
  rfl

/-- Replay the actual retag below a structurally specialized nonempty
introduction spine. Its outer substitutions and source proof remain
part of the certificate, as do earlier compatible supplied retags. -/
inductive IntroductionRetagTransport : NativeCutProof s → NativeCutProof s → Prop where
  | witnessed {old : Presheaf.{0}} {k : Nat} {source : Telescope old k} {A : Small old} {a : Section A}
      {before after : NativeJudgement false source a} (retag : IntroductionRetag before after)
      (nonleaf : before.tree ≠ .node .leaf []) {change : Map c old}
      (code : MixedSubstitution.Code c source change) {start : NativeCutProof s}
      (prior : ReductionPath (Compatible suppliedUnitalRoots.align)
        ((packedCutFree before).structuralSpecialization s change) start) :
      IntroductionRetagTransport start ((packedCutFree after).structuralSpecialization s change)

/-- The earlier foreign lambda transport is the one-lambda case of
transport along an introduction spine. -/
theorem ForeignLambdaRetag.toIntroductionTransport {first next : NativeCutProof s} (move : ForeignLambdaRetag first next) :
    IntroductionRetagTransport first next := by
  cases move with
  | witnessed head tailRetag body code foreign prior =>
    exact .witnessed (.lambda head (.supplied body tailRetag)) (by intro impossible; cases impossible) code prior

theorem IntroductionRetagTransport.after_retag {first next result : NativeCutProof s} (move : IntroductionRetagTransport first result)
    (retag : Compatible suppliedUnitalRoots.align first next) : IntroductionRetagTransport next result := by
  cases move with
  | witnessed retagged nonleaf code prior => exact .witnessed retagged nonleaf code (prior.trans (.single retag))

theorem IntroductionRetagTransport.witnessed_span {first next : NativeCutProof s} (move : IntroductionRetagTransport first next) :
    ∃ common, ReductionPath NativeWithCutSpecialization common first ∧ ReductionPath NativeWithCutSpecialization common next := by
  cases move with
  | @witnessed old k source A a before after retag nonleaf change code start prior =>
    let initial := packedCutFree before
    let written := packedCutFree after
    have initialPath := structural_steps (initial.structuralSpecialization_reaches s code)
    exact ⟨initial.underSubstitution s code, initialPath.trans (prior.lift id (fun edge => .single (include_retag edge))),
      .more (include_retag (retag.compatible.underSubstitution s code))
        (structural_steps (written.structuralSpecialization_reaches s code))⟩

private theorem original_path_unital {first next : NativeCutProof s}
    (path : ReductionPath NativeWithCutSpecialization first next) : first.inferredMember.unital = next.inferredMember.unital := by
  induction path with
  | refl => rfl
  | more move _ ih => exact (nativeWithCutSpecialization_preserves_unital move).trans ih

theorem IntroductionRetagTransport.preserves_unital {first next : NativeCutProof s} (move : IntroductionRetagTransport first next) :
    first.inferredMember.unital = next.inferredMember.unital := by
  obtain ⟨_, left, right⟩ := move.witnessed_span
  exact (original_path_unital left).symm.trans (original_path_unital right)

/-- The strict decrease is the total size of the actual conversion
goals. It holds through every compatible dependent proof position. -/
theorem IntroductionRetagTransport.rank {first next : NativeCutProof s} (move : IntroductionRetagTransport first next) :
    first.proof.tree = next.proof.tree ∧ first.proof.explicitCuts = next.proof.explicitCuts ∧
      first.proof.conversionCount = next.proof.conversionCount ∧
      first.proof.identityAnnotationCount .supplied = next.proof.identityAnnotationCount .supplied ∧
      next.proof.identityAnnotationCount .conversionGoals < first.proof.identityAnnotationCount .conversionGoals := by
  cases move with
  | @witnessed old k source A a before after retag nonleaf change code start prior =>
    obtain ⟨stagedTrees, stagedCuts, stagedConversions⟩ := suppliedRetagPath_invariants prior
    obtain ⟨originalTree, _, originalConversions⟩ := suppliedRetagPath_invariants (.single retag.compatible)
    refine ⟨stagedTrees.symm.trans ?_, stagedCuts.symm.trans ?_, stagedConversions.symm.trans ?_, ?_, ?_⟩
    · rw [structuralSpecialization_tree, structuralSpecialization_tree]
      exact originalTree
    · rw [specialization_exposes, specialization_exposes]
      exact (NativeJudgement.allowCuts_count _).trans (NativeJudgement.allowCuts_count _).symm
    · rw [specialization_exposes, specialization_exposes]
      change (before.eliminateAlong s change).allowCuts.conversionCount = (after.eliminateAlong s change).allowCuts.conversionCount
      rw [NativeJudgement.eliminateAlong_conversionCount, NativeJudgement.eliminateAlong_conversionCount,
        introduction_preserves_overhead retag]
      exact congrArg (fun count => count + after.specializationOverhead) originalConversions
    · rw [← retags_preserve_annotations prior .supplied, specialization_exposes, specialization_exposes]
      exact introduction_specialized_supplied retag s change
    · rw [← retags_preserve_annotations prior .conversionGoals, specialization_exposes, specialization_exposes]
      exact (retag.specialized_goals s change).2 nonleaf

def introductionRetagTransportRoots : PackedRoots := ⟨IntroductionRetagTransport⟩

abbrev NativeWithIntroductionRetag (first next : NativeCutProof s) : Prop :=
  NativeWithForeignLambdaRetag first next ∨ Compatible introductionRetagTransportRoots.align first next

theorem IntroductionRetagTransport.contextual {first next : NativeCutProof s} (move : IntroductionRetagTransport first next) :
    NativeWithIntroductionRetag first next :=
  .inr (introductionRetagTransportRoots.compatible_of_unital move move.preserves_unital)

theorem nativeWithIntroductionRetag_preserves_unital {first next : NativeCutProof s}
    (move : NativeWithIntroductionRetag first next) : first.inferredMember.unital = next.inferredMember.unital :=
  move.elim nativeWithForeignLambdaRetag_preserves_unital
    (Compatible.preserves_unital_of_roots (roots := introductionRetagTransportRoots) IntroductionRetagTransport.preserves_unital)

private theorem transported_rank_lt {first next : NativeCutProof s} (move : Compatible introductionRetagTransportRoots.align first next) :
    CutSpecializationOrder next.cutSpecializationRank first.cutSpecializationRank := by
  cases move with
  | @atProof A value left right step =>
    have fixed := step.preserves_tree_and_cuts (fun edge => by
      have actual : IntroductionRetagTransport _ _ := edge
      exact ⟨actual.rank.1, actual.rank.2.1⟩)
    have conversions := compatible_preserves_conversionCount (fun edge => by
      have actual : IntroductionRetagTransport _ _ := edge
      exact actual.rank.2.2.1) step
    obtain ⟨_, rfl, supplied⟩ := step.identityAnnotationShift .supplied (fun amount => amount = 0) (fun edge => by
      have actual : IntroductionRetagTransport _ _ := edge
      exact ⟨0, rfl, actual.rank.2.2.2.1.trans (Nat.add_zero _).symm⟩)
    obtain ⟨amount, positive, changed⟩ := step.identityAnnotationShift .conversionGoals (fun amount => 0 < amount)
      (fun {_ _ _ _ _ before after} edge => by
        have actual : IntroductionRetagTransport _ _ := edge
        have smaller := actual.rank.2.2.2.2
        change after.identityAnnotationCount .conversionGoals < before.identityAnnotationCount .conversionGoals at smaller
        exact ⟨before.identityAnnotationCount .conversionGoals - after.identityAnnotationCount .conversionGoals,
          by omega, by omega⟩)
    have core : (⟨A, value, left⟩ : NativeCutProof s).endpointReplayRank = (⟨A, value, right⟩ : NativeCutProof s).endpointReplayRank :=
      Prod.ext (Prod.ext (congrArg sizeOf fixed.1) fixed.2) conversions
    change left.identityAnnotationCount .conversionGoals = right.identityAnnotationCount .conversionGoals + amount at changed
    have smaller : right.identityAnnotationCount .conversionGoals < left.identityAnnotationCount .conversionGoals := by omega
    unfold cutSpecializationRank
    rw [core, supplied.trans (Nat.add_zero _)]
    exact .left _ _ (.right _ smaller)

theorem nativeWithIntroductionRetag_rank_lt {first next : NativeCutProof s}
    (move : NativeWithIntroductionRetag first next) : CutSpecializationOrder next.cutSpecializationRank first.cutSpecializationRank :=
  move.elim nativeWithForeignLambdaRetag_rank_lt transported_rank_lt

theorem nativeWithIntroductionRetag_stronglyNormalizing :
    WellFounded (fun next first : NativeCutProof s => NativeWithIntroductionRetag first next) :=
  Subrelation.wf (fun move => nativeWithIntroductionRetag_rank_lt move) (InvImage.wf cutSpecializationRank
    (Prod.lex (Prod.lex (Prod.lex (Prod.lex (Prod.lex Nat.lt_wfRel Nat.lt_wfRel) Nat.lt_wfRel) Nat.lt_wfRel)
      Nat.lt_wfRel) Nat.lt_wfRel).wf)

private theorem include_original {first next : NativeCutProof s} (move : NativeWithCutSpecialization first next) :
    NativeWithIntroductionRetag first next := .inl (.inl move)

private theorem introductionRetag_expands {first next : NativeCutProof s} (move : NativeWithIntroductionRetag first next) :
    SymmetricConversion NativeWithForeignLambdaRetag first next := by
  rcases move with old | transport
  · exact .single (.inl old)
  · have rootSpan {siteContext : Presheaf.{0}} {m : Nat} {scope : Telescope siteContext m} {before after : NativeCutProof scope}
        (edge : introductionRetagTransportRoots.moves before after) :
        ∃ origin, ReductionPath (Compatible cutSpecializationPackedRoots) origin before ∧
          ReductionPath (Compatible cutSpecializationPackedRoots) origin after := by
      have actual : IntroductionRetagTransport before after := edge
      obtain ⟨origin, first, second⟩ := actual.witnessed_span
      exact ⟨origin, first.lift id (fun move => .single (nativeWithCutSpecialization_iff_compatible.mp move)),
        second.lift id (fun move => .single (nativeWithCutSpecialization_iff_compatible.mp move))⟩
    obtain ⟨_, left, right⟩ := introductionRetagTransportRoots.lift_root_span_of_unital
      (fun edge => nativeWithCutSpecialization_preserves_unital (nativeWithCutSpecialization_iff_compatible.mpr edge))
      rootSpan transport
    have original {a b : NativeCutProof s} (path : ReductionPath (Compatible cutSpecializationPackedRoots) a b) :
        SymmetricConversion NativeWithForeignLambdaRetag a b :=
      SymmetricConversion.of_path (path.lift id (fun edge => .single (.inl (nativeWithCutSpecialization_iff_compatible.mpr edge))))
    exact (original left).reverse.trans (original right)

/-- The extra directed transport preserves precisely the original
finite native conversion in every dependent context. -/
theorem nativeWithIntroductionRetag_conversion_iff {first next : NativeCutProof s} :
    SymmetricConversion NativeWithIntroductionRetag first next ↔ SymmetricConversion NativeWithForeignLambdaRetag first next := by
  constructor
  · intro path
    exact path.lift id (fun edge => edge.elim introductionRetag_expands (fun reverse => (introductionRetag_expands reverse).reverse))
  · intro path
    exact path.lift id (fun edge => .single (edge.imp Or.inl Or.inl))

/-- Both actual structural schedules of a supplied retag in a nonempty
lambda/Path introduction spine reach the same literal specialized proof. -/
theorem structural_introduction_retag_peak_joins {old : Presheaf.{0}} {source : Telescope old k}
    {A : Small old} {a : Section A} {before after : NativeJudgement false source a}
    (retag : IntroductionRetag before after) (nonleaf : before.tree ≠ .node .leaf [])
    {change : Map c old} (code : MixedSubstitution.Code c source change) :
    ReductionJoin NativeWithIntroductionRetag ((packedCutFree before).structuralSpecialization s change)
      ((packedCutFree after).underSubstitution s code) := by
  have residual := IntroductionRetagTransport.witnessed (s := s) retag nonleaf code (.refl _)
  exact ⟨_, .single residual.contextual, (structural_steps ((packedCutFree after).structuralSpecialization_reaches s code)).lift id
    (fun move => .single (include_original move))⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof
