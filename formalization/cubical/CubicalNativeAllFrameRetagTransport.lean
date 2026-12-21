import CubicalNativeSpecializedLeafWeight

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin ReductionPath)
open NativeJudgement (leafAnnotationWeight)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}

/-- Execute one actual supplied formation contraction before specializing
any native cut-free proof frame, and orient the resulting exact square. -/
inductive AllFrameRetagTransport : NativeCutProof s → NativeCutProof s → Prop where
  | witnessed {old : Presheaf.{0}} {k : Nat} {source : Telescope old k} {A : Small old} {value : Section A}
      {before after : NativeJudgement false source value}
      (retag : Compatible suppliedUnitalRoots.align (packedCutFree before) (packedCutFree after))
      {change : Map c old} (code : MixedSubstitution.Code c source change) :
      AllFrameRetagTransport ((packedCutFree before).structuralSpecialization s change)
        ((packedCutFree after).structuralSpecialization s change)

private theorem original_structural {first next : NativeCutProof s} (path : ReductionPath Step first next) :
    ReductionPath NativeWithCutSpecialization first next :=
  path.lift id (fun edge => .single (.inl (.inl (.inl (.inl (.inl (.inl (.inl edge))))))))

theorem AllFrameRetagTransport.witnessed_span {first next : NativeCutProof s}
    (move : AllFrameRetagTransport first next) :
    ∃ source, ReductionPath NativeWithCutSpecialization source first ∧ ReductionPath NativeWithCutSpecialization source next := by
  cases move with
  | @witnessed old k source A value before after retag change code =>
    let left := packedCutFree before
    let right := packedCutFree after
    have under : NativeWithCutSpecialization (left.underSubstitution s code) (right.underSubstitution s code) :=
      .inl (.inl (.inl (.inl (.inr (retag.underSubstitution s code)))))
    exact ⟨_, original_structural (left.structuralSpecialization_reaches s code),
      .more under (original_structural (right.structuralSpecialization_reaches s code))⟩

private theorem original_unital {first next : NativeCutProof s} (path : ReductionPath NativeWithCutSpecialization first next) :
    first.inferredMember.unital = next.inferredMember.unital := by
  induction path with
  | refl => rfl
  | more edge _ tail => exact (nativeWithCutSpecialization_preserves_unital edge).trans tail

theorem AllFrameRetagTransport.preserves_unital {first next : NativeCutProof s} (move : AllFrameRetagTransport first next) :
    first.inferredMember.unital = next.inferredMember.unital := by
  obtain ⟨_, left, right⟩ := move.witnessed_span
  exact (original_unital left).symm.trans (original_unital right)

theorem AllFrameRetagTransport.rankParts {first next : NativeCutProof s} (move : AllFrameRetagTransport first next) :
    first.proof.tree = next.proof.tree ∧ first.proof.explicitCuts = next.proof.explicitCuts ∧
      first.proof.conversionCount = next.proof.conversionCount ∧
      first.proof.identityAnnotationCount .supplied = next.proof.identityAnnotationCount .supplied ∧
      next.proof.identityAnnotationCount .conversionGoals ≤ first.proof.identityAnnotationCount .conversionGoals ∧
      next.proof.leafAnnotationWeight .formationSize false < first.proof.leafAnnotationWeight .formationSize false := by
  cases move with
  | witnessed retag code => exact cutFree_suppliedRetag_specialized_rank_parts retag s _

def allFrameRetagRoots : PackedRoots := ⟨AllFrameRetagTransport⟩

abbrev NativeWithAllFrameRetag (first next : NativeCutProof s) : Prop :=
  NativeWithIntroductionRetag first next ∨ Compatible allFrameRetagRoots.align first next

theorem AllFrameRetagTransport.contextual {first next : NativeCutProof s} (move : AllFrameRetagTransport first next) :
    NativeWithAllFrameRetag first next := .inr (allFrameRetagRoots.compatible_of_unital move move.preserves_unital)

theorem nativeWithAllFrameRetag_preserves_unital {first next : NativeCutProof s} (move : NativeWithAllFrameRetag first next) :
    first.inferredMember.unital = next.inferredMember.unital :=
  move.elim nativeWithIntroductionRetag_preserves_unital
    (Compatible.preserves_unital_of_roots (roots := allFrameRetagRoots) AllFrameRetagTransport.preserves_unital)

/-- For every cut-free body and every actual supplied retag in it, the
competing structural-cut and retag-first arms reach the same proof. -/
theorem structural_allFrame_retag_peak_joins {old : Presheaf.{0}} {source : Telescope old k}
    {A : Small old} {value : Section A} {before after : NativeJudgement false source value}
    (retag : Compatible suppliedUnitalRoots.align (packedCutFree before) (packedCutFree after))
    {change : Map c old} (code : MixedSubstitution.Code c source change) :
    ReductionJoin NativeWithAllFrameRetag ((packedCutFree before).structuralSpecialization s change)
      ((packedCutFree after).underSubstitution s code) := by
  have residual := AllFrameRetagTransport.witnessed (s := s) retag code
  exact ⟨_, .single residual.contextual, (original_structural ((packedCutFree after).structuralSpecialization_reaches s code)).lift id
    (fun move => .single (.inl (.inl (.inl move))))⟩

/-- This is the old finite rank through conversion-goal sizes. -/
abbrev RetagPrefixOrder := Prod.Lex (Prod.Lex AdministrativeCoreOrder Nat.lt) Nat.lt

/-- Replace the final skeleton coordinate by the actual sum of the
formation sizes on supplied leaves. This distinguishes transport even
when every generated conversion goal is unchanged. -/
def allFrameRetagRank (proof : NativeCutProof s) : ((((Nat × Nat) × Nat) × Nat) × Nat) × Nat :=
  (((((proof.proof.tree.computedSize, proof.proof.explicitCuts), proof.proof.conversionCount),
    proof.proof.identityAnnotationCount .supplied), proof.proof.identityAnnotationCount .conversionGoals),
    proof.proof.leafAnnotationWeight .formationSize false)

theorem allFrameRetagRank_exact (proof : NativeCutProof s) :
    proof.allFrameRetagRank = (proof.cutSpecializationRank.1, proof.proof.leafAnnotationWeight .formationSize false) := by
  simp only [allFrameRetagRank, cutSpecializationRank, endpointReplayRank, NativeJudgement.RuleTree.computedSize_exact]

abbrev AllFrameRetagOrder := Prod.Lex RetagPrefixOrder Nat.lt

private theorem compatible_core_eq {roots : PackedRoots}
    (fixed : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {first next : NativeCutProof s},
      roots.moves first next → first.proof.tree = next.proof.tree ∧ first.proof.explicitCuts = next.proof.explicitCuts ∧
        first.proof.conversionCount = next.proof.conversionCount)
    {first next : NativeCutProof s} (move : Compatible roots.align first next) : first.endpointReplayRank = next.endpointReplayRank := by
  cases move with
  | atProof step =>
    have treeCuts := step.preserves_tree_and_cuts (fun edge => ⟨(fixed edge).1, (fixed edge).2.1⟩)
    have conversions := compatible_preserves_conversionCount (fun edge => (fixed edge).2.2) step
    exact Prod.ext (Prod.ext (congrArg sizeOf treeCuts.1) treeCuts.2) conversions

private theorem compatible_prefix_of_goals_lt {roots : PackedRoots}
    (fixed : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {first next : NativeCutProof s},
      roots.moves first next → first.proof.tree = next.proof.tree ∧ first.proof.explicitCuts = next.proof.explicitCuts ∧
        first.proof.conversionCount = next.proof.conversionCount ∧
        first.proof.identityAnnotationCount .supplied = next.proof.identityAnnotationCount .supplied ∧
        next.proof.identityAnnotationCount .conversionGoals < first.proof.identityAnnotationCount .conversionGoals)
    {first next : NativeCutProof s} (move : Compatible roots.align first next) :
    RetagPrefixOrder next.cutSpecializationRank.1 first.cutSpecializationRank.1 := by
  have core := compatible_core_eq (fun edge => ⟨(fixed edge).1, (fixed edge).2.1, (fixed edge).2.2.1⟩) move
  cases move with
  | @atProof A value left right step =>
    obtain ⟨_, rfl, supplied⟩ := step.identityAnnotationShift .supplied (fun delta => delta = 0) (fun edge =>
      ⟨0, rfl, (fixed edge).2.2.2.1.trans (Nat.add_zero _).symm⟩)
    obtain ⟨delta, positive, goals⟩ := step.identityAnnotationShift .conversionGoals (fun delta => 0 < delta)
      (fun {_ _ _ _ _ before after} edge => by
        have smaller := (fixed edge).2.2.2.2
        change after.identityAnnotationCount .conversionGoals < before.identityAnnotationCount .conversionGoals at smaller
        exact ⟨before.identityAnnotationCount .conversionGoals - after.identityAnnotationCount .conversionGoals, by omega, by omega⟩)
    have smaller : right.identityAnnotationCount .conversionGoals < left.identityAnnotationCount .conversionGoals := by omega
    simp only [cutSpecializationRank]
    rw [core, supplied.trans (Nat.add_zero _)]
    exact .right _ smaller

private def leafSuppliedDecrease : NativeJudgement.RootRelation :=
  ⟨fun first next => leafSpecializationRoots.align.moves first next ∧
    next.identityAnnotationCount .supplied < first.identityAnnotationCount .supplied⟩

private def leafGoalDecrease : NativeJudgement.RootRelation :=
  ⟨fun first next => leafSpecializationRoots.align.moves first next ∧
    first.identityAnnotationCount .supplied = next.identityAnnotationCount .supplied ∧
      next.identityAnnotationCount .conversionGoals < first.identityAnnotationCount .conversionGoals⟩

private theorem leaf_prefix_lt {first next : NativeCutProof s} (move : Compatible leafSpecializationRoots.align first next) :
    RetagPrefixOrder next.cutSpecializationRank.1 first.cutSpecializationRank.1 := by
  have core := compatible_core_eq (fun edge => LeafSpecializationCoherence.core_invariants edge) move
  cases move with
  | @atProof A value left right step =>
    have split := (step.weakenRoots (nextRules := leafSuppliedDecrease.union leafGoalDecrease) (fun edge => by
      have actual : LeafSpecializationCoherence _ _ := edge
      exact actual.decreases_annotations.imp (fun smaller => ⟨edge, smaller⟩) (fun smaller => ⟨edge, smaller⟩))).splitUnion
    rcases split with restoresVariable | restoresGoal
    · obtain ⟨amount, positive, shifted⟩ := restoresVariable.identityAnnotationShift .supplied (fun amount => 0 < amount)
        (fun {_ _ _ _ _ before after} edge => by
          have smaller : after.identityAnnotationCount .supplied < before.identityAnnotationCount .supplied := edge.2
          exact ⟨before.identityAnnotationCount .supplied - after.identityAnnotationCount .supplied, by omega, by omega⟩)
      have smaller : right.identityAnnotationCount .supplied < left.identityAnnotationCount .supplied := by omega
      simp only [cutSpecializationRank]
      rw [core]
      exact .left _ _ (.right _ smaller)
    · obtain ⟨amount, positive, shifted⟩ := restoresGoal.identityAnnotationShift .conversionGoals (fun amount => 0 < amount)
        (fun {_ _ _ _ _ before after} edge => by
          have smaller : after.identityAnnotationCount .conversionGoals < before.identityAnnotationCount .conversionGoals := edge.2.2
          exact ⟨before.identityAnnotationCount .conversionGoals - after.identityAnnotationCount .conversionGoals, by omega, by omega⟩)
      obtain ⟨_, rfl, supplied⟩ := restoresGoal.identityAnnotationShift .supplied (fun delta => delta = 0)
        (fun {_ _ _ _ _ before after} edge => by
          have fixed : before.identityAnnotationCount .supplied = after.identityAnnotationCount .supplied := edge.2.1
          exact ⟨0, rfl, fixed.trans (Nat.add_zero _).symm⟩)
      have smaller : right.identityAnnotationCount .conversionGoals < left.identityAnnotationCount .conversionGoals := by omega
      simp only [cutSpecializationRank]
      rw [core, supplied.trans (Nat.add_zero _)]
      exact .right _ smaller

private theorem composite_prefix_lt {first next : NativeCutProof s} (move : Compatible compositeSpecializationRoots.align first next) :
    RetagPrefixOrder next.cutSpecializationRank.1 first.cutSpecializationRank.1 := by
  cases move with
  | @atProof A value left right step =>
    have fixed := step.preserves_tree_and_cuts (fun edge => by
      have actual : CompositeSpecializationCoherence _ _ := edge
      exact ⟨actual.rank.1, actual.rank.2.1⟩)
    have smaller := step.decreases_conversions (fun edge => by
      have actual : CompositeSpecializationCoherence _ _ := edge
      exact actual.rank.2.2)
    have core : AdministrativeCoreOrder (⟨A, value, right⟩ : NativeCutProof s).endpointReplayRank
        (⟨A, value, left⟩ : NativeCutProof s).endpointReplayRank := by
      unfold endpointReplayRank
      rw [fixed.1, fixed.2]
      exact .right _ smaller
    exact .left _ _ (.left _ _ core)

/-- Every previously installed step lowers the lexicographic prefix, or
is an actual compatible supplied retag, which lowers the leaf measure. -/
theorem introductionRetag_prefix_lt_or_supplied {first next : NativeCutProof s} (move : NativeWithIntroductionRetag first next) :
    RetagPrefixOrder next.cutSpecializationRank.1 first.cutSpecializationRank.1 ∨
      Compatible suppliedUnitalRoots.align first next := by
  rcases move with ((((base | composite) | leaf) | foreign) | intro)
  · exact (administrativeCore_decreases_or_retags base).imp (fun core => .left _ _ (.left _ _ core)) id
  · exact .inl (composite_prefix_lt composite)
  · exact .inl (leaf_prefix_lt leaf)
  · exact .inl (compatible_prefix_of_goals_lt (fun edge => ForeignLambdaRetag.rank edge) foreign)
  · exact .inl (compatible_prefix_of_goals_lt (fun edge => IntroductionRetagTransport.rank edge) intro)

private theorem introRank_supplied {first next : NativeCutProof s} (move : Compatible suppliedUnitalRoots.align first next) :
    AllFrameRetagOrder next.allFrameRetagRank first.allFrameRetagRank := by
  obtain ⟨tree, cuts, conversions⟩ := suppliedRetagPath_invariants (.single move)
  have core : first.endpointReplayRank = next.endpointReplayRank := Prod.ext (Prod.ext (congrArg sizeOf tree) cuts) conversions
  cases move with
  | @atProof A value left right step =>
    obtain ⟨delta, positive, shift⟩ := step.suppliedRetag_leafAnnotationWeight .formationSize false
    have smaller : right.leafAnnotationWeight .formationSize false < left.leafAnnotationWeight .formationSize false := by
      change 0 < delta at positive
      omega
    obtain ⟨_, rfl, supplied⟩ := step.identityAnnotationShift .supplied (fun delta => delta = 0) (fun edge => by
      have actual : SuppliedUnitalStep _ _ := edge
      cases actual
      exact ⟨0, rfl, rfl⟩)
    obtain ⟨_, rfl, goals⟩ := step.identityAnnotationShift .conversionGoals (fun delta => delta = 0) (fun edge => by
      have actual : SuppliedUnitalStep _ _ := edge
      cases actual
      exact ⟨0, rfl, rfl⟩)
    simp only [allFrameRetagRank_exact, cutSpecializationRank]
    rw [core, supplied.trans (Nat.add_zero _), goals.trans (Nat.add_zero _)]
    exact .right _ smaller

private theorem withIntro_rank_lt {first next : NativeCutProof s} (move : NativeWithIntroductionRetag first next) :
    AllFrameRetagOrder next.allFrameRetagRank first.allFrameRetagRank := by
  rcases introductionRetag_prefix_lt_or_supplied move with drops | retag
  · rw [allFrameRetagRank_exact, allFrameRetagRank_exact]
    exact .left _ _ drops
  · exact introRank_supplied retag

private theorem compatible_leafSize_lt {roots : PackedRoots}
    (decrease : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {first next : NativeCutProof s},
      roots.moves first next → next.proof.leafAnnotationWeight .formationSize false <
        first.proof.leafAnnotationWeight .formationSize false)
    {A : Small c} {a : Section A} {first next : NativeJudgement true s a}
    (move : NativeJudgement.CompatibleStep roots.align first next) :
    next.leafAnnotationWeight .formationSize false < first.leafAnnotationWeight .formationSize false := by
  induction move with
  | root edge => exact decrease edge
  | pathEndpoint body fit side step others ih =>
    cases side
    · simp only [leafAnnotationWeight, others true (by decide)]; omega
    · simp only [leafAnnotationWeight, others false (by decide)]; omega
  | kanWall faces form base fit row step others ih =>
    simp only [leafAnnotationWeight]
    exact Nat.add_lt_add_left (LexicalRussell.Direct.CutSource.wallWeight_lt_at row ih
      (fun i off => congrArg (leafAnnotationWeight .formationSize false) (others i off))) _
  | _ => simp only [leafAnnotationWeight] <;> omega

private theorem transported_rank_lt {first next : NativeCutProof s} (move : Compatible allFrameRetagRoots.align first next) :
    AllFrameRetagOrder next.allFrameRetagRank first.allFrameRetagRank := by
  have core := compatible_core_eq
    (fun edge => ⟨(AllFrameRetagTransport.rankParts edge).1, (AllFrameRetagTransport.rankParts edge).2.1,
      (AllFrameRetagTransport.rankParts edge).2.2.1⟩) move
  cases move with
  | @atProof A value left right step =>
    obtain ⟨_, rfl, supplied⟩ := step.identityAnnotationShift .supplied (fun delta => delta = 0) (fun edge => by
      have actual : AllFrameRetagTransport _ _ := edge
      exact ⟨0, rfl, actual.rankParts.2.2.2.1.trans (Nat.add_zero _).symm⟩)
    obtain ⟨delta, _, goals⟩ := step.identityAnnotationShift .conversionGoals (fun _ => True)
      (fun {_ _ _ _ _ before after} edge => by
        have actual : AllFrameRetagTransport _ _ := edge
        have weak := actual.rankParts.2.2.2.2.1
        change after.identityAnnotationCount .conversionGoals ≤ before.identityAnnotationCount .conversionGoals at weak
        exact ⟨before.identityAnnotationCount .conversionGoals - after.identityAnnotationCount .conversionGoals, trivial, by omega⟩)
    have smaller := compatible_leafSize_lt (fun edge => (AllFrameRetagTransport.rankParts edge).2.2.2.2.2) step
    simp only [allFrameRetagRank_exact, cutSpecializationRank]
    rw [core, supplied.trans (Nat.add_zero _)]
    by_cases equal : delta = 0
    · rw [goals, equal, Nat.add_zero]
      exact .right _ smaller
    · have strict : right.identityAnnotationCount .conversionGoals < left.identityAnnotationCount .conversionGoals := by omega
      exact .left _ _ (.right _ strict)

theorem nativeWithAllFrameRetag_rank_lt {first next : NativeCutProof s} (move : NativeWithAllFrameRetag first next) :
    AllFrameRetagOrder next.allFrameRetagRank first.allFrameRetagRank :=
  move.elim withIntro_rank_lt transported_rank_lt

theorem nativeWithAllFrameRetag_stronglyNormalizing :
    WellFounded (fun next first : NativeCutProof s => NativeWithAllFrameRetag first next) :=
  Subrelation.wf (fun move => nativeWithAllFrameRetag_rank_lt move) (InvImage.wf allFrameRetagRank
    (Prod.lex (Prod.lex (Prod.lex (Prod.lex (Prod.lex Nat.lt_wfRel Nat.lt_wfRel) Nat.lt_wfRel) Nat.lt_wfRel)
      Nat.lt_wfRel) Nat.lt_wfRel).wf)

private theorem allFrameRetag_expands {first next : NativeCutProof s} (move : NativeWithAllFrameRetag first next) :
    SymmetricConversion NativeWithIntroductionRetag first next := by
  rcases move with old | transport
  · exact .single (.inl old)
  · have rootSpan {siteContext : Presheaf.{0}} {m : Nat} {scope : Telescope siteContext m} {before after : NativeCutProof scope}
        (edge : allFrameRetagRoots.moves before after) :
        ∃ origin, ReductionPath (Compatible cutSpecializationPackedRoots) origin before ∧
          ReductionPath (Compatible cutSpecializationPackedRoots) origin after := by
      have actual : AllFrameRetagTransport before after := edge
      obtain ⟨origin, first, second⟩ := actual.witnessed_span
      exact ⟨origin, first.lift id (fun move => .single (nativeWithCutSpecialization_iff_compatible.mp move)),
        second.lift id (fun move => .single (nativeWithCutSpecialization_iff_compatible.mp move))⟩
    obtain ⟨_, left, right⟩ := allFrameRetagRoots.lift_root_span_of_unital
      (fun edge => nativeWithCutSpecialization_preserves_unital (nativeWithCutSpecialization_iff_compatible.mpr edge))
      rootSpan transport
    have original {a b : NativeCutProof s} (path : ReductionPath (Compatible cutSpecializationPackedRoots) a b) :
        SymmetricConversion NativeWithIntroductionRetag a b :=
      SymmetricConversion.of_path (path.lift id (fun edge => .single (.inl (.inl (nativeWithCutSpecialization_iff_compatible.mpr edge)))))
    exact (original left).reverse.trans (original right)

/-- The witnessed transport adds no equation to the old native finite
symmetric conversion, including under arbitrary compatible contexts. -/
theorem nativeWithAllFrameRetag_conversion_iff {first next : NativeCutProof s} :
    SymmetricConversion NativeWithAllFrameRetag first next ↔ SymmetricConversion NativeWithIntroductionRetag first next := by
  constructor
  · intro path
    exact path.lift id (fun edge => edge.elim allFrameRetag_expands (fun reverse => (allFrameRetag_expands reverse).reverse))
  · intro path
    exact path.lift id (fun edge => .single (edge.imp Or.inl Or.inl))

/-- The union is compatible at every actual native proof position. -/
def allFrameRetagPackedRoots : NativeJudgement.RootRelation :=
  ((cutSpecializationPackedRoots.union foreignLambdaRetagRoots.align).union introductionRetagTransportRoots.align).union allFrameRetagRoots.align

theorem compatible_union_iff {left right : NativeJudgement.RootRelation} {first next : NativeCutProof s} :
    Compatible (left.union right) first next ↔ Compatible left first next ∨ Compatible right first next := by
  constructor
  · intro both
    cases both with
    | atProof edge => exact edge.splitUnion.imp Compatible.atProof Compatible.atProof
  · rintro (one | two)
    · exact one.weakenRoots Or.inl
    · exact two.weakenRoots Or.inr

theorem nativeWithAllFrameRetag_iff_compatible {first next : NativeCutProof s} :
    NativeWithAllFrameRetag first next ↔ Compatible allFrameRetagPackedRoots first next := by
  unfold allFrameRetagPackedRoots
  rw [compatible_union_iff, compatible_union_iff, compatible_union_iff, ← nativeWithCutSpecialization_iff_compatible]

/-- Exact reductions transport through a typed premise, including one
selected row of a dependent endpoint or wall table. -/
theorem allFrameRetag_path_underPremise {A : Small c} {value : Section A}
    {first next : NativeJudgement true s value}
    (path : ReductionPath NativeWithAllFrameRetag ⟨A, value, first⟩ ⟨A, value, next⟩)
    {out : Presheaf.{0}} {m : Nat} {target : Telescope out m} {B : Small out} {result : Section B}
    (plug : NativeJudgement true s value → NativeJudgement true target result)
    (position : ∀ {left right}, NativeJudgement.CompatibleStep allFrameRetagPackedRoots left right →
      NativeJudgement.CompatibleStep allFrameRetagPackedRoots (plug left) (plug right)) :
    ReductionPath NativeWithAllFrameRetag ⟨B, result, plug first⟩ ⟨B, result, plug next⟩ := by
  have typed := Compatible.path_atProof_iff.mp (path.lift id (fun move => .single
    (nativeWithAllFrameRetag_iff_compatible.mp move)))
  exact typed.lift (NativeCutProof.mk B result ∘ plug)
    (fun move => .single (nativeWithAllFrameRetag_iff_compatible.mpr (.atProof (position move))))

/-- The exact common reduct is inserted into the same enclosing proof
position; no change to its type, section or ordered siblings is needed. -/
theorem allFrameRetag_join_underPremise {A : Small c} {value : Section A}
    {first next : NativeJudgement true s value}
    (joined : ReductionJoin NativeWithAllFrameRetag ⟨A, value, first⟩ ⟨A, value, next⟩)
    {out : Presheaf.{0}} {m : Nat} {target : Telescope out m} {B : Small out} {result : Section B}
    (plug : NativeJudgement true s value → NativeJudgement true target result)
    (position : ∀ {left right}, NativeJudgement.CompatibleStep allFrameRetagPackedRoots left right →
      NativeJudgement.CompatibleStep allFrameRetagPackedRoots (plug left) (plug right)) :
    ReductionJoin NativeWithAllFrameRetag ⟨B, result, plug first⟩ ⟨B, result, plug next⟩ := by
  have preserves {a b : NativeCutProof s} (path : ReductionPath NativeWithAllFrameRetag a b) :
      a.inferredMember.unital = b.inferredMember.unital := by
    induction path with
    | refl => rfl
    | more move _ tail => exact (nativeWithAllFrameRetag_preserves_unital move).trans tail
  obtain ⟨⟨commonType, commonValue, common⟩, left, right⟩ := joined
  obtain ⟨types, values, _⟩ := InferredMember.mk.inj (preserves left)
  change A = commonType at types
  subst commonType
  have exactValue : value = commonValue := eq_of_heq values
  subst commonValue
  exact ⟨⟨B, result, plug common⟩, allFrameRetag_path_underPremise left plug position,
    allFrameRetag_path_underPremise right plug position⟩

private theorem quoted_of_no_cuts (proof : NativeCutProof s) (noCuts : proof.proof.explicitCuts = 0) :
    proof = packedCutFree proof.proof.normalizeCuts := by
  cases proof with
  | mk type value actual =>
    exact congrArg (NativeCutProof.mk type value) (NativeJudgement.InnermostCut.eq_normal_of_terminal actual
      ((NativeJudgement.InnermostCut.terminal_iff actual).mpr noCuts))

/-- Each actual compatible supplied retag of a packed cut-free proof
becomes a single directed step between its literal specializations. -/
theorem suppliedRetag_structuralSpecialization_step {old : Presheaf.{0}} {source : Telescope old k}
    {first next : NativeCutProof source} (retag : Compatible suppliedUnitalRoots.align first next)
    (noCuts : first.proof.explicitCuts = 0) {change : Map c old} (code : MixedSubstitution.Code c source change) :
    NativeWithAllFrameRetag (first.structuralSpecialization s change) (next.structuralSpecialization s change) := by
  have counts := (suppliedRetagPath_invariants (.single retag)).2.1
  cases retag with
  | @atProof A value left right move =>
    let before : NativeCutProof source := ⟨A, value, left⟩
    let after : NativeCutProof source := ⟨A, value, right⟩
    have exactBefore := quoted_of_no_cuts before noCuts
    have exactAfter := quoted_of_no_cuts after (counts.symm.trans noCuts)
    have sourceRetag : Compatible suppliedUnitalRoots.align before after := .atProof move
    rw [exactBefore, exactAfter] at sourceRetag
    change NativeWithAllFrameRetag (before.structuralSpecialization s change) (after.structuralSpecialization s change)
    rw [exactBefore, exactAfter]
    exact (AllFrameRetagTransport.witnessed sourceRetag code).contextual

/-- A finite sequence of supplied retags, including at different typed
premises, transports to a directed path of actual specialization results. -/
theorem suppliedRetag_structuralSpecialization_path {old : Presheaf.{0}} {source : Telescope old k}
    {first next : NativeCutProof source} (retags : ReductionPath (Compatible suppliedUnitalRoots.align) first next)
    (noCuts : first.proof.explicitCuts = 0) {change : Map c old} (code : MixedSubstitution.Code c source change) :
    ReductionPath NativeWithAllFrameRetag (first.structuralSpecialization s change) (next.structuralSpecialization s change) := by
  induction retags with
  | refl => exact .refl _
  | more edge _ ih =>
    have counts := (suppliedRetagPath_invariants (.single edge)).2.1
    exact .more (suppliedRetag_structuralSpecialization_step edge noCuts code) (ih (counts.symm.trans noCuts))

/-- Discharge the structural body peak for any competing compatible
supplied retag of a cut-free body. Both arms reach the actual specialized
retagged body, even when the endpoint was given as a packed proof. -/
theorem structural_body_suppliedRetag_peak_joins {old : Presheaf.{0}} {source : Telescope old k}
    {A : Small old} {value : Section A} (body : NativeJudgement false source value) {retagged : NativeCutProof source}
    (retag : Compatible suppliedUnitalRoots.align (packedCutFree body) retagged)
    {change : Map c old} (code : MixedSubstitution.Code c source change) :
    ReductionJoin NativeWithAllFrameRetag ((packedCutFree body).structuralSpecialization s change)
      (retagged.underSubstitution s code) :=
  ⟨_, .single (suppliedRetag_structuralSpecialization_step retag (NativeJudgement.allowCuts_count body) code),
    (original_structural (retagged.structuralSpecialization_reaches s code)).lift id
      (fun edge => .single (.inl (.inl (.inl edge))))⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof
