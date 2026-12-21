import CubicalNativeForeignSpecializationObstruction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open FormationCompiler (Derivation UnitalPullStep)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin ReductionPath)
open NativeJudgement (IdentityAnnotationCount)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}

private def lambdaWithSuppliedBody {domain : Small c} {family : Small domain.family.total}
    (head : Derivation c domain) (tail : Derivation domain.family.total family) (body : Section family) : NativeCutProof s :=
  packedCutFree (.lambda head (.supplied tail body))

/-- Transport an actual supplied-body retag through structural specialization
of its lambda. The original code fixes the target scope. Any compatible
supplied retags already performed on the specialized proof are retained. -/
inductive ForeignLambdaRetag : NativeCutProof s → NativeCutProof s → Prop where
  | witnessed {old : Presheaf.{0}} {k : Nat} {source : Telescope old k}
      {domain : Small old} {family : Small domain.family.total} (head : Derivation old domain)
      {first next : Derivation domain.family.total family} (tailRetag : UnitalPullStep first next) (body : Section family)
      {change : Map c old} (code : MixedSubstitution.Code c source change) (foreign : old ≠ c)
      {retagged : NativeCutProof s}
      (prior : ReductionPath (Compatible suppliedUnitalRoots.align)
        ((lambdaWithSuppliedBody (s := source) head first body).structuralSpecialization s change) retagged) :
      ForeignLambdaRetag retagged ((lambdaWithSuppliedBody (s := source) head next body).structuralSpecialization s change)

theorem ForeignLambdaRetag.after_retag {first next result : NativeCutProof s} (move : ForeignLambdaRetag first result)
    (retag : Compatible suppliedUnitalRoots.align first next) : ForeignLambdaRetag next result := by
  cases move with
  | witnessed head tail body code foreign prior => exact .witnessed head tail body code foreign (prior.trans (.single retag))

private theorem structural_steps {first next : NativeCutProof s} (path : ReductionPath Step first next) :
    ReductionPath NativeWithCutSpecialization first next :=
  path.lift id (fun move => .single (.inl (.inl (.inl (.inl (.inl (.inl (.inl move))))))))

private theorem include_retag {first next : NativeCutProof s} (retag : Compatible suppliedUnitalRoots.align first next) :
    NativeWithCutSpecialization first next := .inl (.inl (.inl (.inl (.inr retag))))

private theorem lambda_body_retag {domain : Small c} {family : Small domain.family.total}
    (head : Derivation c domain) {first next : Derivation domain.family.total family}
    (move : UnitalPullStep first next) (value : Section family) :
    Compatible suppliedUnitalRoots.align (lambdaWithSuppliedBody (s := s) head first value)
      (lambdaWithSuppliedBody head next value) :=
  .atProof (.lambda head (.root (.retag value move)))

/-- Both arms are witnessed in the original native calculus by the
same typed cut and the two orders of structural contraction and retagging. -/
theorem ForeignLambdaRetag.witnessed_span {first next : NativeCutProof s} (move : ForeignLambdaRetag first next) :
    ∃ common, ReductionPath NativeWithCutSpecialization common first ∧ ReductionPath NativeWithCutSpecialization common next := by
  cases move with
  | @witnessed old k source domain family head firstForm nextForm tailRetag body change code foreign start prior =>
    let before := lambdaWithSuppliedBody (s := source) head firstForm body
    let after := lambdaWithSuppliedBody (s := source) head nextForm body
    have inner := lambda_body_retag (s := source) head tailRetag body
    have firstPath := structural_steps (before.structuralSpecialization_reaches s code)
    refine ⟨_, firstPath.trans (prior.lift id (fun move => .single (include_retag move))), ?_⟩
    exact .more (include_retag (inner.underSubstitution s code)) (structural_steps (after.structuralSpecialization_reaches s code))

private theorem path_unital_eq {first next : NativeCutProof s} (path : ReductionPath NativeWithCutSpecialization first next) :
    first.inferredMember.unital = next.inferredMember.unital := by
  induction path with
  | refl => rfl
  | more move _ ih => exact (nativeWithCutSpecialization_preserves_unital move).trans ih

theorem ForeignLambdaRetag.preserves_unital {first next : NativeCutProof s} (move : ForeignLambdaRetag first next) :
    first.inferredMember.unital = next.inferredMember.unital := by
  obtain ⟨_, left, right⟩ := move.witnessed_span
  exact (path_unital_eq left).symm.trans (path_unital_eq right)

private theorem cast_preserves_annotations {A : Small c} {a b : Section A} (same : a = b)
    (proof : NativeJudgement false s a) (coordinate : IdentityAnnotationCount) :
    (same ▸ proof : NativeJudgement false s b).allowCuts.identityAnnotationCount coordinate =
      proof.allowCuts.identityAnnotationCount coordinate := by
  cases same
  rfl

private theorem lambdaSpecialization_annotations {old : Presheaf.{0}} {source : Telescope old k}
    {domain : Small old} {family : Small domain.family.total}
    (head : Derivation old domain) (tail : Derivation domain.family.total family) (body : Section family)
    (change : Map c old) (coordinate : IdentityAnnotationCount) :
    ((lambdaWithSuppliedBody (s := source) head tail body).structuralSpecialization s change).proof.identityAnnotationCount coordinate =
      match coordinate with
      | .supplied => 1
      | .conversionGoals => (Derivation.pull (.pi head tail) change).size := by
  let proof : NativeJudgement false source (DependentPiSigma.lambda body) := .lambda head (.supplied tail body)
  change (proof.allowCuts.normalizeCuts.eliminateAlong s change).allowCuts.identityAnnotationCount coordinate = _
  rw [NativeJudgement.normalizeCuts_allowCuts]
  simp only [proof, NativeJudgement.eliminateAlong, NativeJudgement.finish, cast_preserves_annotations]
  cases coordinate <;> simp only [NativeJudgement.identityAnnotationCount, NativeJudgement.allowCuts,
    NativeJudgement.formation, Nat.zero_add, Nat.add_zero]

private theorem lambdaSpecialization_core {old : Presheaf.{0}} {source : Telescope old k}
    {domain : Small old} {family : Small domain.family.total}
    (head : Derivation old domain) (tail : Derivation domain.family.total family) (body : Section family)
    (change : Map c old) :
    let proof := (lambdaWithSuppliedBody (s := source) head tail body).structuralSpecialization s change
    proof.proof.tree = .node .lambda [.node .leaf []] ∧ proof.proof.explicitCuts = 0 ∧ proof.proof.conversionCount = 1 := by
  intro proof
  constructor
  · rw [structuralSpecialization_tree]
    rfl
  · refine ⟨NativeJudgement.allowCuts_count _, ?_⟩
    change (NativeJudgement.eliminateAlong
      (NativeJudgement.lambda head (.supplied tail body) : NativeJudgement false source _).allowCuts.normalizeCuts
      s change).allowCuts.conversionCount = 1
    rw [NativeJudgement.normalizeCuts_allowCuts, NativeJudgement.eliminateAlong_conversionCount]
    rfl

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

/-- Transported retagging keeps the logical tree and proof-node counts.
Only the total size of actual conversion annotations strictly decreases. -/
theorem ForeignLambdaRetag.rank {first next : NativeCutProof s} (move : ForeignLambdaRetag first next) :
    first.proof.tree = next.proof.tree ∧ first.proof.explicitCuts = next.proof.explicitCuts ∧
      first.proof.conversionCount = next.proof.conversionCount ∧
      first.proof.identityAnnotationCount .supplied = next.proof.identityAnnotationCount .supplied ∧
      next.proof.identityAnnotationCount .conversionGoals < first.proof.identityAnnotationCount .conversionGoals := by
  cases move with
  | @witnessed old k source domain family head firstForm nextForm tailRetag body change code foreign start prior =>
    obtain ⟨trees, cuts, conversions⟩ := suppliedRetagPath_invariants prior
    obtain ⟨firstTree, firstCuts, firstConversions⟩ := lambdaSpecialization_core (s := s) (source := source) head firstForm body change
    obtain ⟨nextTree, nextCuts, nextConversions⟩ := lambdaSpecialization_core (s := s) (source := source) head nextForm body change
    refine ⟨trees.symm.trans (firstTree.trans nextTree.symm), cuts.symm.trans (firstCuts.trans nextCuts.symm),
      conversions.symm.trans (firstConversions.trans nextConversions.symm), ?_, ?_⟩
    · rw [← retags_preserve_annotations prior .supplied, lambdaSpecialization_annotations, lambdaSpecialization_annotations]
    · rw [← retags_preserve_annotations prior .conversionGoals, lambdaSpecialization_annotations, lambdaSpecialization_annotations]
      have smaller := tailRetag.decreases
      change head.size + nextForm.size + 1 + 1 < head.size + firstForm.size + 1 + 1
      omega

def foreignLambdaRetagRoots : PackedRoots := ⟨ForeignLambdaRetag⟩

abbrev NativeWithForeignLambdaRetag (first next : NativeCutProof s) : Prop :=
  NativeWithCutSpecialization first next ∨ Compatible foreignLambdaRetagRoots.align first next

theorem ForeignLambdaRetag.contextual {first next : NativeCutProof s} (move : ForeignLambdaRetag first next) :
    NativeWithForeignLambdaRetag first next :=
  .inr (foreignLambdaRetagRoots.compatible_of_unital move move.preserves_unital)

theorem nativeWithForeignLambdaRetag_preserves_unital {first next : NativeCutProof s}
    (move : NativeWithForeignLambdaRetag first next) : first.inferredMember.unital = next.inferredMember.unital :=
  move.elim nativeWithCutSpecialization_preserves_unital
    (Compatible.preserves_unital_of_roots (roots := foreignLambdaRetagRoots) ForeignLambdaRetag.preserves_unital)

private theorem transported_rank_lt {first next : NativeCutProof s} (move : Compatible foreignLambdaRetagRoots.align first next) :
    CutSpecializationOrder next.cutSpecializationRank first.cutSpecializationRank := by
  cases move with
  | @atProof A value left right step =>
    have fixed := step.preserves_tree_and_cuts (fun edge => by
      have actual : ForeignLambdaRetag _ _ := edge
      exact ⟨actual.rank.1, actual.rank.2.1⟩)
    have conversions := compatible_preserves_conversionCount (fun edge => by
      have actual : ForeignLambdaRetag _ _ := edge
      exact actual.rank.2.2.1) step
    obtain ⟨_, rfl, supplied⟩ := step.identityAnnotationShift .supplied (fun amount => amount = 0) (fun edge => by
      have actual : ForeignLambdaRetag _ _ := edge
      exact ⟨0, rfl, actual.rank.2.2.2.1.trans (Nat.add_zero _).symm⟩)
    obtain ⟨amount, positive, changed⟩ := step.identityAnnotationShift .conversionGoals (fun amount => 0 < amount)
      (fun {_ _ _ _ _ before after} edge => by
        have actual : ForeignLambdaRetag _ _ := edge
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

theorem nativeWithForeignLambdaRetag_rank_lt {first next : NativeCutProof s}
    (move : NativeWithForeignLambdaRetag first next) : CutSpecializationOrder next.cutSpecializationRank first.cutSpecializationRank :=
  move.elim nativeWithCutSpecialization_rank_lt transported_rank_lt

theorem nativeWithForeignLambdaRetag_stronglyNormalizing :
    WellFounded (fun next first : NativeCutProof s => NativeWithForeignLambdaRetag first next) :=
  Subrelation.wf (fun move => nativeWithForeignLambdaRetag_rank_lt move) (InvImage.wf cutSpecializationRank
    (Prod.lex (Prod.lex (Prod.lex (Prod.lex (Prod.lex Nat.lt_wfRel Nat.lt_wfRel) Nat.lt_wfRel) Nat.lt_wfRel)
      Nat.lt_wfRel) Nat.lt_wfRel).wf)

private theorem foreignLambdaRetag_expands {first next : NativeCutProof s} (move : NativeWithForeignLambdaRetag first next) :
    SymmetricConversion NativeWithCutSpecialization first next := by
  rcases move with old | transport
  · exact .single (.inl old)
  · have rootSpan {siteContext : Presheaf.{0}} {m : Nat} {scope : Telescope siteContext m} {before after : NativeCutProof scope}
        (edge : foreignLambdaRetagRoots.moves before after) :
        ∃ origin, ReductionPath (Compatible cutSpecializationPackedRoots) origin before ∧
          ReductionPath (Compatible cutSpecializationPackedRoots) origin after := by
      have actual : ForeignLambdaRetag before after := edge
      obtain ⟨origin, first, second⟩ := actual.witnessed_span
      exact ⟨origin, first.lift id (fun move => .single (nativeWithCutSpecialization_iff_compatible.mp move)),
        second.lift id (fun move => .single (nativeWithCutSpecialization_iff_compatible.mp move))⟩
    obtain ⟨_, left, right⟩ := foreignLambdaRetagRoots.lift_root_span_of_unital
      (fun edge => nativeWithCutSpecialization_preserves_unital (nativeWithCutSpecialization_iff_compatible.mpr edge))
      rootSpan transport
    have original {a b : NativeCutProof s} (path : ReductionPath (Compatible cutSpecializationPackedRoots) a b) :
        SymmetricConversion NativeWithCutSpecialization a b :=
      SymmetricConversion.of_path (path.lift id (fun edge => .single (nativeWithCutSpecialization_iff_compatible.mpr edge)))
    exact (original left).reverse.trans (original right)

/-- The extra directed transport preserves precisely the original
finite native conversion in every dependent context. -/
theorem nativeWithForeignLambdaRetag_conversion_iff {first next : NativeCutProof s} :
    SymmetricConversion NativeWithForeignLambdaRetag first next ↔ SymmetricConversion NativeWithCutSpecialization first next := by
  constructor
  · intro path
    exact path.lift id (fun edge => edge.elim foreignLambdaRetag_expands (fun reverse => (foreignLambdaRetag_expands reverse).reverse))
  · intro path
    exact path.lift id (fun edge => .single (edge.imp Or.inl Or.inl))

/-- The literal cut arm and the literal structural-first reduct now
join at the actual specialized lambda with the retagged body. -/
theorem foreignLambda_structural_retag_peak_joins {old : Presheaf.{0}} {source : Telescope old k}
    {domain : Small old} {family : Small domain.family.total}
    (head : Derivation old domain) {first next : Derivation domain.family.total family}
    (retag : UnitalPullStep first next) (body : Section family)
    {change : Map c old} (code : MixedSubstitution.Code c source change) (foreign : old ≠ c) :
    let before := lambdaWithSuppliedBody (s := source) head first body
    let after := lambdaWithSuppliedBody (s := source) head next body
    ReductionJoin NativeWithForeignLambdaRetag (before.structuralSpecialization s change) (after.underSubstitution s code) := by
  intro before after
  have residual := ForeignLambdaRetag.witnessed (s := s) head retag body code foreign (.refl _)
  exact ⟨after.structuralSpecialization s change, .single residual.contextual,
    (structural_steps (after.structuralSpecialization_reaches s code)).lift id (fun move => .single (.inl move))⟩

theorem foreignLambda_retag_repair_commutes {first retagged result : NativeCutProof s} (repair : ForeignLambdaRetag first result)
    (retag : Compatible suppliedUnitalRoots.align first retagged) : ReductionJoin NativeWithForeignLambdaRetag result retagged :=
  ⟨result, .refl _, .single (repair.after_retag retag).contextual⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof
