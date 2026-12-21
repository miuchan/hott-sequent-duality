import CubicalNativeGlueFormationObstruction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

open ScheduledRussellProducts (Small)
open LexicalRussell.Direct.CutSource (wallWeight)

/-- Number of administrative conversions inserted by structural
specialization of a cut-free proof. It counts the actual ordered Kan
walls separately, including each wall's localization. -/
def specializationOverhead :
    {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} → {A : Small c} → {a : Section A} →
      NativeJudgement false s a → Nat
  | _, _, _, _, _, .supplied _ _ | _, _, _, _, _, .variable _ _ => 0
  | _, _, _, _, _, .lambda _ body | _, _, _, _, _, .path body => body.specializationOverhead + 1
  | _, _, _, _, _, .apply _ left right | _, _, _, _, _, .pair _ left right
  | _, _, _, _, _, .russell _ left right => left.specializationOverhead + right.specializationOverhead + 2
  | _, _, _, _, _, .first _ child | _, _, _, _, _, .second _ child
  | _, _, _, _, _, .pathApply _ _ child _ | _, _, _, _, _, .unglue _ child => child.specializationOverhead + 2
  | _, _, _, _, _, .convert _ _ child => child.specializationOverhead
  | _, _, _, _, _, .pathAt ends body _ =>
    (ends false).specializationOverhead + (ends true).specializationOverhead + body.specializationOverhead + 3
  | _, _, _, _, _, .kan (arity := arity) _ _ cap walls _ =>
    cap.specializationOverhead + wallWeight (fun i => (walls i).specializationOverhead) + arity + 2
  | _, _, _, _, _, .glue _ left right _ => left.specializationOverhead + right.specializationOverhead + 1

private theorem cast_conversionCount {c : Presheaf.{0}} {s : Telescope c n} {A : Small c}
    {first next : Section A} (same : first = next) (proof : NativeJudgement false s first) :
    (same ▸ proof : NativeJudgement false s next).allowCuts.conversionCount = proof.allowCuts.conversionCount := by
  cases same
  rfl

private theorem atLine_conversionCount {c lineContext : Presheaf.{0}} {s : Telescope c n} {A : Small lineContext}
    {first next : PathLine c A.family.projection} (same : first = next)
    {member : Section (first.fibrant A.kan)} (proof : NativeJudgement false s member) :
    (atLine same proof).allowCuts.conversionCount = proof.allowCuts.conversionCount := by
  cases same
  rfl

private theorem wallWeight_add {arity : Nat} (first next : Fin arity → Nat) :
    wallWeight (fun i => first i + next i) = wallWeight first + wallWeight next := by
  induction arity with
  | zero => rfl
  | succ arity ih =>
    simp only [wallWeight, ih (fun i => first i.succ) (fun i => next i.succ)]
    omega

private theorem wallWeight_one (arity : Nat) : wallWeight (fun _ : Fin arity => 1) = arity := by
  induction arity with
  | zero => rfl
  | succ arity ih => simp only [wallWeight, ih]; omega

/-- Exact conversion-count law for the actual structural
specialization, including all dependent premises. The overhead
does not depend on the substituted map or its target telescope. -/
theorem eliminateAlong_conversionCount {c new : Presheaf.{0}} {s : Telescope c n}
    {type : Small c} {member : Section type} (proof : NativeJudgement false s member)
    (target : Telescope new m) (change : Map new c) :
    (proof.eliminateAlong target change).allowCuts.conversionCount =
      proof.allowCuts.conversionCount + proof.specializationOverhead := by
  induction proof generalizing new m with
  | substitute impossible _ _ _ => cases impossible
  | kan faces form cap walls valid capIH wallIH =>
    simp only [eliminateAlong, pullKan, reassembleKan, finish, cast_conversionCount, allowCuts,
      conversionCount, localizeProof, specializationOverhead]
    have pointwise : (fun i =>
        ((walls i).eliminateAlong (pulledKanWallScope faces target change i) (kanWallChange faces change i)).allowCuts.conversionCount + 1) =
        fun i => ((walls i).allowCuts.conversionCount + (walls i).specializationOverhead) + 1 := by
      funext i
      exact congrArg (fun value => value + 1) (wallIH i (pulledKanWallScope faces target change i) (kanWallChange faces change i))
    erw [pointwise, capIH target change]
    rw [wallWeight_add (fun i => (walls i).allowCuts.conversionCount + (walls i).specializationOverhead) (fun _ => 1),
      wallWeight_add (fun i => (walls i).allowCuts.conversionCount) (fun i => (walls i).specializationOverhead), wallWeight_one]
    omega
  | glue formed base part fits baseIH partIH =>
    simp only [eliminateAlong, pullGlue, finish, cast_conversionCount, allowCuts, conversionCount, specializationOverhead]
    erw [baseIH target change, partIH (.face target (formed.input.face.pull change)) (formed.input.face.contextMap change)]
    omega
  | path body ih =>
    simp only [eliminateAlong, pullPath, finish, cast_conversionCount, allowCuts, conversionCount, specializationOverhead]
    erw [atLine_conversionCount]
    simp only [allowCuts, conversionCount, ih]
    omega
  | pathAt endpoints body fits endpointIH bodyIH =>
    simp only [eliminateAlong, pullPathAt, finish, cast_conversionCount, allowCuts, conversionCount, specializationOverhead]
    erw [atLine_conversionCount]
    simp only [allowCuts, conversionCount, recoverPremise, localizeProof, endpointIH, bodyIH]
    omega
  | _ =>
    simp_all only [eliminateAlong, specializationOverhead, finish, cast_conversionCount,
      localizeProof, pullPathApply, pullUnglue, pullRussell,
      conversionCount, allowCuts]
    all_goals omega

/-- Exactly the leaf proofs, including conversions wrapped around
them, gain no conversions from structural specialization. -/
theorem specializationOverhead_zero_iff_leaf {c : Presheaf.{0}} {s : Telescope c n} {A : Small c}
    {a : Section A} (proof : NativeJudgement false s a) :
    proof.specializationOverhead = 0 ↔ proof.tree = .node .leaf [] := by
  induction proof with
  | supplied | «variable» => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | convert _ _ _ ih => exact ih
  | substitute impossible _ _ _ => cases impossible
  | _ =>
    constructor
    · intro zero
      simp only [specializationOverhead] at zero
      omega
    · intro leaf
      cases leaf

theorem specializationOverhead_pos_of_nonleaf {c : Presheaf.{0}} {s : Telescope c n} {A : Small c}
    {a : Section A} (proof : NativeJudgement false s a) (nonleaf : proof.tree ≠ .node .leaf []) :
    0 < proof.specializationOverhead :=
  Nat.pos_of_ne_zero (fun zero => nonleaf ((specializationOverhead_zero_iff_leaf proof).mp zero))

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open SimpleFunctions (ReductionJoin ReductionPath)
open ScheduledRussellProducts (Small)

variable {c : Presheaf.{0}} {s : Telescope c n}

def packedCutFree {A : Small c} {a : Section A} (proof : NativeJudgement false s a) : NativeCutProof s :=
  ⟨A, a, proof.allowCuts⟩

/-- Contract an actual native identity-specialization proof with
positive administrative overhead. Any prior compatible supplied
retags are retained as part of the witness. -/
inductive IdentitySpecializationCoherence : NativeCutProof s → NativeCutProof s → Prop where
  | witnessed {A : Small c} {a : Section A} (proof : NativeJudgement false s a)
      (overhead : 0 < proof.specializationOverhead) {start : NativeCutProof s}
      (retagged : ReductionPath (Compatible suppliedUnitalRoots.align)
        ((packedCutFree proof).structuralSpecialization s (Map.identityMap c)) start) :
      IdentitySpecializationCoherence start (packedCutFree proof)

theorem IdentitySpecializationCoherence.after_retag {first next result : NativeCutProof s}
    (move : IdentitySpecializationCoherence first result) (retag : Compatible suppliedUnitalRoots.align first next) :
    IdentitySpecializationCoherence next result := by
  cases move with
  | witnessed proof overhead prior => exact .witnessed proof overhead (prior.trans (.single retag))

theorem IdentitySpecializationCoherence.preserves_unital {first next : NativeCutProof s}
    (move : IdentitySpecializationCoherence first next) : first.inferredMember.unital = next.inferredMember.unital := by
  cases move with
  | witnessed proof overhead prior =>
    refine (suppliedRetagPath_unital_eq prior).symm.trans ?_
    rw [structuralSpecialization_inferred]
    exact (packedCutFree proof).inferredMember.unital_pull_identity

theorem IdentitySpecializationCoherence.rank {first next : NativeCutProof s}
    (move : IdentitySpecializationCoherence first next) : first.proof.tree = next.proof.tree ∧
      first.proof.explicitCuts = next.proof.explicitCuts ∧ next.proof.conversionCount < first.proof.conversionCount := by
  cases move with
  | witnessed proof overhead prior =>
    obtain ⟨trees, cuts, conversions⟩ := suppliedRetagPath_invariants prior
    refine ⟨trees.symm.trans (structuralSpecialization_tree _ _ _), cuts.symm.trans ?_, ?_⟩
    · exact (NativeJudgement.allowCuts_count _).trans (NativeJudgement.allowCuts_count _).symm
    · rw [← conversions]
      change proof.allowCuts.conversionCount <
        (proof.allowCuts.normalizeCuts.eliminateAlong s (Map.identityMap c)).allowCuts.conversionCount
      rw [NativeJudgement.normalizeCuts_allowCuts, NativeJudgement.eliminateAlong_conversionCount]
      omega

def identitySpecializationRoots : PackedRoots := ⟨IdentitySpecializationCoherence⟩

abbrev NativeWithIdentitySpecialization (first next : NativeCutProof s) : Prop :=
  NativeWithSuppliedUnitalCuts first next ∨ Compatible identitySpecializationRoots.align first next

theorem IdentitySpecializationCoherence.contextual {first next : NativeCutProof s}
    (move : IdentitySpecializationCoherence first next) : NativeWithIdentitySpecialization first next :=
  .inr (identitySpecializationRoots.compatible_of_unital move move.preserves_unital)

theorem nativeWithIdentitySpecialization_preserves_unital {first next : NativeCutProof s}
    (move : NativeWithIdentitySpecialization first next) : first.inferredMember.unital = next.inferredMember.unital :=
  move.elim nativeWithSuppliedUnitalCuts_preserves_unital
    (Compatible.preserves_unital_of_roots (roots := identitySpecializationRoots) IdentitySpecializationCoherence.preserves_unital)

theorem nativeWithIdentitySpecialization_rank_lt {first next : NativeCutProof s} (move : NativeWithIdentitySpecialization first next) :
    EndpointSkeletonOrder next.endpointSkeletonRank first.endpointSkeletonRank :=
  move.elim nativeWithSuppliedUnitalCuts_rank_lt
    (Compatible.rank_lt_of_decreasesConversions (roots := identitySpecializationRoots) IdentitySpecializationCoherence.rank)

theorem nativeWithIdentitySpecialization_stronglyNormalizing :
    WellFounded (fun next first : NativeCutProof s => NativeWithIdentitySpecialization first next) :=
  Subrelation.wf (fun step => nativeWithIdentitySpecialization_rank_lt step) (InvImage.wf endpointSkeletonRank
    (Prod.lex (Prod.lex (Prod.lex Nat.lt_wfRel Nat.lt_wfRel) Nat.lt_wfRel) Nat.lt_wfRel).wf)

/-- The new root extends the previous supplied-body lambda case
without adding a second reduction branch for that case. -/
theorem nativeWithLambdaUnitCuts_in_identitySpecialization {first next : NativeCutProof s}
    (move : NativeWithLambdaUnitCuts first next) : NativeWithIdentitySpecialization first next := by
  refine move.imp id (fun native => native.weakenRoots ?_)
  intro _ _ _ _ _ _ _ root
  have old : LambdaUnitCoherence _ _ := root
  cases old with
  | witnessed head form body prior =>
    exact IdentitySpecializationCoherence.witnessed (.lambda head (.supplied form body)) (by
      change 0 < 0 + 1
      decide) prior

/-- For every non-leaf cut-free proof, the two actual contractions
of its identity cut now join. This includes logical and cubical
heads in arbitrary contexts, with their original sections kept. -/
theorem nativeIdentity_structural_join_of_nonleaf {A : Small c} {a : Section A}
    (proof : NativeJudgement false s a) (nonleaf : proof.tree ≠ .node .leaf [])
    (code : MixedSubstitution.Code c s (Map.identityMap c)) :
    let plain := packedCutFree proof
    let input := plain.underSubstitution s code
    let moved := plain.structuralSpecialization s (Map.identityMap c)
    ReductionPath NativeWithIdentitySpecialization input plain ∧
      ReductionPath NativeWithIdentitySpecialization input moved ∧
      ReductionJoin NativeWithIdentitySpecialization plain moved := by
  intro plain input moved
  exact ⟨.single (.inl (.inl (.inr (LiteralNativeUnitalCut.eraseIdentity plain code).compatible))),
    (plain.structuralSpecialization_reaches s code).lift id (fun edge => .single (.inl (.inl (.inl (.inl edge))))),
    ⟨plain, .refl _, .single (IdentitySpecializationCoherence.witnessed proof
      (proof.specializationOverhead_pos_of_nonleaf nonleaf) (.refl _)).contextual⟩⟩

theorem identitySpecialization_retag_peak {first retagged result : NativeCutProof s}
    (move : IdentitySpecializationCoherence first result) (retag : Compatible suppliedUnitalRoots.align first retagged) :
    ReductionJoin NativeWithIdentitySpecialization result retagged :=
  ⟨_, .refl _, .single ((move.after_retag retag).contextual)⟩

/-- Keep the uniform identity-coherence rule and the witnessed
boundary-specialization residuals in one compatible native relation. -/
abbrev NativeWithAdministrativeCoherence (first next : NativeCutProof s) : Prop :=
  NativeWithIdentitySpecialization first next ∨ Compatible boundaryHeadSpecializationPackedRoots.align first next

theorem nativeWithBoundarySpecialization_into_administrative {first next : NativeCutProof s}
    (step : NativeWithBoundarySpecialization first next) : NativeWithAdministrativeCoherence first next :=
  step.imp nativeWithLambdaUnitCuts_in_identitySpecialization id

theorem nativeWithAdministrativeCoherence_preserves_unital {first next : NativeCutProof s}
    (step : NativeWithAdministrativeCoherence first next) : first.inferredMember.unital = next.inferredMember.unital :=
  step.elim nativeWithIdentitySpecialization_preserves_unital (fun repair =>
    nativeWithBoundarySpecialization_preserves_unital (.inr repair))

theorem nativeWithAdministrativeCoherence_rank_lt {first next : NativeCutProof s}
    (step : NativeWithAdministrativeCoherence first next) : EndpointSkeletonOrder next.endpointSkeletonRank first.endpointSkeletonRank :=
  step.elim nativeWithIdentitySpecialization_rank_lt (fun repair => nativeWithBoundarySpecialization_rank_lt (.inr repair))

theorem nativeWithAdministrativeCoherence_stronglyNormalizing :
    WellFounded (fun next first : NativeCutProof s => NativeWithAdministrativeCoherence first next) :=
  Subrelation.wf (fun step => nativeWithAdministrativeCoherence_rank_lt step) (InvImage.wf endpointSkeletonRank
    (Prod.lex (Prod.lex (Prod.lex Nat.lt_wfRel Nat.lt_wfRel) Nat.lt_wfRel) Nat.lt_wfRel).wf)

private theorem administrativeBoundary_expands {first next : NativeCutProof s}
    (step : NativeWithAdministrativeCoherence first next) : SymmetricConversion NativeWithIdentitySpecialization first next := by
  rcases step with old | boundary
  · exact .single (.inl old)
  · have previous : SymmetricConversion NativeWithLambdaUnitCuts first next :=
      nativeWithBoundarySpecialization_conversion_iff.mp (.single (.inl (.inr boundary)))
    exact previous.lift id (fun edge => .single (edge.imp nativeWithLambdaUnitCuts_in_identitySpecialization
      nativeWithLambdaUnitCuts_in_identitySpecialization))

theorem nativeWithAdministrativeCoherence_conversion_iff {first next : NativeCutProof s} :
    SymmetricConversion NativeWithAdministrativeCoherence first next ↔
      SymmetricConversion NativeWithIdentitySpecialization first next := by
  constructor
  · intro path
    exact path.lift id (fun edge => edge.elim administrativeBoundary_expands
      (fun reverse => (administrativeBoundary_expands reverse).reverse))
  · intro path
    exact path.lift id (fun edge => .single (edge.imp Or.inl Or.inl))

theorem nativeAdministrativeBoundary_joins {new : Presheaf.{0}} (target : Telescope new m)
    {change : Map new c} (outer : MixedSubstitution.Code new s change)
    {first next : NativeCutProof s} (beta : GlueBeta first next ∨ KanFullBeta first next) :
    ReductionJoin NativeWithAdministrativeCoherence (first.structuralSpecialization target change)
      (next.underSubstitution target outer) := by
  obtain ⟨common, left, right⟩ := nativeBoundary_structural_principal_joins target outer beta
  exact ⟨common, left.lift id (fun edge => .single (nativeWithBoundarySpecialization_into_administrative edge)),
    right.lift id (fun edge => .single (nativeWithBoundarySpecialization_into_administrative edge))⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof
