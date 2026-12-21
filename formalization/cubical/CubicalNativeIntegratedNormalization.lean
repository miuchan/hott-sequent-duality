import CubicalNativeNatSpecializationNormalization
import CubicalNativeEndpointSkeletonReplay
import CubicalNativeUnifiedPathGlueRetag
import CubicalNativeUnifiedNestedKanFull
import CubicalNativeUnifiedNatCutHeads
import CubicalNativeUnifiedMixedPathEndpoint
import CubicalNativeUnifiedMixedGlueBeta
import CubicalNativeUnifiedRebuiltPathEndpoint
import CubicalNativeUnifiedRebuiltGlueBeta
import CubicalNativeUnifiedRebuiltSigmaProjection
import CubicalNativeUnifiedRebuiltPiApplication
import CubicalNativeUnifiedQuotedPathEndpoint

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.NatNormalization.Integrated

open NativeJudgement (innermostCutRoots)
open NativeJudgement.StepSearch (Inspection RootQuery inspect)
open RecursiveSystemTerms (pack)
open RecursiveSystemTerms.DependentNat.Unified.PathGlueRetag
  (CancelRoundtrip roundtripPacked PrincipalRetagComputation)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {first next : NativeCutProof s}

/-- The boundary specializations and endpoint joins that supplement the rebuilt Nat strategy. -/
def boundaryRepairs : NativeJudgement.RootRelation :=
  (boundaryPrincipalSpecializationPackedRoots.align.union endpointTreePackedRoots.align).union
    (endpointConversionPackedRoots.align.union endpointSkeletonPackedRoots.align)

/-- The actual conversion pair is removable only when its outer formation
    agrees with the formation of its argument. -/
def conversions : NativeJudgement.RootRelation := roundtripPacked.align

abbrev mixedKanRoots : NativeJudgement.RootRelation :=
  RecursiveSystemTerms.DependentNat.Unified.MixedKanFull.roots.align.union
    RecursiveSystemTerms.DependentNat.Unified.NestedKanFull.roots.align

abbrev movedNatRoots : NativeJudgement.RootRelation :=
  RecursiveSystemTerms.DependentNat.Unified.NatCutHeads.roots.align

abbrev mixedPathRoots : NativeJudgement.RootRelation :=
  RecursiveSystemTerms.DependentNat.Unified.MixedPathEndpoint.roots.align

abbrev mixedGlueRoots : NativeJudgement.RootRelation :=
  RecursiveSystemTerms.DependentNat.Unified.MixedGlueBeta.roots.align

abbrev rebuiltPathRoots : NativeJudgement.RootRelation :=
  RecursiveSystemTerms.DependentNat.Unified.RebuiltPathEndpoint.roots.align

abbrev quotedPathRoots : NativeJudgement.RootRelation :=
  RecursiveSystemTerms.DependentNat.Unified.QuotedPathEndpoint.roots.align

abbrev reexposedPathRoots : NativeJudgement.RootRelation := rebuiltPathRoots.union quotedPathRoots

abbrev rebuiltGlueRoots : NativeJudgement.RootRelation :=
  RecursiveSystemTerms.DependentNat.Unified.RebuiltGlueBeta.roots.align

abbrev rebuiltSigmaRoots : NativeJudgement.RootRelation :=
  RecursiveSystemTerms.DependentNat.Unified.RebuiltSigmaProjection.roots.align

abbrev rebuiltPiRoots : NativeJudgement.RootRelation :=
  RecursiveSystemTerms.DependentNat.Unified.RebuiltPiApplication.roots.align

abbrev rebuiltOrdinaryRoots : NativeJudgement.RootRelation := rebuiltSigmaRoots.union rebuiltPiRoots

abbrev newHeadRoots : NativeJudgement.RootRelation := mixedKanRoots.union (movedNatRoots.union mixedPathRoots)

abbrev specializedRoots : NativeJudgement.RootRelation :=
  newHeadRoots.union (mixedGlueRoots.union (reexposedPathRoots.union (rebuiltGlueRoots.union rebuiltOrdinaryRoots)))

def additionalRoots : NativeJudgement.RootRelation := boundaryRepairs.union (conversions.union specializedRoots)

theorem boundaryRepairs_in_endpointRoots : boundaryRepairs.Subset endpointSkeletonRoots := by
  intro c n scope A a before after move
  rcases move with (specialize | tree) | (conversion | skeleton)
  · exact .inl (.inr (.inl specialize))
  · exact .inl (.inr (.inr tree))
  · exact .inr (.inl (.inr conversion))
  · exact .inr (.inr skeleton)

theorem conversions_sound : conversions.PreservesFormation :=
  roundtripPacked.align_preservesFormation CancelRoundtrip.reads

open RecursiveSystemTerms.DependentNat.Unified in
theorem mixedKan_sound : mixedKanRoots.PreservesFormation :=
  NativeJudgement.RootRelation.union_preservesFormation
    (MixedKanFull.roots.align_preservesFormation MixedKanFull.Root.reads)
    (NestedKanFull.roots.align_preservesFormation NestedKanFull.Root.reads)

open RecursiveSystemTerms.DependentNat.Unified.NatCutHeads in
theorem movedNat_sound : movedNatRoots.PreservesFormation := roots.align_preservesFormation Root.reads

open RecursiveSystemTerms.DependentNat.Unified.MixedPathEndpoint in
theorem mixedPath_sound : mixedPathRoots.PreservesFormation := roots.align_preservesFormation Root.reads

open RecursiveSystemTerms.DependentNat.Unified.MixedGlueBeta in
theorem mixedGlue_sound : mixedGlueRoots.PreservesFormation := roots.align_preservesFormation Root.reads

open RecursiveSystemTerms.DependentNat.Unified.RebuiltPathEndpoint in
theorem rebuiltPath_sound : rebuiltPathRoots.PreservesFormation := roots.align_preservesFormation Root.reads

open RecursiveSystemTerms.DependentNat.Unified.QuotedPathEndpoint in
theorem quotedPath_sound : quotedPathRoots.PreservesFormation := roots.align_preservesFormation Root.reads

open RecursiveSystemTerms.DependentNat.Unified.RebuiltGlueBeta in
theorem rebuiltGlue_sound : rebuiltGlueRoots.PreservesFormation := roots.align_preservesFormation Root.reads

open RecursiveSystemTerms.DependentNat.Unified.RebuiltSigmaProjection in
theorem rebuiltSigma_sound : rebuiltSigmaRoots.PreservesFormation := roots.align_preservesFormation Root.reads

open RecursiveSystemTerms.DependentNat.Unified.RebuiltPiApplication in
theorem rebuiltPi_sound : rebuiltPiRoots.PreservesFormation := roots.align_preservesFormation Root.reads

theorem specialized_sound : specializedRoots.PreservesFormation :=
  NativeJudgement.RootRelation.union_preservesFormation
    (NativeJudgement.RootRelation.union_preservesFormation mixedKan_sound
      (NativeJudgement.RootRelation.union_preservesFormation movedNat_sound mixedPath_sound))
    (NativeJudgement.RootRelation.union_preservesFormation mixedGlue_sound
      (NativeJudgement.RootRelation.union_preservesFormation
        (NativeJudgement.RootRelation.union_preservesFormation rebuiltPath_sound quotedPath_sound)
        (NativeJudgement.RootRelation.union_preservesFormation rebuiltGlue_sound
          (NativeJudgement.RootRelation.union_preservesFormation rebuiltSigma_sound rebuiltPi_sound))))

open RecursiveSystemTerms.DependentNat.Unified in
theorem specialized_decreases : specializedRoots.DecreasesTree :=
  NativeJudgement.RootRelation.union_decreasesTree
    (NativeJudgement.RootRelation.union_decreasesTree
      (NativeJudgement.RootRelation.union_decreasesTree MixedKanFull.decreasesTree NestedKanFull.decreasesTree)
      (NativeJudgement.RootRelation.union_decreasesTree NatCutHeads.decreasesTree MixedPathEndpoint.decreasesTree))
    (NativeJudgement.RootRelation.union_decreasesTree MixedGlueBeta.decreasesTree
      (NativeJudgement.RootRelation.union_decreasesTree
        (NativeJudgement.RootRelation.union_decreasesTree RebuiltPathEndpoint.decreasesTree QuotedPathEndpoint.decreasesTree)
        (NativeJudgement.RootRelation.union_decreasesTree RebuiltGlueBeta.decreasesTree
          (NativeJudgement.RootRelation.union_decreasesTree RebuiltSigmaProjection.decreasesTree RebuiltPiApplication.decreasesTree))))

private theorem roundtrip_invariants (move : CancelRoundtrip first next) :
    (first.proof.tree = next.proof.tree ∧ first.proof.explicitCuts = next.proof.explicitCuts) ∧
      next.proof.conversionCount < first.proof.conversionCount := by
  cases move with
  | cancel iso middle outer body restores =>
    refine ⟨⟨rfl, rfl⟩, ?_⟩
    change body.conversionCount < body.conversionCount + 1 + 1
    omega

theorem conversions_invariants (move : Compatible conversions first next) :
    first.proof.tree = next.proof.tree ∧ first.proof.explicitCuts = next.proof.explicitCuts ∧
      next.proof.conversionCount < first.proof.conversionCount := by
  cases move with
  | atProof step =>
    have same := step.preserves_tree_and_cuts (fun edge => by
      exact (roundtrip_invariants edge).1)
    have decreases := step.decreases_conversions (fun edge => by
      exact (roundtrip_invariants edge).2)
    exact ⟨same.1, same.2, decreases⟩

theorem conversions_rank (move : Compatible conversions first next) :
    EndpointSkeletonOrder next.endpointSkeletonRank first.endpointSkeletonRank := by
  obtain ⟨tree, cuts, decreases⟩ := conversions_invariants move
  apply Prod.Lex.left
  change Prod.Lex (Prod.Lex Nat.lt Nat.lt) Nat.lt
    ((sizeOf next.proof.tree, next.proof.explicitCuts), next.proof.conversionCount)
    ((sizeOf first.proof.tree, first.proof.explicitCuts), first.proof.conversionCount)
  rw [tree, cuts]
  exact Prod.Lex.right _ decreases

abbrev Exact (first next : NativeCutProof s) :=
  Rebuilt.Exact first next ∨ Compatible additionalRoots first next

abbrev Full (first next : NativeCutProof s) :=
  Rebuilt.Full first next ∨ Compatible additionalRoots first next

theorem exact_reads (move : Exact first next) : first.inferredMember = next.inferredMember := by
  rcases move with rebuilt | added
  · exact Rebuilt.exact_reads rebuilt
  · rcases compatible_union_iff.mp added with boundary | developed
    · exact withEndpointSkeletonReplay_preserves_inferredMember
        (withEndpointSkeletonReplay_iff_contextual.mpr (.inr (boundary.weakenRoots boundaryRepairs_in_endpointRoots)))
    · exact developed.preserves_inferredMember (NativeJudgement.RootRelation.union_preservesFormation
        conversions_sound specialized_sound)

theorem full_reads (move : Full first next) : first.inferredMember = next.inferredMember := by
  rcases move with original | added
  · exact withIdentityErasure_preserves_inferredMember
      (NativeJudgement.RootRelation.union_preservesFormation natBoundaryRoots_preservesFormation Rebuilt.repair_sound) original
  · exact exact_reads (.inr added)

theorem exact_in_full (step : Exact first next) : Full first next :=
  step.imp Rebuilt.exact_includes id

theorem full_progress (step : Full first next) : ∃ candidate, Exact first candidate := by
  rcases step with rebuilt | added
  · obtain ⟨candidate, progress⟩ := Rebuilt.full_progress rebuilt
    exact ⟨candidate, .inl progress⟩
  · exact ⟨next, .inr added⟩

/-- Nat computations, boundary specialization, declared endpoints, and
    exact cancellation are all oriented by the same ranked proof. -/
theorem exact_rank (move : Exact first next) : EndpointSkeletonOrder next.endpointSkeletonRank first.endpointSkeletonRank := by
  rcases move with ((structural | rebuilt) | identity) | added
  · exact withEndpointSkeletonReplay_rank_lt (.inl (.inl (.inl structural)))
  · exact Prod.Lex.left _ _ (Prod.Lex.left _ _ (Prod.Lex.left _ _ (rebuilt.decreases_tree Rebuilt.exact_decreases)))
  · exact withEndpointSkeletonReplay_rank_lt (.inl (include_old_endpoint_computation (.inr identity)))
  · rcases compatible_union_iff.mp added with boundary | developed
    · exact withEndpointSkeletonReplay_rank_lt
        (withEndpointSkeletonReplay_iff_contextual.mpr (.inr (boundary.weakenRoots boundaryRepairs_in_endpointRoots)))
    · rcases compatible_union_iff.mp developed with cancellation | chosen
      · exact conversions_rank cancellation
      · exact Prod.Lex.left _ _ (Prod.Lex.left _ _ (Prod.Lex.left _ _ (chosen.decreases_tree specialized_decreases)))

theorem exact_stronglyNormalizing :
    WellFounded (fun next first : NativeCutProof s => Exact first next) :=
  Subrelation.wf (fun move => exact_rank move) (InvImage.wf endpointSkeletonRank
    (Prod.lex (Prod.lex (Prod.lex Nat.lt_wfRel Nat.lt_wfRel) Nat.lt_wfRel) Nat.lt_wfRel).wf)

theorem includes_endpoint (move : WithEndpointSkeletonReplay first next) : Exact first next := by
  rcases move with (((cut | computation) | cleanup) | skeleton)
  · exact .inl (.inl (.inl cut))
  · rcases compatible_union_iff.mp computation with specialized | replay
    · rcases compatible_union_iff.mp specialized with repaired | ordinary
      · rcases compatible_union_iff.mp repaired with boundary | path
        · exact .inl (.inl (.inr (boundary.weakenRoots (larger := Rebuilt.exactRoots) (fun edge => .inl (.inl edge)))))
        · exact .inl (.inl (.inr (path.weakenRoots (larger := Rebuilt.exactRoots) (fun edge => .inr (.inl (.inl edge))))))
      · exact .inl (.inl (.inr (ordinary.weakenRoots (larger := Rebuilt.exactRoots) (fun edge => .inr (.inl (.inr edge))))))
    · rcases compatible_union_iff.mp replay with specialize | tree
      · exact .inr (specialize.weakenRoots (larger := additionalRoots) (fun edge => .inl (.inl (.inl edge))))
      · exact .inr (tree.weakenRoots (larger := additionalRoots) (fun edge => .inl (.inl (.inr edge))))
  · rcases compatible_union_iff.mp cleanup with identity | endpoint
    · exact .inl (.inr identity)
    · exact .inr (endpoint.weakenRoots (larger := additionalRoots) (fun edge => .inl (.inr (.inl edge))))
  · exact .inr (skeleton.weakenRoots (larger := additionalRoots) (fun edge => .inl (.inr (.inr edge))))

/-- A generated Path or Glue packet is a prefix of the same decreasing
    reduction, with no appeal to an arbitrary semantic root decision. -/
theorem includes_principalRetag (step : PrincipalRetagComputation first next) : Exact first next := by
  rcases step with cut | native
  · exact .inl (.inl (.inl cut))
  · rcases compatible_union_iff.mp native with beta | roundtrip
    · exact .inl (.inl (.inr (beta.weakenRoots (larger := Rebuilt.exactRoots) (fun edge => .inl (.inl edge)))))
    · exact .inr (roundtrip.weakenRoots (larger := additionalRoots) (fun edge => .inr (.inl edge)))

open RecursiveSystemTerms.DependentNat.Unified.MixedKanFull in
theorem includes_mixedKan (root : Root first next) : Exact first next :=
  .inr ((roots.compatible root root.reads).weakenRoots (larger := additionalRoots)
    (fun edge => .inr (.inr (.inl (.inl (.inl edge))))))

open RecursiveSystemTerms.DependentNat.Unified.NestedKanFull in
theorem includes_nestedKan (root : Root first next) : Exact first next :=
  .inr ((roots.compatible root root.reads).weakenRoots (larger := additionalRoots)
    (fun edge => .inr (.inr (.inl (.inl (.inr edge))))))

open RecursiveSystemTerms.DependentNat.Unified.NatCutHeads in
theorem includes_movedNat (root : Root first next) : Exact first next :=
  .inr ((roots.compatible root root.reads).weakenRoots (larger := additionalRoots)
    (fun edge => .inr (.inr (.inl (.inr (.inl edge))))))

open RecursiveSystemTerms.DependentNat.Unified.MixedPathEndpoint in
theorem includes_mixedPath (root : Root first next) : Exact first next :=
  .inr ((roots.compatible root root.reads).weakenRoots (larger := additionalRoots)
    (fun edge => .inr (.inr (.inl (.inr (.inr edge))))))

open RecursiveSystemTerms.DependentNat.Unified.MixedGlueBeta in
theorem includes_mixedGlue (root : Root first next) : Exact first next :=
  .inr ((roots.compatible root root.reads).weakenRoots (larger := additionalRoots)
    (fun edge => .inr (.inr (.inr (.inl edge)))))

open RecursiveSystemTerms.DependentNat.Unified.RebuiltPathEndpoint in
theorem includes_rebuiltPath (root : Root first next) : Exact first next :=
  .inr ((roots.compatible root root.reads).weakenRoots (larger := additionalRoots)
    (fun edge => .inr (.inr (.inr (.inr (.inl (.inl edge)))))))

open RecursiveSystemTerms.DependentNat.Unified.QuotedPathEndpoint in
theorem includes_quotedPath (root : Root first next) : Exact first next :=
  .inr ((roots.compatible root root.reads).weakenRoots (larger := additionalRoots)
    (fun edge => .inr (.inr (.inr (.inr (.inl (.inr edge)))))))

open RecursiveSystemTerms.DependentNat.Unified.RebuiltGlueBeta in
theorem includes_rebuiltGlue (root : Root first next) : Exact first next :=
  .inr ((roots.compatible root root.reads).weakenRoots (larger := additionalRoots)
    (fun edge => .inr (.inr (.inr (.inr (.inr (.inl edge)))))))

open RecursiveSystemTerms.DependentNat.Unified.RebuiltSigmaProjection in
theorem includes_rebuiltSigma (root : Root first next) : Exact first next :=
  .inr ((roots.compatible root root.reads).weakenRoots (larger := additionalRoots)
    (fun edge => .inr (.inr (.inr (.inr (.inr (.inr (.inl edge))))))))

open RecursiveSystemTerms.DependentNat.Unified.RebuiltPiApplication in
theorem includes_rebuiltPi (root : Root first next) : Exact first next :=
  .inr ((roots.compatible root root.reads).weakenRoots (larger := additionalRoots)
    (fun edge => .inr (.inr (.inr (.inr (.inr (.inr (.inr edge))))))))

open RecursiveSystemTerms.DependentNat.Unified in
theorem includes_glue_trace (step : Compatible RebuiltGlueBeta.traceRoots first next) : Exact first next :=
  includes_principalRetag (.inr (step.weakenRoots (roots := RebuiltGlueBeta.traceRoots)
    (larger := PathGlueRetag.principalRetagRoots) (fun edge => by
      rcases edge with cancellation | beta
      · exact .inr cancellation
      · exact .inl (.inr (.inl beta)))))

open RecursiveSystemTerms.DependentNat.Unified in
theorem includes_sigma_trace (step : Compatible RebuiltSigmaProjection.traceRoots first next) : Exact first next := by
  rcases compatible_union_iff.mp step with cancel | beta
  · exact .inr (cancel.weakenRoots (larger := additionalRoots) (fun edge => .inr (.inl edge)))
  · exact .inl (.inl (.inr (beta.weakenRoots (larger := Rebuilt.exactRoots)
      (fun edge => .inl (.inl (.inl (.inl (.inr edge))))))))

/-- Keep inverse cancellation and the principal rules whose heads first
    appear after substitution among the primitive conversions. The
    specialization and endpoint replays expand into existing paths. -/
abbrev BaseConversion (first next : NativeCutProof s) :=
  WithIdentityErasure natBoundaryRoots first next ∨ Compatible (conversions.union newHeadRoots) first next

open RecursiveSystemTerms.DependentNat.Unified.MixedGlueBeta in
private theorem mixedGlue_conversion_expands (move : Compatible mixedGlueRoots first next) :
    SymmetricConversion BaseConversion first next := by
  have witness {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {before after : NativeCutProof s}
      (root : Root before after) : ∃ source, ReductionPath ContextualBoundaryComputation source before ∧
        ReductionPath ContextualBoundaryComputation source after := by
    cases root with
    | compiled head chain =>
      exact ⟨head.compiled chain, .refl _,
        .single (.inr ((head.compiled_beta chain).weakenRoots (larger := boundaryPrincipalRoots) (fun edge => .inr (.inl edge))))⟩
    | pushed head chain =>
      exact ⟨head.compiled chain, (head.reaches_pushed chain).lift id (fun edge => .single (.inl edge)),
        .single (.inr ((head.compiled_beta chain).weakenRoots (larger := boundaryPrincipalRoots) (fun edge => .inr (.inl edge))))⟩
  obtain ⟨source, left, right⟩ := roots.lift_root_span boundaryPrincipalRoots_preservesFormation witness move
  have includeStep {before after : NativeCutProof s} (step : ContextualBoundaryComputation before after) : BaseConversion before after :=
    .inl (.inl (natBoundary_of_boundary step))
  exact (SymmetricConversion.of_path (left.lift id (fun step => .single (includeStep step)))).reverse.trans
    (SymmetricConversion.of_path (right.lift id (fun step => .single (includeStep step))))

private abbrev originalRoots := natBoundaryRoots.union (conversions.union newHeadRoots)

open RecursiveSystemTerms.DependentNat.Unified in
private theorem reexposed_path_trace {exposed : NativeCutProof s} (cancellation : PrincipalRetagComputation first exposed)
    (endpoint : MixedPathEndpoint.Root exposed next) :
    ReductionPath (ContextualComputation originalRoots) first next := by
  have cancel := cancellation.imp id (fun move => move.weakenRoots
    (roots := PathGlueRetag.principalRetagRoots) (larger := originalRoots)
    (fun edge => by
      rcases edge with beta | deleted
      · exact .inl (.inl beta)
      · exact .inr (.inl deleted)))
  have step := MixedPathEndpoint.roots.compatible endpoint endpoint.reads
  exact .more cancel (.single (.inr (step.weakenRoots (larger := originalRoots)
    (fun edge => .inr (.inr (.inr (.inr edge)))))))

private theorem reexposedPath_conversion_expands {selected : NativeCutProof.PackedRoots}
    (witness : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {before after : NativeCutProof s},
      selected.moves before after → ∃ source, ReductionPath (ContextualComputation originalRoots) source before ∧
        ReductionPath (ContextualComputation originalRoots) source after)
    (move : Compatible selected.align first next) :
    SymmetricConversion BaseConversion first next := by
  have preserves : originalRoots.PreservesFormation := NativeJudgement.RootRelation.union_preservesFormation
    natBoundaryRoots_preservesFormation (NativeJudgement.RootRelation.union_preservesFormation conversions_sound
      (NativeJudgement.RootRelation.union_preservesFormation mixedKan_sound
        (NativeJudgement.RootRelation.union_preservesFormation movedNat_sound mixedPath_sound)))
  obtain ⟨source, left, right⟩ := selected.lift_root_span preserves witness move
  have includeStep {before after : NativeCutProof s} (step : ContextualComputation originalRoots before after) :
      BaseConversion before after := by
    rcases step with cut | native
    · exact .inl (.inl (.inl cut))
    · exact (compatible_union_iff.mp native).elim (fun beta => .inl (.inl (.inr beta))) Or.inr
  exact (SymmetricConversion.of_path (left.lift id (fun step => .single (includeStep step)))).reverse.trans
    (SymmetricConversion.of_path (right.lift id (fun step => .single (includeStep step))))

open RecursiveSystemTerms.DependentNat.Unified.RebuiltPathEndpoint in
private theorem rebuiltPath_conversion_expands (move : Compatible rebuiltPathRoots first next) :
    SymmetricConversion BaseConversion first next :=
  reexposedPath_conversion_expands (selected := roots) (fun root => by
    cases root with
    | compiled head chain side selected =>
      exact ⟨head.compiled chain, .refl _, reexposed_path_trace (head.compiled_cancels chain) (.compiled head.direct chain side selected)⟩
    | pushed head chain side selected =>
      exact ⟨head.compiled chain, (head.reaches_pushed chain).lift id (fun edge => .single (.inl edge)),
        reexposed_path_trace (head.compiled_cancels chain) (.compiled head.direct chain side selected)⟩) move

open RecursiveSystemTerms.DependentNat.Unified.QuotedPathEndpoint in
private theorem quotedPath_conversion_expands (move : Compatible quotedPathRoots first next) :
    SymmetricConversion BaseConversion first next :=
  reexposedPath_conversion_expands (selected := roots) (fun root => by
    cases root with
    | compiled head chain side selected =>
      exact ⟨head.compiled chain, .refl _, reexposed_path_trace (head.compiled_cancels chain) (.compiled head.direct chain side selected)⟩
    | pushed head chain side selected =>
      exact ⟨head.compiled chain, (head.compiled chain).reaches_normalReading.lift id (fun edge => .single (.inl edge)),
        reexposed_path_trace (head.compiled_cancels chain) (.compiled head.direct chain side selected)⟩) move

open RecursiveSystemTerms.DependentNat.Unified.RebuiltGlueBeta in
private theorem rebuiltGlue_conversion_expands (move : Compatible rebuiltGlueRoots first next) :
    SymmetricConversion BaseConversion first next := by
  have witness {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {before after : NativeCutProof s}
      (root : Root before after) : ∃ source, ReductionPath (ContextualComputation traceRoots) source before ∧
        ReductionPath (ContextualComputation traceRoots) source after := by
    cases root with
    | compiled spine =>
      exact ⟨spine.proofs.initial, .refl _, spine.forward.lift id (fun step => .single (.inr step))⟩
    | pushed spine =>
      exact ⟨spine.proofs.initial, spine.proofs.initial.reaches_normalReading.lift id (fun step => .single (.inl step)),
        (spine.forward.lift id (fun step => .single (.inr step))).trans
          (spine.proofs.base.reaches_normalReading.lift id (fun step => .single (.inl step)))⟩
  obtain ⟨source, firstPath, nextPath⟩ := roots.lift_root_span trace_sound witness move
  have includeStep {before after : NativeCutProof s} (step : ContextualComputation traceRoots before after) :
      BaseConversion before after := by
    rcases step with cut | native
    · exact .inl (.inl (.inl cut))
    · rcases compatible_union_iff.mp native with cancel | beta
      · exact .inr (cancel.weakenRoots (larger := conversions.union newHeadRoots) Or.inl)
      · exact .inl (.inl (.inr (beta.weakenRoots (larger := natBoundaryRoots) (fun edge => .inl (.inr (.inl edge))))))
  exact (SymmetricConversion.of_path (firstPath.lift id (fun step => .single (includeStep step)))).reverse.trans
    (SymmetricConversion.of_path (nextPath.lift id (fun step => .single (includeStep step))))

open RecursiveSystemTerms.DependentNat.Unified.RebuiltSigmaProjection in
private theorem ordinaryRebuilt_span (trace : ReductionPath (Compatible traceRoots) first next) :
    ReductionPath (ContextualComputation traceRoots) first next ∧
      ReductionPath (ContextualComputation traceRoots) first (pushed first) ∧
        ReductionPath (ContextualComputation traceRoots) first (pushed next) :=
  let forward := trace.lift id (fun step => .single (.inr step))
  ⟨forward, first.reaches_normalReading.lift id (fun step => .single (.inl step)),
    forward.trans (next.reaches_normalReading.lift id (fun step => .single (.inl step)))⟩

open RecursiveSystemTerms.DependentNat.Unified.RebuiltSigmaProjection in
private theorem ordinaryRebuilt_conversion_expands {selected : NativeCutProof.PackedRoots}
    (witness : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {before after : NativeCutProof s},
      selected.moves before after → ∃ source, ReductionPath (ContextualComputation traceRoots) source before ∧
        ReductionPath (ContextualComputation traceRoots) source after)
    (move : Compatible selected.align first next) : SymmetricConversion BaseConversion first next := by
  obtain ⟨source, firstPath, nextPath⟩ := selected.lift_root_span trace_sound witness move
  have includeStep {before after : NativeCutProof s} (step : ContextualComputation traceRoots before after) :
      BaseConversion before after := by
    rcases step with cut | native
    · exact .inl (.inl (.inl cut))
    · rcases compatible_union_iff.mp native with cancel | beta
      · exact .inr (cancel.weakenRoots (larger := conversions.union newHeadRoots) Or.inl)
      · exact .inl (.inl (.inr (beta.weakenRoots (larger := natBoundaryRoots)
          (fun edge => .inl (.inl (.inl (.inr edge)))))))
  exact (SymmetricConversion.of_path (firstPath.lift id (fun step => .single (includeStep step)))).reverse.trans
    (SymmetricConversion.of_path (nextPath.lift id (fun step => .single (includeStep step))))

open RecursiveSystemTerms.DependentNat.Unified.RebuiltSigmaProjection in
private theorem rebuiltSigma_conversion_expands (move : Compatible rebuiltSigmaRoots first next) :
    SymmetricConversion BaseConversion first next :=
  ordinaryRebuilt_conversion_expands (selected := roots) (fun root => by
    cases root with
    | compiled replay => exact ⟨replay.initial, .refl _, (ordinaryRebuilt_span replay.forward).1⟩
    | pushed replay => exact ⟨replay.initial, (ordinaryRebuilt_span replay.forward).2.1, (ordinaryRebuilt_span replay.forward).2.2⟩) move

open RecursiveSystemTerms.DependentNat.Unified.RebuiltPiApplication in
private theorem rebuiltPi_conversion_expands (move : Compatible rebuiltPiRoots first next) :
    SymmetricConversion BaseConversion first next :=
  ordinaryRebuilt_conversion_expands (selected := roots) (fun root => by
    cases root with
    | compiled replay => exact ⟨replay.initial, .refl _, (ordinaryRebuilt_span replay.forward).1⟩
    | pushed replay => exact ⟨replay.initial, (ordinaryRebuilt_span replay.forward).2.1, (ordinaryRebuilt_span replay.forward).2.2⟩) move

private theorem boundary_conversion_expands (move : WithEndpointSkeletonReplay first next) :
    SymmetricConversion BaseConversion first next := by
  have declared := withEndpointSkeletonReplay_conversion_iff.mp (.single (.inl move))
  have repaired := withDeclaredEndpointReplay_conversion_iff.mp declared
  have original {first next : NativeCutProof s} (step : RepairedBoundaryWithIdentity first next) :
      SymmetricConversion BaseConversion first next := by
    rcases step with principal | identity
    · have expanded := specializedBoundaryConversion_iff.mp (.single (.inl principal))
      have lift {first next : NativeCutProof s} (step : ContextualBoundaryComputation first next) : BaseConversion first next :=
        .inl (.inl (natBoundary_of_boundary step))
      exact expanded.lift id (fun edge => .single (edge.imp lift lift))
    · exact .single (.inl (.inl (.inr identity)))
  exact repaired.lift id (fun step => step.elim original (fun backward => (original backward).reverse))

theorem conversion_iff : SymmetricConversion Full first next ↔ SymmetricConversion BaseConversion first next := by
  have expands {first next : NativeCutProof s} (step : Full first next) :
      SymmetricConversion BaseConversion first next := by
    rcases step with rebuilt | added
    · exact (Rebuilt.conversion_iff.mp (.single (.inl rebuilt))).lift id
        (fun edge => .single (edge.imp Or.inl Or.inl))
    · rcases compatible_union_iff.mp added with boundary | developed
      · exact boundary_conversion_expands (withEndpointSkeletonReplay_iff_contextual.mpr
          (.inr (boundary.weakenRoots boundaryRepairs_in_endpointRoots)))
      · rcases compatible_union_iff.mp developed with cancelled | specialized
        · exact .single (.inl (.inr (cancelled.weakenRoots (larger := conversions.union newHeadRoots) Or.inl)))
        · rcases compatible_union_iff.mp specialized with chosen | glue
          · exact .single (.inl (.inr (chosen.weakenRoots (larger := conversions.union newHeadRoots) Or.inr)))
          · rcases compatible_union_iff.mp glue with direct | rebuilt
            · exact mixedGlue_conversion_expands direct
            · rcases compatible_union_iff.mp rebuilt with path | rest
              · exact (compatible_union_iff.mp path).elim rebuiltPath_conversion_expands quotedPath_conversion_expands
              · rcases compatible_union_iff.mp rest with glue | ordinary
                · exact rebuiltGlue_conversion_expands glue
                · exact (compatible_union_iff.mp ordinary).elim rebuiltSigma_conversion_expands rebuiltPi_conversion_expands
  constructor
  · intro path
    exact path.lift id (fun step => step.elim expands (fun backward => (expands backward).reverse))
  · intro path
    have includes {first next : NativeCutProof s} (step : BaseConversion first next) : Full first next := by
      rcases step with ((cut | ordinary) | identity) | developed
      · exact .inl (.inl (.inl cut))
      · exact .inl (.inl (.inr (ordinary.weakenRoots (larger := Rebuilt.fullRoots) Or.inl)))
      · exact .inl (.inr identity)
      · exact .inr (developed.weakenRoots (roots := conversions.union newHeadRoots) (larger := additionalRoots)
          (fun edge => .inr (edge.imp id Or.inl)))
    exact path.lift id (fun step => .single (step.imp includes includes))

theorem trace_reads (trace : ReductionPath Exact first next) : first.inferredMember = next.inferredMember := by
  induction trace with
  | refl => rfl
  | more step tail ih => exact (exact_reads step).trans ih

structure Result (source : NativeCutProof s) where
  last : NativeCutProof s
  trace : ReductionPath Exact source last
  terminal : ∀ next, ¬ Full last next
  reads : last.inferredMember = source.inferredMember

def Result.prepend (trace : ReductionPath Exact first next) (suffix : Result next) : Result first :=
  ⟨suffix.last, trace.trans suffix.trace, suffix.terminal, suffix.reads.trans (trace_reads trace).symm⟩

theorem reaches_terminal (source : NativeCutProof s) :
    ∃ normal, ReductionPath Exact source normal ∧ (∀ next, ¬ Full normal next) ∧
      normal.inferredMember = source.inferredMember := by
  classical
  refine exact_stronglyNormalizing.induction
    (C := fun before => ∃ normal, ReductionPath Exact before normal ∧ (∀ next, ¬ Full normal next) ∧
      normal.inferredMember = before.inferredMember) source ?_
  intro before smaller
  by_cases available : ∃ next, Exact before next
  · obtain ⟨next, step⟩ := available
    obtain ⟨normal, trace, terminal, reads⟩ := smaller next step
    exact ⟨normal, .more step trace, terminal, reads.trans (exact_reads step).symm⟩
  · exact ⟨before, .refl _, fun _ step => available (full_progress step), rfl⟩

def searchRoots : NativeJudgement.RootRelation :=
  (innermostCutRoots.union (Rebuilt.exactRoots.union identityRoots)).union additionalRoots

theorem exact_iff_compatible : Exact first next ↔ Compatible searchRoots first next := by
  rw [searchRoots, compatible_union_iff, ← contextualComputation_iff_compatible, ← withIdentityErasure_iff_compatible]

theorem underSubstitution (step : Exact first next) {new : Presheaf.{0}} {m : Nat}
    (target : Telescope new m) {change : Map new c} (code : MixedSubstitution.Code new s change) :
    Exact (first.underSubstitution target code) (next.underSubstitution target code) :=
  exact_iff_compatible.mpr ((exact_iff_compatible.mp step).underSubstitution target code)

def inversePairHead : {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} → {A : Small c} → {a : Section A} →
    NativeJudgement true s a → Bool
  | _, _, _, _, _, .convert _ _ (.convert _ _ _) => true
  | _, _, _, _, _, _ => false

private theorem inversePairHead_required_packed (move : CancelRoundtrip first next) :
    inversePairHead first.proof = true := by
  cases move
  rfl

theorem inversePairHead_required {A : Small c} {a : Section A} {before after : NativeJudgement true s a}
    (move : conversions.moves before after) : inversePairHead before = true :=
  inversePairHead_required_packed move

structure Queries where
  rebuilt : Rebuilt.Queries
  boundary : RootQuery boundaryRepairs
  inverse : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
    (before : NativeJudgement true s a), inversePairHead before = true → Inspection conversions.moves before
  mixedKan : RootQuery mixedKanRoots
  movedNat : RootQuery movedNatRoots
  mixedPath : RootQuery mixedPathRoots
  mixedGlue : RootQuery mixedGlueRoots
  rebuiltPath : RootQuery rebuiltPathRoots
  quotedPath : RootQuery quotedPathRoots
  rebuiltGlue : RootQuery rebuiltGlueRoots
  rebuiltSigma : RootQuery rebuiltSigmaRoots
  rebuiltPi : RootQuery rebuiltPiRoots

private def orQuery {left right : NativeJudgement.RootRelation} (first : RootQuery left) (second : RootQuery right) :
    RootQuery (left.union right) := fun before =>
  match first before with
  | .found ⟨after, step⟩ => .found ⟨after, .inl step⟩
  | .absent noFirst => match second before with
    | .found ⟨after, step⟩ => .found ⟨after, .inr step⟩
    | .absent noSecond => .absent fun after step => step.elim (noFirst after) (noSecond after)

def query (checks : Queries) : RootQuery searchRoots :=
  orQuery (Rebuilt.query checks.rebuilt) (orQuery checks.boundary
    (orQuery (fun before => if eligible : inversePairHead before = true then checks.inverse before eligible
      else .absent fun _ step => eligible (inversePairHead_required step))
        (orQuery (orQuery checks.mixedKan (orQuery checks.movedNat checks.mixedPath))
          (orQuery checks.mixedGlue (orQuery (orQuery checks.rebuiltPath checks.quotedPath)
            (orQuery checks.rebuiltGlue (orQuery checks.rebuiltSigma checks.rebuiltPi)))))))

/-- Complete certified local decisions drive the common contextual search. -/
def normalize (checks : Queries) (source : NativeCutProof s) : Result source :=
  exact_stronglyNormalizing.fix (C := Result) (fun before recurse =>
    match inspect (query checks) before.proof with
    | .absent blocked => ⟨before, .refl _, fun _ full => by
        obtain ⟨_, allowed⟩ := full_progress full
        cases exact_iff_compatible.mp allowed with
        | atProof step => exact blocked _ step, rfl⟩
    | .found ⟨byProof, reduction⟩ =>
      let candidate := pack byProof
      have exactStep : Exact before candidate := by
        apply exact_iff_compatible.mpr
        cases before
        exact .atProof reduction
      let result := recurse candidate exactStep
      ⟨result.last, .more exactStep result.trace, result.terminal, result.reads.trans (exact_reads exactStep).symm⟩) source

/-- A full terminal exposes the literal cut-free proof of its original inferred member. -/
theorem Result.readback {source : NativeCutProof s} (result : Result source) :
    ∃ reading : SurfaceReading s, ofReading reading = result.last ∧ reading.inferredMember = source.inferredMember := by
  have noCut : ∀ next, ¬ NativeJudgement.InnermostCut result.last.proof next := by
    intro next cut
    exact result.terminal (pack next) (.inl (.inl (.inl (.atProof cut))))
  have exactProof : ofReading result.last.normalReading = result.last := by
    rw [ofReading_normalReading]
    exact congrArg (NativeCutProof.mk result.last.type result.last.member)
      (NativeJudgement.InnermostCut.eq_normal_of_terminal result.last.proof noCut).symm
  exact ⟨result.last.normalReading, exactProof, (ofReading_inferred_exact _).symm.trans
    ((congrArg NativeCutProof.inferredMember exactProof).trans result.reads)⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.NatNormalization.Integrated

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.NativeTerms

open NativeCutProof.NatNormalization
open WrittenNat (Recognizer)
open SimpleFunctions (ReductionPath)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {host : Host} {recognizer : Recognizer}

structure CompiledPrefix (host : Host) (recognizer : Recognizer)
    {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) where
  source : NativeCutProof scope
  reduct : NativeCutProof scope
  compiles : compile host recognizer written = some source
  trace : ReductionPath Integrated.Exact source reduct

def CompiledPrefix.ofRetag {term : Source .synth n scope.dimensionCount}
    (packet : PathGlueRetag.Packet host recognizer decls term) :
    CompiledPrefix host recognizer (.raw term : Written scope decls .synth) :=
  ⟨NativeCutProof.ofReading packet.reading, packet.reduct, packet.compiled,
    packet.principalTrace.lift id (fun step => .single (Integrated.includes_principalRetag step))⟩

/-- Carry the original step through the actual written substitution
    without first discarding the compiled cut constructor. -/
def CompiledPrefix.underCut (ctx : Lexical.SubstitutionContext)
    {mode : Judgement} {goal : Goal ctx.old mode} {written : Written ctx.source ctx.sourceDecls goal}
    (start : CompiledPrefix host recognizer written) : CompiledPrefix host recognizer (.cut ctx written) :=
  ⟨start.source.underSubstitution ctx.target ctx.geometry.code,
    start.reduct.underSubstitution ctx.target ctx.geometry.code,
    by simp only [compile, start.compiles, Option.map_some],
    start.trace.lift (fun proof => proof.underSubstitution ctx.target ctx.geometry.code)
      (fun step => .single (Integrated.underSubstitution step ctx.target ctx.geometry.code))⟩

/-- Read the generated inverse pair from the selected Path or Glue
    introduction and retain it under every enclosing written cut. -/
noncomputable def readRetag (host : Host) (recognizer : Recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
    {mode : Judgement} → {goal : Goal c mode} → (written : Written scope decls goal) →
    Option (CompiledPrefix host recognizer written)
  | _, _, _, decls, mode, goal, .raw term => match mode, goal, term with
    | .synth, .synth, term => (PathGlueRetag.exposeRebuilt host recognizer decls term).map CompiledPrefix.ofRetag
    | .check, .check _, _ | .russell _, .russell _, _ => none
  | _, _, _, _, _, _, @Written.cut _ ctx _ body => (readRetag host recognizer body).map (CompiledPrefix.underCut ctx)
  | _, _, _, _, _, _, _ => none
termination_by structural _ _ _ _ _ _ written => written

theorem readRetag_raw {term : Source .synth n scope.dimensionCount}
    {packet : PathGlueRetag.Packet host recognizer decls term}
    (exposed : PathGlueRetag.exposeRebuilt host recognizer decls term = some packet) :
    readRetag host recognizer (.raw term : Written scope decls .synth) = some (CompiledPrefix.ofRetag packet) := by
  simp only [readRetag, exposed, Option.map_some]

theorem readRetag_cut (ctx : Lexical.SubstitutionContext) {mode : Judgement} {goal : Goal ctx.old mode}
    {written : Written ctx.source ctx.sourceDecls goal} {start : CompiledPrefix host recognizer written}
    (exposed : readRetag host recognizer written = some start) :
    readRetag host recognizer (.cut ctx written) = some (start.underCut ctx) := by
  simp only [readRetag, exposed, Option.map_some]

/-- Continue with the same native search from either a checked source
    start or the proof emitted by the original compiler. -/
noncomputable def normalizeWith (host : Host) (recognizer : Recognizer) (checks : Integrated.Queries)
    {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal)
    (start : Option (CompiledPrefix host recognizer written)) :
    Option ((proof : NativeCutProof scope) × Integrated.Result proof) :=
  match start with
  | some step => some ⟨step.source, (Integrated.normalize checks step.reduct).prepend step.trace⟩
  | none => (compile host recognizer written).map fun proof => ⟨proof, Integrated.normalize checks proof⟩

theorem normalizeWith_reads (host : Host) (recognizer : Recognizer) (checks : Integrated.Queries)
    {mode : Judgement} {goal : Goal c mode} {written : Written scope decls goal} {output : Output scope goal}
    {term : SurfaceReading scope} (checked : Written.Checks host recognizer written output)
    (selects : termReading goal output = some term) (start : Option (CompiledPrefix host recognizer written)) :
    ∃ answer, normalizeWith host recognizer checks written start = some answer ∧
      answer.2.last.inferredMember = term.inferredMember := by
  obtain ⟨compiled, actual, same⟩ := compile_checked host recognizer checked selects
  cases start with
  | none =>
    let result := Integrated.normalize checks compiled
    refine ⟨⟨compiled, result⟩, ?_, result.reads.trans same⟩
    simp only [normalizeWith, actual, Option.map_some, result]
  | some start =>
    let result := (Integrated.normalize checks start.reduct).prepend start.trace
    have equals := Option.some.inj (start.compiles.symm.trans actual)
    exact ⟨⟨start.source, result⟩, rfl, result.reads.trans
      ((congrArg NativeCutProof.inferredMember equals).trans same)⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.NativeTerms
