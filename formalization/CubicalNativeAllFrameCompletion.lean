import CubicalNativeAllFrameRetagTransport
import CubicalNativeMixedCompletion

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open CertifiedPeakCompletion (RankOrder Trace CompiledTrace)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}

abbrev CompletedAllFrameProof (s : Telescope c n) :=
  CertifiedPeakCompletion.Level (allFrameRetagRank (s := s)) NativeWithAllFrameRetag

def completedAllFrame (proof : NativeCutProof s) : CompletedAllFrameProof s :=
  CertifiedPeakCompletion.atLevel allFrameRetagRank NativeWithAllFrameRetag proof

abbrev CompletedAllFrameStep (first next : CompletedAllFrameProof s) : Prop :=
  CertifiedPeakCompletion.Step (allFrameRetagRank (s := s)) NativeWithAllFrameRetag first next

/-- Each actual old or transported step embeds as a strict directed
step, including a retag that lowers only the supplied-leaf weight. -/
theorem completedAllFrame_of_native {first next : NativeCutProof s}
    (move : NativeWithAllFrameRetag first next) :
    CompletedAllFrameStep (completedAllFrame first) (completedAllFrame next) :=
  let smaller : RankOrder.lt next.allFrameRetagRank first.allFrameRetagRank := nativeWithAllFrameRetag_rank_lt move
  ⟨first, next, rfl, rfl, .basis (.inl move) (RankOrder.leOfLt smaller), smaller⟩

def compileAllFrameTrace {first next : NativeCutProof s} (trace : Trace NativeWithAllFrameRetag first next) :
    CompiledTrace allFrameRetagRank trace :=
  trace.compile allFrameRetagRank

theorem completedAllFrame_stronglyNormalizing :
    WellFounded (fun next first : CompletedAllFrameProof s => CompletedAllFrameStep first next) :=
  CertifiedPeakCompletion.stronglyNormalizing allFrameRetagRank NativeWithAllFrameRetag

theorem completedAllFrame_confluent {source first next : CompletedAllFrameProof s}
    (left : ReductionPath CompletedAllFrameStep source first) (right : ReductionPath CompletedAllFrameStep source next) :
    ReductionJoin CompletedAllFrameStep first next :=
  CertifiedPeakCompletion.confluent allFrameRetagRank NativeWithAllFrameRetag left right

theorem completedAllFrame_join_iff_original {first next : NativeCutProof s} :
    ReductionJoin CompletedAllFrameStep (completedAllFrame first) (completedAllFrame next) ↔
      SymmetricConversion NativeWithCutSpecialization first next :=
  (CertifiedPeakCompletion.join_iff_conversion allFrameRetagRank NativeWithAllFrameRetag first next).trans
    (nativeWithAllFrameRetag_conversion_iff.trans
      (nativeWithIntroductionRetag_conversion_iff.trans nativeWithForeignLambdaRetag_conversion_iff))

/-- Replacing the skeleton rank by the supplied-leaf rank leaves the
previous proof completion's conversion judgment unchanged. -/
theorem completedAllFrame_join_iff_previous {first next : NativeCutProof s} :
    ReductionJoin CompletedAllFrameStep (completedAllFrame first) (completedAllFrame next) ↔
      ReductionJoin CompletedMixedStep (completedMixed first) (completedMixed next) :=
  completedAllFrame_join_iff_original.trans completedMixed_join_iff_original.symm

theorem completedAllFrameTerminal_cutFree (proof : NativeCutProof s)
    (terminal : ∀ reduct, ¬ CompletedAllFrameStep (completedAllFrame proof) reduct) :
    proof.proof.explicitCuts = 0 := by
  apply (NativeJudgement.InnermostCut.terminal_iff proof.proof).mp
  intro next cut
  have innermost : Step proof ⟨_, _, next⟩ := .atProof cut
  have old : NativeWithCutSpecialization proof ⟨_, _, next⟩ :=
    .inl (.inl (.inl (.inl (.inl (.inl (.inl innermost))))))
  exact terminal _ (completedAllFrame_of_native (.inl (.inl (.inl old))))

theorem completedAllFrame_reaches_cutFree (source : NativeCutProof s) :
    ∃ normal : SurfaceReading s,
      ReductionPath CompletedAllFrameStep (completedAllFrame source) (completedAllFrame (ofReading normal)) ∧
      (∀ reduct, ¬ CompletedAllFrameStep (completedAllFrame (ofReading normal)) reduct) ∧
      normal.inferredMember.unital = source.inferredMember.unital := by
  obtain ⟨last, path, terminal⟩ := CertifiedPeakCompletion.reaches_normal allFrameRetagRank
    NativeWithAllFrameRetag (completedAllFrame source)
  obtain ⟨proof, rfl⟩ := Quotient.exists_rep last
  have quote : ofReading proof.normalReading = proof := by
    rw [ofReading_normalReading]
    exact congrArg (NativeCutProof.mk proof.type proof.member)
      (NativeJudgement.InnermostCut.eq_normal_of_terminal proof.proof
        ((NativeJudgement.InnermostCut.terminal_iff proof.proof).mpr
          (completedAllFrameTerminal_cutFree proof terminal))).symm
  have observed := completedMixedJoin_preserves_unital
    (completedAllFrame_join_iff_previous.mp ⟨_, path, .refl _⟩)
  refine ⟨proof.normalReading, ?_, ?_, ?_⟩
  · rw [quote]
    exact path
  · rw [quote]
    exact terminal
  · rw [← ofReading_inferred_exact proof.normalReading, quote]
    exact observed.symm

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof
