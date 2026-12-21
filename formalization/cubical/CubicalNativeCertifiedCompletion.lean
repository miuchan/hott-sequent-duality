import CubicalNativeKanWallForks
import CubicalCertifiedPeakCompletion

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

mutual
  /-- The logical tree size used by the native reduction, computed
  directly from the finite tree rather than the generated SizeOf. -/
  def RuleTree.computedSize : RuleTree → Nat
    | .node _ children => 2 + RuleTree.childrenSize children
  termination_by structural tree => tree

  def RuleTree.childrenSize : List RuleTree → Nat
    | [] => 1
    | child :: remaining => 1 + child.computedSize + RuleTree.childrenSize remaining
  termination_by structural children => children
end

mutual
  theorem RuleTree.computedSize_exact (tree : RuleTree) : tree.computedSize = sizeOf tree := by
    cases tree with
    | node rule children =>
      have unitSize : sizeOf rule = 1 := by cases rule <;> rfl
      simp only [RuleTree.computedSize, RuleTree.node.sizeOf_spec, RuleTree.childrenSize_exact children, unitSize]
  termination_by structural tree

  theorem RuleTree.childrenSize_exact (children : List RuleTree) : childrenSize children = sizeOf children := by
    cases children with
    | nil => rfl
    | cons child rest =>
      simp only [RuleTree.childrenSize, List.cons.sizeOf_spec, computedSize_exact child, childrenSize_exact rest]
  termination_by structural children
end

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open SimpleFunctions (ReductionJoin ReductionPath)
open CertifiedPeakCompletion (Trace CompiledTrace)

variable {c : Presheaf.{0}} {s : Telescope c n}

def completionRank (input : NativeCutProof s) : ((Nat × Nat) × Nat) × Nat :=
  (((input.proof.tree.computedSize, input.proof.explicitCuts), input.proof.conversionCount), input.proof.skeleton.number)

theorem completionRank_exact (input : NativeCutProof s) : input.completionRank = input.endpointSkeletonRank := by
  simp only [completionRank, endpointSkeletonRank, endpointReplayRank, NativeJudgement.RuleTree.computedSize_exact]

/-- Rank-preserving certificates are quotiented rather than oriented.
A directed edge retains a certified old trace and strictly lowers
the four-coordinate native rank. -/
abbrev CompletedProof (s : Telescope c n) :=
  CertifiedPeakCompletion.Level (completionRank (s := s)) WithRankedKanWalls

def completed (proof : NativeCutProof s) : CompletedProof s :=
  CertifiedPeakCompletion.atLevel completionRank WithRankedKanWalls proof

abbrev CompletedStep (first next : CompletedProof s) : Prop :=
  CertifiedPeakCompletion.Step (completionRank (s := s)) WithRankedKanWalls first next

/-- A supplied finite conversion compiles to two descending
certificates at a visited point of least rank. -/
def compileNativeTrace {first next : NativeCutProof s} (trace : Trace WithRankedKanWalls first next) :
    CompiledTrace completionRank trace :=
  trace.compile completionRank

theorem completedStep_of_native {first next : NativeCutProof s} (step : WithRankedKanWalls first next) :
    CompletedStep (completed first) (completed next) := by
  have smaller := withRankedKanWalls_rank_lt step
  rw [← completionRank_exact first, ← completionRank_exact next] at smaller
  exact ⟨first, next, rfl, rfl, .basis (.inl step) (CertifiedPeakCompletion.RankOrder.leOfLt smaller), smaller⟩

theorem completedPath_of_native {first next : NativeCutProof s}
    (path : ReductionPath WithRankedKanWalls first next) : ReductionPath CompletedStep (completed first) (completed next) :=
  path.lift completed (fun step => .single (completedStep_of_native step))

private theorem nativeCertificate {first next : NativeCutProof s}
    (path : ReductionPath WithRankedKanWalls first next) :
    CertifiedPeakCompletion.Certificate completionRank WithRankedKanWalls first next := by
  induction path with
  | refl => exact .refl _
  | @more first next target step rest ih =>
    have smaller := withRankedKanWalls_rank_lt step
    rw [← completionRank_exact first, ← completionRank_exact next] at smaller
    exact .trans (.basis (.inl step) (CertifiedPeakCompletion.RankOrder.leOfLt smaller)) ih

/-- Equal ranks at a witnessed peak require no arbitrary ordering of
the retained proof payloads. The two old paths certify one class. -/
theorem completed_equal_rank_peak {source first next : NativeCutProof s}
    (left : ReductionPath WithRankedKanWalls source first) (right : ReductionPath WithRankedKanWalls source next)
    (equal : first.completionRank = next.completionRank) : completed first = completed next := by
  have weak : CertifiedPeakCompletion.RankOrder.le (completionRank next) (completionRank first) :=
    equal ▸ CertifiedPeakCompletion.RankOrder.leRefl (completionRank next)
  exact Quotient.sound (s := CertifiedPeakCompletion.levelSetoid completionRank WithRankedKanWalls)
    ⟨equal, .peak (nativeCertificate left) (nativeCertificate right) weak⟩

theorem completed_stronglyNormalizing :
    WellFounded (fun next first : CompletedProof s => CompletedStep first next) :=
  CertifiedPeakCompletion.stronglyNormalizing completionRank WithRankedKanWalls

theorem completed_confluent {source first next : CompletedProof s}
    (left : ReductionPath CompletedStep source first) (right : ReductionPath CompletedStep source next) :
    ReductionJoin CompletedStep first next :=
  CertifiedPeakCompletion.confluent completionRank WithRankedKanWalls left right

theorem completed_normal_unique {source first next : CompletedProof s}
    (left : ReductionPath CompletedStep source first) (right : ReductionPath CompletedStep source next)
    (leftTerminal : ∀ reduct, ¬ CompletedStep first reduct)
    (rightTerminal : ∀ reduct, ¬ CompletedStep next reduct) : first = next := by
  obtain ⟨_, fromLeft, fromRight⟩ := completed_confluent left right
  exact (fromLeft.eq_of_normal leftTerminal).trans (fromRight.eq_of_normal rightTerminal).symm

/-- The literal compound relation stays exactly conservative for
the existing native computation with contextual identity erasure. -/
theorem completed_join_iff_nativeConversion {first next : NativeCutProof s} :
    ReductionJoin CompletedStep (completed first) (completed next) ↔
      SymmetricConversion RepairedBoundaryWithIdentity first next :=
  (CertifiedPeakCompletion.join_iff_conversion completionRank WithRankedKanWalls first next).trans
    (withRankedKanWalls_conversion_iff.trans
      (withEndpointSkeletonReplay_conversion_iff.trans withDeclaredEndpointReplay_conversion_iff))

private theorem native_symmetric_inferred {first next : NativeCutProof s}
    (path : SymmetricConversion WithRankedKanWalls first next) : first.inferredMember = next.inferredMember := by
  induction path with
  | refl => rfl
  | more move _ ih => exact (move.elim withRankedKanWalls_preserves_inferredMember
      (fun reverse => (withRankedKanWalls_preserves_inferredMember reverse).symm)).trans ih

/-- Every completed reduction between representatives keeps the
whole inferred member, including its literal formation. -/
theorem completedPath_preserves_inferredMember {first next : NativeCutProof s}
    (path : ReductionPath CompletedStep (completed first) (completed next)) : first.inferredMember = next.inferredMember :=
  native_symmetric_inferred ((CertifiedPeakCompletion.join_iff_conversion completionRank WithRankedKanWalls first next).mp
    ⟨_, path, .refl _⟩)

private theorem includes_structural {first next : NativeCutProof s} (step : Step first next) :
    WithRankedKanWalls first next := .inl (.inl (.inl (.inl step)))

theorem completedTerminal_cutFree (proof : NativeCutProof s)
    (terminal : ∀ target, ¬ CompletedStep (completed proof) target) : proof.proof.explicitCuts = 0 := by
  apply (NativeJudgement.InnermostCut.terminal_iff proof.proof).mp
  intro target cut
  exact terminal (completed ⟨_, _, target⟩) (completedStep_of_native (includes_structural (.atProof cut)))

theorem completedTerminal_is_quoted (proof : NativeCutProof s)
    (terminal : ∀ target, ¬ CompletedStep (completed proof) target) : ofReading proof.normalReading = proof := by
  rw [ofReading_normalReading]
  have empty := completedTerminal_cutFree proof terminal
  have normal := NativeJudgement.InnermostCut.eq_normal_of_terminal proof.proof
    ((NativeJudgement.InnermostCut.terminal_iff proof.proof).mpr empty)
  exact congrArg (NativeCutProof.mk proof.type proof.member) normal.symm

theorem ofReading_inferred_exact (read : SurfaceReading s) : (ofReading read).inferredMember = read.inferredMember := by
  have form : read.term.read.allowCuts.formation = read.term.read.formation := by
    rw [← read.term.read.allowCuts.eliminate_formation, NativeJudgement.allowCuts_eliminate]
  exact congrArg (InferredMember.mk read.type read.member) form

/-- The witnessed quotient is globally confluent and normalizing,
and every reached terminal is represented by an actual cut-free
annotated proof with the exact original inferred member. -/
theorem completed_reaches_cutFree (source : NativeCutProof s) :
    ∃ normal : SurfaceReading s,
      ReductionPath CompletedStep (completed source) (completed (ofReading normal)) ∧
      (∀ target, ¬ CompletedStep (completed (ofReading normal)) target) ∧
      normal.inferredMember = source.inferredMember := by
  obtain ⟨last, path, terminal⟩ :=
    CertifiedPeakCompletion.reaches_normal completionRank WithRankedKanWalls (completed source)
  obtain ⟨proof, rfl⟩ := Quotient.exists_rep last
  have same := completedTerminal_is_quoted proof terminal
  refine ⟨proof.normalReading, ?_, ?_, ?_⟩
  · rw [same]
    exact path
  · rw [same]
    exact terminal
  · have inferred : (ofReading proof.normalReading).inferredMember = source.inferredMember := by
      rw [same]
      exact (completedPath_preserves_inferredMember path).symm
    exact (ofReading_inferred_exact proof.normalReading).symm.trans inferred

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open NativeCutProof (WithRankedKanWalls CompletedStep completed ofReading)
open SimpleFunctions (ReductionPath)

variable {c : Presheaf.{0}} {s : Telescope c n} {decls : VariableDeclarations s} {host : Host}

private theorem included_repaired {first next : NativeCutProof s} (step : NativeCutProof.RepairedBoundaryComputation first next) :
    WithRankedKanWalls first next :=
  .inl (.inl (NativeCutProof.include_old_endpoint_computation (.inl (NativeCutProof.repairedBoundary_in_specialized step))))

/-- Every admitted written principal rule is represented in the
globally confluent witnessed completion at the exact compiled target. -/
theorem principalRoot_replays_completed {source target : CutSource s decls} (mode : PrincipalRoot host source target) :
    ∃ before after, Derives host source before ∧ Derives host target after ∧
      ∀ native : ExactNativeTrace before source.explicitCuts,
        ReductionPath CompletedStep (completed native.atProof) (completed (ofReading after)) := by
  obtain ⟨before, after, checked, result, replay⟩ := principalRoot_replays_repaired mode
  exact ⟨before, after, checked, result, fun native => NativeCutProof.completedPath_of_native
    ((replay native).lift id (fun step => .single (included_repaired step)))⟩

theorem Derives.completed_source_cutFree {source : CutSource s decls} {read : SurfaceReading s}
    (checked : Derives host source read) :
    ∃ (native : ExactNativeTrace read source.explicitCuts) (normal : SurfaceReading s),
      ReductionPath CompletedStep (completed native.atProof) (completed (ofReading normal)) ∧
      (∀ target, ¬ CompletedStep (completed (ofReading normal)) target) ∧
      normal.inferredMember = read.inferredMember := by
  obtain ⟨native⟩ := checked.exactNativeTrace
  obtain ⟨normal, path, terminal, exactRead⟩ := NativeCutProof.completed_reaches_cutFree native.atProof
  have fromInput := NativeCutProof.completedPath_of_native (native.reaches_compiled.lift id
    (fun step => .single (included_repaired (.inl step))))
  exact ⟨native, normal, path, terminal, exactRead.trans
    ((NativeCutProof.completedPath_preserves_inferredMember fromInput).trans (NativeCutProof.ofReading_inferred_exact read))⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
