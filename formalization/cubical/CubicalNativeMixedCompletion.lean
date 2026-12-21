import CubicalNativeIntroductionRetagTransport
import CubicalUnitalWrittenCompiler

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open CertifiedPeakCompletion (Certificate CompiledTrace RankOrder Trace)
open SimpleFunctions (ReductionJoin ReductionPath)
open ScheduledRussellProducts (Small)
open NativeJudgement (CompatibleStep)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}

/-- Compute the rank of the mixed native calculus directly from
the finite proof tree and the actual annotation counts. -/
def mixedCompletionRank (proof : NativeCutProof s) : ((((Nat × Nat) × Nat) × Nat) × Nat) × Nat :=
  (((((proof.proof.tree.computedSize, proof.proof.explicitCuts), proof.proof.conversionCount),
    proof.proof.identityAnnotationCount .supplied), proof.proof.identityAnnotationCount .conversionGoals),
    proof.proof.skeleton.number)

theorem mixedCompletionRank_exact (proof : NativeCutProof s) :
    proof.mixedCompletionRank = proof.cutSpecializationRank := by
  simp only [mixedCompletionRank, cutSpecializationRank, endpointReplayRank,
    NativeJudgement.RuleTree.computedSize_exact]

/-- Only rank-preserving certificates are equations of classes.
A proper reduction must exhibit a certificate and reduce the rank. -/
abbrev CompletedMixedProof (s : Telescope c n) :=
  CertifiedPeakCompletion.Level (mixedCompletionRank (s := s)) NativeWithIntroductionRetag

def completedMixed (proof : NativeCutProof s) : CompletedMixedProof s :=
  CertifiedPeakCompletion.atLevel mixedCompletionRank NativeWithIntroductionRetag proof

abbrev CompletedMixedStep (first next : CompletedMixedProof s) : Prop :=
  CertifiedPeakCompletion.Step (mixedCompletionRank (s := s)) NativeWithIntroductionRetag first next

/-- On supplied finite conversion data, the compiler computes a
visited minimum and both directed certificates. -/
def compileMixedTrace {first next : NativeCutProof s} (trace : Trace NativeWithIntroductionRetag first next) :
    CompiledTrace mixedCompletionRank trace :=
  trace.compile mixedCompletionRank

private theorem mixed_smaller {first next : NativeCutProof s} (move : NativeWithIntroductionRetag first next) :
    RankOrder.lt next.mixedCompletionRank first.mixedCompletionRank := by
  rw [mixedCompletionRank_exact, mixedCompletionRank_exact]
  exact nativeWithIntroductionRetag_rank_lt move

theorem completedMixedStep_of_native {first next : NativeCutProof s}
    (move : NativeWithIntroductionRetag first next) :
    CompletedMixedStep (completedMixed first) (completedMixed next) :=
  ⟨first, next, rfl, rfl, .basis (.inl move) (RankOrder.leOfLt (mixed_smaller move)), mixed_smaller move⟩

theorem completedMixedPath_of_native {first next : NativeCutProof s}
    (moves : ReductionPath NativeWithIntroductionRetag first next) :
    ReductionPath CompletedMixedStep (completedMixed first) (completedMixed next) :=
  moves.lift completedMixed (fun move => .single (completedMixedStep_of_native move))

theorem completedMixed_stronglyNormalizing :
    WellFounded (fun next first : CompletedMixedProof s => CompletedMixedStep first next) :=
  CertifiedPeakCompletion.stronglyNormalizing mixedCompletionRank NativeWithIntroductionRetag

theorem completedMixed_confluent {source first next : CompletedMixedProof s}
    (left : ReductionPath CompletedMixedStep source first) (right : ReductionPath CompletedMixedStep source next) :
    ReductionJoin CompletedMixedStep first next :=
  CertifiedPeakCompletion.confluent mixedCompletionRank NativeWithIntroductionRetag left right

theorem completedMixed_join_iff_original {first next : NativeCutProof s} :
    ReductionJoin CompletedMixedStep (completedMixed first) (completedMixed next) ↔
      SymmetricConversion NativeWithCutSpecialization first next :=
  (CertifiedPeakCompletion.join_iff_conversion mixedCompletionRank NativeWithIntroductionRetag first next).trans
    (nativeWithIntroductionRetag_conversion_iff.trans nativeWithForeignLambdaRetag_conversion_iff)

theorem completedMixed_normal_unique {source first next : CompletedMixedProof s}
    (left : ReductionPath CompletedMixedStep source first) (right : ReductionPath CompletedMixedStep source next)
    (firstTerminal : ∀ reduct, ¬ CompletedMixedStep first reduct)
    (nextTerminal : ∀ reduct, ¬ CompletedMixedStep next reduct) : first = next := by
  obtain ⟨_, fromFirst, fromNext⟩ := completedMixed_confluent left right
  exact (fromFirst.eq_of_normal firstTerminal).trans (fromNext.eq_of_normal nextTerminal).symm

private theorem original_conversion_preserves_unital {first next : NativeCutProof s}
    (moves : SymmetricConversion NativeWithCutSpecialization first next) :
    first.inferredMember.unital = next.inferredMember.unital := by
  induction moves with
  | refl => rfl
  | more edge _ rest =>
    exact (edge.elim nativeWithCutSpecialization_preserves_unital
      (fun reversed => (nativeWithCutSpecialization_preserves_unital reversed).symm)).trans rest

theorem completedMixedJoin_preserves_unital {first next : NativeCutProof s}
    (joined : ReductionJoin CompletedMixedStep (completedMixed first) (completedMixed next)) :
    first.inferredMember.unital = next.inferredMember.unital :=
  original_conversion_preserves_unital (completedMixed_join_iff_original.mp joined)

theorem completedMixedPath_preserves_unital {first next : NativeCutProof s}
    (moves : ReductionPath CompletedMixedStep (completedMixed first) (completedMixed next)) :
    first.inferredMember.unital = next.inferredMember.unital :=
  completedMixedJoin_preserves_unital ⟨_, moves, .refl _⟩

private theorem mixedConversion_fibre {first next : NativeCutProof s}
    (moves : SymmetricConversion NativeWithCutSpecialization first next) :
    ∃ proof : NativeJudgement true s first.member,
      next = ⟨first.type, first.member, proof⟩ ∧
      ReductionPath (CertifiedPeakCompletion.Signed (CompatibleStep cutSpecializationPackedRoots))
        first.proof proof := by
  induction moves with
  | refl => exact ⟨_, rfl, .refl _⟩
  | more edge _ rest =>
    rcases edge with forward | backward
    · cases nativeWithCutSpecialization_iff_compatible.mp forward with
      | atProof moved =>
        obtain ⟨proof, same, path⟩ := rest
        exact ⟨proof, same, .more (.inl moved) path⟩
    · cases nativeWithCutSpecialization_iff_compatible.mp backward with
      | atProof moved =>
        obtain ⟨proof, same, path⟩ := rest
        exact ⟨proof, same, .more (.inr moved) path⟩

/-- A completed join lifts under any actual typed compatible
premise, including the indexed endpoint and wall premises. -/
theorem completedMixedJoin_underPremise {A : Small c} {value : Section A}
    {first next : NativeJudgement true s value}
    (joined : ReductionJoin CompletedMixedStep (completedMixed ⟨A, value, first⟩) (completedMixed ⟨A, value, next⟩))
    {out : Presheaf.{0}} {m : Nat} {target : Telescope out m} {B : Small out} {member : Section B}
    (plug : NativeJudgement true s value → NativeJudgement true target member)
    (liftStep : ∀ {left right}, CompatibleStep cutSpecializationPackedRoots left right →
      CompatibleStep cutSpecializationPackedRoots (plug left) (plug right)) :
    ReductionJoin CompletedMixedStep (completedMixed ⟨B, member, plug first⟩)
      (completedMixed ⟨B, member, plug next⟩) := by
  obtain ⟨last, exactEnd, indexed⟩ := mixedConversion_fibre (completedMixed_join_iff_original.mp joined)
  have same : next = last := eq_of_heq (NativeCutProof.mk.inj exactEnd).2.2
  subst last
  apply completedMixed_join_iff_original.mpr
  exact indexed.lift (NativeCutProof.mk B member ∘ plug) (fun edge => .single (edge.imp
    (fun forward => nativeWithCutSpecialization_iff_compatible.mpr (.atProof (liftStep forward)))
    (fun backward => nativeWithCutSpecialization_iff_compatible.mpr (.atProof (liftStep backward)))))

private theorem mixed_structural {first next : NativeCutProof s} (cut : Step first next) :
    NativeWithIntroductionRetag first next :=
  .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl cut))))))))

/-- A typed mixed substitution preserves completed joinability even
after the two substitution nodes have actually been eliminated. -/
theorem completedMixedJoin_structuralSpecialization {first next : NativeCutProof s}
    (joined : ReductionJoin CompletedMixedStep (completedMixed first) (completedMixed next))
    {out : Presheaf.{0}} {m : Nat} (target : Telescope out m) {change : Map out c}
    (code : MixedSubstitution.Code out s change) :
    ReductionJoin CompletedMixedStep (completedMixed (first.structuralSpecialization target change))
      (completedMixed (next.structuralSpecialization target change)) := by
  let Frame := fun proof : NativeCutProof s => proof.underSubstitution target code
  have liftMove {a b : NativeCutProof s} (edge : NativeWithCutSpecialization a b) :
      NativeWithCutSpecialization (Frame a) (Frame b) :=
    nativeWithCutSpecialization_iff_compatible.mpr
      ((nativeWithCutSpecialization_iff_compatible.mp edge).underSubstitution target code)
  have framed : SymmetricConversion NativeWithCutSpecialization (Frame first) (Frame next) :=
    (completedMixed_join_iff_original.mp joined).lift Frame (fun edge => .single (edge.imp liftMove liftMove))
  apply completedMixed_join_iff_original.mpr
  have execute {proof : NativeCutProof s} : SymmetricConversion NativeWithCutSpecialization
      (Frame proof) (proof.structuralSpecialization target change) :=
    SymmetricConversion.of_path ((proof.structuralSpecialization_reaches target code).lift id
      (fun edge => .single (.inl (.inl (.inl (.inl (.inl (.inl (.inl edge)))))))))
  exact execute.reverse.trans (framed.trans execute)

theorem completedMixedTerminal_cutFree (proof : NativeCutProof s)
    (terminal : ∀ reduct, ¬ CompletedMixedStep (completedMixed proof) reduct) :
    proof.proof.explicitCuts = 0 := by
  apply (NativeJudgement.InnermostCut.terminal_iff proof.proof).mp
  intro next cut
  exact terminal (completedMixed ⟨_, _, next⟩) (completedMixedStep_of_native (mixed_structural (.atProof cut)))

theorem completedMixedTerminal_quoted (proof : NativeCutProof s)
    (terminal : ∀ reduct, ¬ CompletedMixedStep (completedMixed proof) reduct) :
    ofReading proof.normalReading = proof := by
  rw [ofReading_normalReading]
  have empty := completedMixedTerminal_cutFree proof terminal
  have normal := NativeJudgement.InnermostCut.eq_normal_of_terminal proof.proof
    ((NativeJudgement.InnermostCut.terminal_iff proof.proof).mpr empty)
  exact congrArg (NativeCutProof.mk proof.type proof.member) normal.symm

/-- Every mixed proof reaches a unique terminal class, and that
class has a literal cut-free representative at the same full
unital judgement. -/
theorem completedMixed_reaches_cutFree (source : NativeCutProof s) :
    ∃ normal : SurfaceReading s,
      ReductionPath CompletedMixedStep (completedMixed source) (completedMixed (ofReading normal)) ∧
      (∀ reduct, ¬ CompletedMixedStep (completedMixed (ofReading normal)) reduct) ∧
      normal.inferredMember.unital = source.inferredMember.unital := by
  obtain ⟨last, path, terminal⟩ := CertifiedPeakCompletion.reaches_normal mixedCompletionRank
    NativeWithIntroductionRetag (completedMixed source)
  obtain ⟨proof, rfl⟩ := Quotient.exists_rep last
  have quote := completedMixedTerminal_quoted proof terminal
  refine ⟨proof.normalReading, ?_, ?_, ?_⟩
  · rw [quote]
    exact path
  · rw [quote]
    exact terminal
  · rw [← ofReading_inferred_exact proof.normalReading, quote]
    exact (completedMixedPath_preserves_unital path).symm

theorem completedMixed_legacy_trace_cutFree {read : SurfaceReading s} {cuts : Nat}
    (native : ExactNativeTrace read cuts) :
    ∃ normal : SurfaceReading s,
      ReductionPath CompletedMixedStep (completedMixed native.atProof) (completedMixed (ofReading normal)) ∧
      (∀ reduct, ¬ CompletedMixedStep (completedMixed (ofReading normal)) reduct) ∧
      normal.inferredMember.unital = read.inferredMember.unital := by
  obtain ⟨normal, path, terminal, observed⟩ := completedMixed_reaches_cutFree native.atProof
  have compiled := completedMixedPath_of_native (native.reaches_compiled.lift id
    (fun move => .single (mixed_structural move)))
  exact ⟨normal, path, terminal, observed.trans
    ((completedMixedPath_preserves_unital compiled).trans (congrArg InferredMember.unital (ofReading_inferred_exact read)))⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open NativeCutProof (CompletedMixedStep completedMixed ofReading completedMixed_reaches_cutFree)
open SimpleFunctions (ReductionPath)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}

/-- An accepted normalized-premise script has a terminal mixed
certificate that reads back its exact checked observation. -/
theorem eliminateUnital_completedMixed_cutFree {host : Host} {written : CutSource s decls} {read : SurfaceReading s}
    (accepted : eliminateUnital host written = some read) :
    ∃ normal : SurfaceReading s,
      ReductionPath CompletedMixedStep (completedMixed (ofReading read)) (completedMixed (ofReading normal)) ∧
      (∀ reduct, ¬ CompletedMixedStep (completedMixed (ofReading normal)) reduct) ∧
      ∀ receiver : Conversions,
        (ParameterSurface.decorated (unitalReading normal).term).infer receiver = observeUnital host written := by
  have observed : observeUnital host written = some read.inferredMember := by
    rw [← eliminateUnital_exact, accepted]
    rfl
  have fixed := observeUnital_fixed host written
  rw [observed] at fixed
  obtain ⟨normal, path, terminal, exactUnital⟩ := completedMixed_reaches_cutFree (ofReading read)
  refine ⟨normal, path, terminal, fun _ => ?_⟩
  change some (unitalReading normal).inferredMember = observeUnital host written
  rw [unitalReading_inferred, exactUnital, NativeCutProof.ofReading_inferred_exact, Option.some.inj fixed, observed]

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
