import CubicalNativeAllFrameCompletion
import CubicalNativeCompatibleConversion

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation UnitalPullStep)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}

/-- Remove exactly the presentation conversion inserted by the
normalized-premise compiler. Its map is the identity, and its
goal is the unital normalization of the actual premise formation. -/
inductive CanonicalFormationIdentity : NativeCutProof s → NativeCutProof s → Prop where
  | erase {A : Small c} {value : Section A} (proof : NativeJudgement true s value) :
    CanonicalFormationIdentity
      ⟨_, _, .convert proof.formation.unital (FibrantIso.identity A) proof⟩ ⟨_, _, proof⟩

theorem CanonicalFormationIdentity.preserves_unital {first next : NativeCutProof s}
    (step : CanonicalFormationIdentity first next) :
    first.inferredMember.unital = next.inferredMember.unital := by
  cases step with
  | erase proof =>
    exact congrArg (InferredMember.mk _ _) (UnitalPullStep.unital_idempotent proof.formation)

def canonicalFormationIdentityRoots : PackedRoots := ⟨CanonicalFormationIdentity⟩

abbrev NativeWithCanonicalFormation (first next : NativeCutProof s) : Prop :=
  NativeWithAllFrameRetag first next ∨ Compatible canonicalFormationIdentityRoots.align first next

def canonicalFormationPackedRoots : NativeJudgement.RootRelation :=
  allFrameRetagPackedRoots.union canonicalFormationIdentityRoots.align

theorem nativeWithCanonicalFormation_iff_compatible {first next : NativeCutProof s} :
    NativeWithCanonicalFormation first next ↔ Compatible canonicalFormationPackedRoots first next := by
  rw [canonicalFormationPackedRoots, compatible_union_iff, ← nativeWithAllFrameRetag_iff_compatible]

theorem CanonicalFormationIdentity.contextual {first next : NativeCutProof s}
    (step : CanonicalFormationIdentity first next) : NativeWithCanonicalFormation first next :=
  .inr (canonicalFormationIdentityRoots.compatible_of_unital step step.preserves_unital)

theorem nativeWithCanonicalFormation_preserves_unital {first next : NativeCutProof s}
    (step : NativeWithCanonicalFormation first next) : first.inferredMember.unital = next.inferredMember.unital :=
  step.elim nativeWithAllFrameRetag_preserves_unital
    (Compatible.preserves_unital_of_roots (roots := canonicalFormationIdentityRoots) CanonicalFormationIdentity.preserves_unital)

private theorem canonicalFormationIdentity_decreases {first next : NativeCutProof s}
    (step : Compatible canonicalFormationIdentityRoots.align first next) :
    AllFrameRetagOrder next.allFrameRetagRank first.allFrameRetagRank := by
  cases step with
  | @atProof A value left right moved =>
    have preserved := moved.preserves_tree_and_cuts (fun edge => by
      have actual : CanonicalFormationIdentity _ _ := edge
      cases actual
      exact ⟨rfl, rfl⟩)
    have smaller := moved.decreases_conversions (fun edge => by
      have actual : CanonicalFormationIdentity _ _ := edge
      cases actual with
      | erase proof => exact Nat.lt_succ_self proof.conversionCount)
    unfold allFrameRetagRank
    rw [preserved.1, preserved.2]
    exact .left _ _ (.left _ _ (.left _ _ (.right _ smaller)))

theorem nativeWithCanonicalFormation_rank_lt {first next : NativeCutProof s}
    (step : NativeWithCanonicalFormation first next) :
    AllFrameRetagOrder next.allFrameRetagRank first.allFrameRetagRank :=
  step.elim nativeWithAllFrameRetag_rank_lt canonicalFormationIdentity_decreases

theorem nativeWithCanonicalFormation_stronglyNormalizing :
    WellFounded (fun next first : NativeCutProof s => NativeWithCanonicalFormation first next) :=
  Subrelation.wf nativeWithCanonicalFormation_rank_lt
    (InvImage.wf allFrameRetagRank (CertifiedPeakCompletion.RankOrder.founded
      (Weight := ((((Nat × Nat) × Nat) × Nat) × Nat) × Nat)))

abbrev CanonicalFormationProof (s : Telescope c n) :=
  CertifiedPeakCompletion.Level (allFrameRetagRank (s := s)) NativeWithCanonicalFormation

def canonicalFormationClass (proof : NativeCutProof s) : CanonicalFormationProof s :=
  CertifiedPeakCompletion.atLevel allFrameRetagRank NativeWithCanonicalFormation proof

abbrev CanonicalFormationStep (first next : CanonicalFormationProof s) : Prop :=
  CertifiedPeakCompletion.Step (allFrameRetagRank (s := s)) NativeWithCanonicalFormation first next

theorem canonicalFormationStep_of_native {first next : NativeCutProof s} (step : NativeWithCanonicalFormation first next) :
    CanonicalFormationStep (canonicalFormationClass first) (canonicalFormationClass next) :=
  let smaller := nativeWithCanonicalFormation_rank_lt step
  ⟨first, next, rfl, rfl, .basis (.inl step) (CertifiedPeakCompletion.RankOrder.leOfLt smaller), smaller⟩

theorem canonicalFormation_confluent {source first next : CanonicalFormationProof s}
    (before : ReductionPath CanonicalFormationStep source first) (after : ReductionPath CanonicalFormationStep source next) :
    ReductionJoin CanonicalFormationStep first next :=
  CertifiedPeakCompletion.confluent allFrameRetagRank NativeWithCanonicalFormation before after

theorem canonicalFormation_stronglyNormalizing :
    WellFounded (fun next first : CanonicalFormationProof s => CanonicalFormationStep first next) :=
  CertifiedPeakCompletion.stronglyNormalizing allFrameRetagRank NativeWithCanonicalFormation

theorem canonicalFormation_join_iff_conversion {first next : NativeCutProof s} :
    ReductionJoin CanonicalFormationStep (canonicalFormationClass first) (canonicalFormationClass next) ↔
      SymmetricConversion NativeWithCanonicalFormation first next :=
  CertifiedPeakCompletion.join_iff_conversion allFrameRetagRank NativeWithCanonicalFormation first next

theorem canonicalFormation_join_trans {first middle next : CanonicalFormationProof s}
    (left : ReductionJoin CanonicalFormationStep first middle) (right : ReductionJoin CanonicalFormationStep middle next) :
    ReductionJoin CanonicalFormationStep first next := by
  obtain ⟨_, fromFirst, fromMiddle⟩ := left
  obtain ⟨_, middleRight, fromNext⟩ := right
  obtain ⟨common, leftTail, rightTail⟩ := canonicalFormation_confluent fromMiddle middleRight
  exact ⟨common, fromFirst.trans leftTail, fromNext.trans rightTail⟩

/-- A native presentation join can be used in any exact typed frame.
The intermediate formations may change along the underlying path. -/
theorem canonicalFormation_join_underPremise {A : Small c} {value : Section A}
    {first next : NativeJudgement true s value}
    (joined : ReductionJoin CanonicalFormationStep (canonicalFormationClass ⟨A, value, first⟩)
      (canonicalFormationClass ⟨A, value, next⟩))
    {out : Presheaf.{0}} {m : Nat} {target : Telescope out m} {B : Small out} {result : Section B}
    (plug : NativeJudgement true s value → NativeJudgement true target result)
    (position : ∀ {left right}, NativeJudgement.CompatibleStep canonicalFormationPackedRoots left right →
      NativeJudgement.CompatibleStep canonicalFormationPackedRoots (plug left) (plug right)) :
    ReductionJoin CanonicalFormationStep (canonicalFormationClass ⟨B, result, plug first⟩)
      (canonicalFormationClass ⟨B, result, plug next⟩) := by
  have compatible : SymmetricConversion (Compatible canonicalFormationPackedRoots) ⟨A, value, first⟩ ⟨A, value, next⟩ :=
    (canonicalFormation_join_iff_conversion.mp joined).lift id (fun edge => .single
      (edge.imp nativeWithCanonicalFormation_iff_compatible.mp nativeWithCanonicalFormation_iff_compatible.mp))
  have framed := Compatible.symmetricConversion_underPremise compatible plug position
  exact canonicalFormation_join_iff_conversion.mpr (framed.lift id (fun edge => .single
    (edge.imp nativeWithCanonicalFormation_iff_compatible.mpr nativeWithCanonicalFormation_iff_compatible.mpr)))

theorem canonicalFormation_join_observation {first next : NativeCutProof s}
    (joined : ReductionJoin CanonicalFormationStep (canonicalFormationClass first) (canonicalFormationClass next)) :
    first.inferredMember.unital = next.inferredMember.unital := by
  have observed {before after : NativeCutProof s} (path : SymmetricConversion NativeWithCanonicalFormation before after) :
      before.inferredMember.unital = after.inferredMember.unital := by
    induction path with
    | refl => rfl
    | more edge _ rest =>
      exact (edge.elim nativeWithCanonicalFormation_preserves_unital
        (fun reverse => (nativeWithCanonicalFormation_preserves_unital reverse).symm)).trans rest
  exact observed (canonicalFormation_join_iff_conversion.mp joined)

theorem canonicalFormation_join_of_mixed {first next : NativeCutProof s}
    (joined : ReductionJoin CompletedMixedStep (completedMixed first) (completedMixed next)) :
    ReductionJoin CanonicalFormationStep (canonicalFormationClass first) (canonicalFormationClass next) := by
  apply canonicalFormation_join_iff_conversion.mpr
  have moves := completedMixed_join_iff_original.mp joined
  have introduced := (nativeWithIntroductionRetag_conversion_iff.trans nativeWithForeignLambdaRetag_conversion_iff).mpr moves
  have allFrames := nativeWithAllFrameRetag_conversion_iff.mpr introduced
  exact allFrames.lift id (fun edge => .single (edge.imp Or.inl Or.inl))

/-- This is the exact wrapper on the checker-produced reading,
not a comparison of arbitrary conversions at equal observations. -/
theorem canonicalFormation_of_unitalReading (read : SurfaceReading s) :
    CanonicalFormationIdentity (ofReading (unitalReading read)) (ofReading read) := by
  have literal : read.term.read.allowCuts.formation = read.formation :=
    eq_of_heq (InferredMember.mk.inj (ofReading_inferred_exact read)).2.2
  change CanonicalFormationIdentity
    ⟨_, _, .convert read.formation.unital (FibrantIso.identity read.type) read.term.read.allowCuts⟩
    ⟨_, _, read.term.read.allowCuts⟩
  rw [← literal]
  exact .erase read.term.read.allowCuts

theorem canonicalFormation_join_unitalReading (read : SurfaceReading s) :
    ReductionJoin CanonicalFormationStep (canonicalFormationClass (ofReading (unitalReading read)))
      (canonicalFormationClass (ofReading read)) :=
  canonicalFormation_join_iff_conversion.mpr (.single (.inl (canonicalFormation_of_unitalReading read).contextual))

private theorem oldStep_in_presentation {first next : NativeCutProof s} (step : Step first next) :
    NativeWithCanonicalFormation first next := by
  have old : NativeWithCutSpecialization first next :=
    .inl (.inl (.inl (.inl (.inl (.inl (.inl step))))))
  exact .inl (.inl (.inl (.inl old)))

/-- Normalizing the premise and the pullback itself gives a proof
that joins the literal pullback in the presentation completion. The
two paths are obtained from one explicit typed substitution. -/
theorem canonicalFormation_normalizedPull_join {old : Presheaf.{0}} {k : Nat} {source : Telescope old k}
    (read : SurfaceReading source) {change : Map c old} (code : MixedSubstitution.Code c source change) :
    ReductionJoin CanonicalFormationStep
      (canonicalFormationClass (ofReading (unitalReading ((unitalReading read).pull s change))))
      (canonicalFormationClass (ofReading (read.pull s change))) := by
  let first := ofReading (unitalReading read)
  let next := ofReading read
  have exposeCut : NativeWithCanonicalFormation (first.underSubstitution s code) (next.underSubstitution s code) := by
    have wrapper := canonicalFormation_of_unitalReading read
    have erased := canonicalFormationIdentityRoots.compatible_of_unital wrapper wrapper.preserves_unital
    exact .inr (erased.underSubstitution s code)
  have before := first.structuralSpecialization_reaches s code
  have after := next.structuralSpecialization_reaches s code
  dsimp only [first, next] at before after
  rw [structuralSpecialization_ofReading] at before after
  have erase := (canonicalFormation_of_unitalReading ((unitalReading read).pull s change)).contextual
  let lift {a b : NativeCutProof s} (path : ReductionPath Step a b) :
      SymmetricConversion NativeWithCanonicalFormation a b :=
    path.lift id (fun step => .single (.inl (oldStep_in_presentation step)))
  have erasePath : SymmetricConversion NativeWithCanonicalFormation
      (ofReading (unitalReading ((unitalReading read).pull s change))) (ofReading ((unitalReading read).pull s change)) :=
    .single (.inl erase)
  have cutPath : SymmetricConversion NativeWithCanonicalFormation
      (first.underSubstitution s code) (next.underSubstitution s code) := .single (.inl exposeCut)
  exact canonicalFormation_join_iff_conversion.mpr (erasePath.trans ((lift before).reverse.trans
    (cutPath.trans (lift after))))

private theorem canonicalFormation_convert_step {A B : Small c} {a : Section A}
    {first next : NativeJudgement true s a} (goal : Derivation c B) (iso : FibrantIso A B)
    (step : NativeWithCanonicalFormation ⟨A, a, first⟩ ⟨A, a, next⟩) :
    NativeWithCanonicalFormation ⟨_, _, .convert goal iso first⟩ ⟨_, _, .convert goal iso next⟩ := by
  rcases step with previous | normalization
  · have typed := nativeWithAllFrameRetag_iff_compatible.mp previous
    exact .inl (nativeWithAllFrameRetag_iff_compatible.mpr (.atProof (.convert goal iso (by cases typed; assumption))))
  · exact .inr (.atProof (.convert goal iso (by cases normalization; assumption)))

private theorem canonicalFormation_path_fibre {first next : NativeCutProof s}
    (path : SymmetricConversion NativeWithCanonicalFormation first next) :
    ∃ proof : NativeJudgement true s first.member,
      next = ⟨first.type, first.member, proof⟩ ∧
      ReductionPath (fun (a b : NativeJudgement true s first.member) =>
        NativeWithCanonicalFormation ⟨first.type, first.member, a⟩ ⟨first.type, first.member, b⟩ ∨
          NativeWithCanonicalFormation ⟨first.type, first.member, b⟩ ⟨first.type, first.member, a⟩)
        first.proof proof := by
  have aligned {left right : NativeCutProof s} (step : NativeWithCanonicalFormation left right) :
      ∃ proof : NativeJudgement true s left.member, right = ⟨left.type, left.member, proof⟩ := by
    rcases step with previous | normalization
    · cases nativeWithAllFrameRetag_iff_compatible.mp previous with
      | atProof => exact ⟨_, rfl⟩
    · cases normalization with
      | atProof => exact ⟨_, rfl⟩
  have alignedReverse {left right : NativeCutProof s} (step : NativeWithCanonicalFormation right left) :
      ∃ proof : NativeJudgement true s left.member, right = ⟨left.type, left.member, proof⟩ := by
    rcases step with previous | normalization
    · cases nativeWithAllFrameRetag_iff_compatible.mp previous with
      | atProof => exact ⟨_, rfl⟩
    · cases normalization with
      | atProof => exact ⟨_, rfl⟩
  induction path with
  | refl => exact ⟨_, rfl, .refl _⟩
  | more edge _ rest =>
    obtain ⟨_, rfl⟩ := edge.elim aligned alignedReverse
    obtain ⟨_, same, tail⟩ := rest
    exact ⟨_, same, .more edge tail⟩

/-- Keep the selected conversion, its target, and its dependent
section when replaying a canonical-formation join under an ascription. -/
theorem canonicalFormation_ascription_join {first next : SurfaceReading s} {A : Small c}
    (goal : Derivation c A) (typeEq : first.type = next.type) (iso : FibrantIso first.type A)
    (joined : ReductionJoin CanonicalFormationStep (canonicalFormationClass (ofReading first))
      (canonicalFormationClass (ofReading next))) :
    ReductionJoin CanonicalFormationStep
      (canonicalFormationClass (ofReading (.ofDecorated (.convert goal iso first.term))))
      (canonicalFormationClass (ofReading (SurfaceReading.ofDecorated
        (.convert goal (cast (congrArg (fun B => FibrantIso B A) typeEq) iso) next.term)))) := by
  obtain ⟨body, exactEnd, indexed⟩ := canonicalFormation_path_fibre (canonicalFormation_join_iff_conversion.mp joined)
  cases first with
  | mk firstType firstValue firstTerm =>
    cases next with
    | mk nextType nextValue nextTerm =>
      change firstType = nextType at typeEq
      subst nextType
      have values : nextValue = firstValue := eq_of_heq (NativeCutProof.mk.inj exactEnd).2.1
      subst nextValue
      have proof : nextTerm.read.allowCuts = body := eq_of_heq (NativeCutProof.mk.inj exactEnd).2.2
      subst body
      apply canonicalFormation_join_iff_conversion.mpr
      exact indexed.lift (fun term => (⟨_, _, .convert goal iso term⟩ : NativeCutProof s))
        (fun step => .single (step.imp (canonicalFormation_convert_step goal iso) (canonicalFormation_convert_step goal iso)))

theorem canonicalFormation_join_under_unitalReading {first next : SurfaceReading s}
    (joined : ReductionJoin CanonicalFormationStep (canonicalFormationClass (ofReading first))
      (canonicalFormationClass (ofReading next))) :
    ReductionJoin CanonicalFormationStep (canonicalFormationClass (ofReading (unitalReading first)))
      (canonicalFormationClass (ofReading (unitalReading next))) := by
  obtain ⟨common, left, right⟩ := joined
  exact ⟨common, .more (canonicalFormationStep_of_native (canonicalFormation_of_unitalReading first).contextual) left,
    .more (canonicalFormationStep_of_native (canonicalFormation_of_unitalReading next).contextual) right⟩

theorem canonicalFormation_reaches_cutFree (proof : NativeCutProof s) :
    ∃ reading : SurfaceReading s,
      ReductionPath CanonicalFormationStep (canonicalFormationClass proof) (canonicalFormationClass (ofReading reading)) ∧
      (∀ next, ¬ CanonicalFormationStep (canonicalFormationClass (ofReading reading)) next) ∧
      reading.inferredMember.unital = proof.inferredMember.unital := by
  obtain ⟨normal, path, terminal⟩ := CertifiedPeakCompletion.reaches_normal allFrameRetagRank
    NativeWithCanonicalFormation (canonicalFormationClass proof)
  obtain ⟨actual, rfl⟩ := Quotient.exists_rep normal
  have cutFree : actual.proof.explicitCuts = 0 := by
    apply (NativeJudgement.InnermostCut.terminal_iff actual.proof).mp
    intro next step
    exact terminal _ (canonicalFormationStep_of_native (oldStep_in_presentation (.atProof step)))
  have quoted : ofReading actual.normalReading = actual := by
    rw [ofReading_normalReading]
    exact congrArg (NativeCutProof.mk actual.type actual.member)
      (NativeJudgement.InnermostCut.eq_normal_of_terminal actual.proof
        ((NativeJudgement.InnermostCut.terminal_iff actual.proof).mpr cutFree)).symm
  refine ⟨actual.normalReading, ?_, ?_, ?_⟩
  · rw [quoted]
    exact path
  · rw [quoted]
    exact terminal
  · rw [← ofReading_inferred_exact, quoted]
    exact (canonicalFormation_join_observation ⟨_, path, .refl _⟩).symm

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof
