import CubicalNativePathSpecializationReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)
open LexicalRussell.Direct.CutSource.NativeCutProof (replacePremise)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}

/-- An actual typed common predecessor and two forward schedules. -/
def ProofSpan (roots : RootRelation) (first next : NativeJudgement true s a) : Prop :=
  ∃ source, ReductionPath (CompatibleStep roots) source first ∧ ReductionPath (CompatibleStep roots) source next

private theorem ProofSpan.lift {roots : RootRelation} {first next : NativeJudgement true s a}
    (span : ProofSpan roots first next)
    {new : Presheaf.{0}} {target : Telescope new m} {B : Small new} {b : Section B}
    (plug : NativeJudgement true s a → NativeJudgement true target b)
    (position : ∀ {left right}, CompatibleStep roots left right → CompatibleStep roots (plug left) (plug right)) :
    ProofSpan roots (plug first) (plug next) := by
  obtain ⟨source, before, after⟩ := span
  exact ⟨plug source, before.lift plug (fun step => .single (position step)),
    after.lift plug (fun step => .single (position step))⟩

private theorem replacePremise_self {Index : Type} [DecidableEq Index] {Premise : Index → Type u}
    (before : ∀ i, Premise i) (row : Index) (value : Premise row) :
    replacePremise before row value row = value := by
  unfold replacePremise
  rw [dite_eq_left (Eq.refl row)]

private theorem replacePremise_rebuild {Index : Type} [DecidableEq Index] {Premise : Index → Type u}
    (before after : ∀ i, Premise i) (row : Index)
    (unchanged : ∀ j, j ≠ row → before j = after j) :
    replacePremise before row (after row) = after := by
  funext j
  by_cases selected : j = row
  · subst j
    exact replacePremise_self before row (after row)
  · rw [replacePremise, dite_eq_right selected]
    exact unchanged j selected

private theorem replacePremise_original {Index : Type} [DecidableEq Index] {Premise : Index → Type u}
    (before : ∀ i, Premise i) (row : Index) :
    replacePremise before row (before row) = before :=
  replacePremise_rebuild before before row (fun _ _ => rfl)

theorem compatibleStep_span {old new : RootRelation}
    (rootSpan : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
      {first next : NativeJudgement true s a}, new.moves first next → ProofSpan old first next)
    {first next : NativeJudgement true s a} (step : CompatibleStep new first next) :
    ProofSpan old first next := by
  induction step with
  | root moved => exact rootSpan moved
  | underCut code _ ih => exact ih.lift (NativeJudgement.substitute rfl code) (fun edge => .underCut code edge)
  | lambda form _ ih => exact ih.lift (NativeJudgement.lambda form) (fun edge => .lambda form edge)
  | applyFn form arg _ ih => exact ih.lift (fun proof => NativeJudgement.apply form proof arg) (fun edge => .applyFn form arg edge)
  | applyArg form fn _ ih => exact ih.lift (NativeJudgement.apply form fn) (fun edge => .applyArg form fn edge)
  | pairLeft form tail _ ih => exact ih.lift (fun proof => NativeJudgement.pair form proof tail) (fun edge => .pairLeft form tail edge)
  | pairRight form head _ ih => exact ih.lift (NativeJudgement.pair form head) (fun edge => .pairRight form head edge)
  | first form _ ih => exact ih.lift (NativeJudgement.first form) (fun edge => .first form edge)
  | second form _ ih => exact ih.lift (NativeJudgement.second form) (fun edge => .second form edge)
  | convert form iso _ ih => exact ih.lift (NativeJudgement.convert form iso) (fun edge => .convert form iso edge)
  | path _ ih => exact ih.lift (NativeJudgement.path) (fun edge => .path edge)
  | pathBody boundary fit _ ih => exact ih.lift (fun proof => NativeJudgement.pathAt boundary proof fit) (fun edge => .pathBody boundary fit edge)
  | pathApply form line position _ ih => exact ih.lift (fun proof => NativeJudgement.pathApply form line proof position) (fun edge => .pathApply form line position edge)
  | kanCap faces form walls fit _ ih => exact ih.lift (fun proof => NativeJudgement.kan faces form proof walls fit) (fun edge => .kanCap faces form walls fit edge)
  | glueBase formed part fit _ ih => exact ih.lift (fun proof => NativeJudgement.glue formed proof part fit) (fun edge => .glueBase formed part fit edge)
  | gluePart formed base fit _ ih => exact ih.lift (fun proof => NativeJudgement.glue formed base proof fit) (fun edge => .gluePart formed base fit edge)
  | unglue formed _ ih => exact ih.lift (NativeJudgement.unglue formed) (fun edge => .unglue formed edge)
  | russellCode meaning body _ ih => exact ih.lift (fun proof => NativeJudgement.russell meaning proof body) (fun edge => .russellCode meaning body edge)
  | russellValue meaning head _ ih => exact ih.lift (NativeJudgement.russell meaning head) (fun edge => .russellValue meaning head edge)
  | @pathEndpoint c count s ambient member ends body fit before after row _ siblings ih =>
    let plug := fun proof => NativeJudgement.pathAt (replacePremise before row proof) body fit
    have through : ∀ {first next}, CompatibleStep old first next → CompatibleStep old (plug first) (plug next) := by
      intro first next move
      apply CompatibleStep.pathEndpoint body fit row
      · simpa only [replacePremise_self] using move
      · intro j unchanged
        simp only [replacePremise, dite_eq_right unchanged]
    have path := ih.lift plug through
    simpa only [plug, replacePremise_original, replacePremise_rebuild before after row siblings] using path
  | @kanWall c count s arity faces ambient form cap sides base fit before after row _ siblings ih =>
    let plug := fun proof => NativeJudgement.kan faces form base (replacePremise before row proof) fit
    have through : ∀ {first next}, CompatibleStep old first next → CompatibleStep old (plug first) (plug next) := by
      intro first next move
      apply CompatibleStep.kanWall faces form base fit row
      · simpa only [replacePremise_self] using move
      · intro j unchanged
        simp only [replacePremise, dite_eq_right unchanged]
    have path := ih.lift plug through
    simpa only [plug, replacePremise_original, replacePremise_rebuild before after row siblings] using path

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)
open NativeJudgement (CompatibleStep innermostCutRoots)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}

private theorem Step.predecessor_fibre {first next : NativeCutProof s} (step : Step first next) :
    ∃ source : NativeJudgement true s next.member,
      first = ⟨next.type, next.member, source⟩ ∧ NativeJudgement.InnermostCut source next.proof := by
  cases step with
  | atProof move => exact ⟨_, rfl, move⟩

private theorem replay_root_span {A : Small c} {a : Section A} {first next : NativeJudgement true s a}
    (move : pathSpecializationReplayPackedRoots.align.moves first next) :
    NativeJudgement.ProofSpan (innermostCutRoots.union computedPathRoots) first next := by
  change PathSpecializationReplay ⟨A, a, first⟩ ⟨A, a, next⟩ at move
  obtain ⟨source, beta, structural, compute, finish⟩ := move.witnessed
  obtain ⟨ancestor, rfl, firstEdge⟩ := structural.predecessor_fibre
  have before : ReductionPath ContextualPathComputation ⟨A, a, ancestor⟩ ⟨A, a, first⟩ :=
    .single (.inl (.atProof firstEdge))
  have after : ReductionPath ContextualPathComputation ⟨A, a, ancestor⟩ ⟨A, a, next⟩ :=
    .more (.inr compute) (finish.lift id (fun edge => .single (.inl edge)))
  exact ⟨ancestor, contextualComputation_path_atProof_iff.mp before, contextualComputation_path_atProof_iff.mp after⟩

/-- An oriented specialization replay at any native premise has an
actual predecessor in the original reduction. Even at a declared
endpoint or an ordered Kan wall its two expansions keep every sibling
and the original boundary proof. -/
theorem specializationReplay_contextual_span {first next : NativeCutProof s}
    (move : Compatible pathSpecializationReplayPackedRoots.align first next) :
    ∃ ancestor, ReductionPath ContextualPathComputation ancestor first ∧
      ReductionPath ContextualPathComputation ancestor next := by
  cases move with
  | atProof step =>
    obtain ⟨ancestor, left, right⟩ := NativeJudgement.compatibleStep_span replay_root_span step
    exact ⟨⟨_, _, ancestor⟩, contextualComputation_path_atProof_iff.mpr left,
      contextualComputation_path_atProof_iff.mpr right⟩

/-- Symmetric native conversion uses finite paths of actual directed
steps with either orientation, at the indicated telescope. -/
abbrev SymmetricConversion (step : NativeCutProof s → NativeCutProof s → Prop)
    (first next : NativeCutProof s) : Prop :=
  ReductionPath (fun left right => step left right ∨ step right left) first next

theorem SymmetricConversion.reverse {step : NativeCutProof s → NativeCutProof s → Prop}
    {first next : NativeCutProof s} (path : SymmetricConversion step first next) :
    SymmetricConversion step next first := by
  induction path with
  | refl => exact .refl _
  | more edge _ remaining =>
    exact remaining.trans (.single (edge.elim Or.inr Or.inl))

theorem SymmetricConversion.of_path {step : NativeCutProof s → NativeCutProof s → Prop}
    {first next : NativeCutProof s} (path : ReductionPath step first next) :
    SymmetricConversion step first next :=
  path.lift id (fun edge => .single (.inl edge))

private theorem replay_extension_forward {core : NativeJudgement.RootRelation}
    {first next : NativeCutProof s} (step : ContextualComputation core first next) :
    ContextualComputation (core.union pathSpecializationReplayPackedRoots.align) first next :=
  step.imp id (fun compute => compute.weakenRoots
    (larger := core.union pathSpecializationReplayPackedRoots.align) (fun root => Or.inl root))

private theorem replay_extension_conversion {core : NativeJudgement.RootRelation}
    (retainsPath : computedPathRoots.Subset core) {first next : NativeCutProof s}
    (step : ContextualComputation (core.union pathSpecializationReplayPackedRoots.align) first next) :
    SymmetricConversion (ContextualComputation core) first next := by
  rcases step with cut | compute
  · exact .single (.inl (.inl cut))
  cases compute with
  | atProof moved =>
    rcases moved.splitUnion with original | replay
    · exact .single (.inl (.inr (.atProof original)))
    · obtain ⟨ancestor, left, right⟩ := specializationReplay_contextual_span (.atProof replay)
      have includeOld {before after : NativeCutProof s} (edge : ContextualPathComputation before after) :
          ReductionPath (ContextualComputation core) before after :=
        .single (edge.imp id (fun beta => beta.weakenRoots retainsPath))
      exact ((SymmetricConversion.of_path (left.lift id includeOld)).reverse).trans
        (SymmetricConversion.of_path (right.lift id includeOld))

/-- Adding the specialization replay in every native proof position
preserves and reflects the finite symmetric conversion of every base
calculus containing the actual computed Path root and structural cuts. -/
theorem pathSpecializationReplay_conservative {core : NativeJudgement.RootRelation}
    (retainsPath : computedPathRoots.Subset core) {first next : NativeCutProof s} :
    SymmetricConversion (ContextualComputation (core.union pathSpecializationReplayPackedRoots.align)) first next ↔
      SymmetricConversion (ContextualComputation core) first next := by
  constructor
  · intro path
    exact path.lift id (fun edge => edge.elim (replay_extension_conversion retainsPath)
      (fun reversed => (replay_extension_conversion retainsPath reversed).reverse))
  · intro path
    exact path.lift id (fun edge => .single (edge.imp replay_extension_forward replay_extension_forward))

theorem repairedPathConversion_iff {first next : NativeCutProof s} :
    SymmetricConversion RepairedPathComputation first next ↔
      SymmetricConversion ContextualPathComputation first next :=
  pathSpecializationReplay_conservative (core := computedPathRoots) (fun step => step)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof
