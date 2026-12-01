import CubicalNativeIntroductionRetagTransport

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation UnitalPullStep)
open LexicalRussell.Direct.CutSource (wallWeight)
open LexicalRussell.Direct.CutSource.NativeCutProof (SuppliedUnitalStep suppliedUnitalRoots)

/-- The total size of the exact conversion goals produced by structural
specialization, computed directly from the original selected annotations. -/
def specializedGoalWeight : {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} →
    {A : Small c} → {a : Section A} → NativeJudgement mode s a → Nat
  | _, _, _, _, _, .supplied .. | _, _, _, _, _, .variable .. => 0
  | _, _, _, _, _, .lambda form child => child.specializedGoalWeight + (form.size + child.formation.size + 2)
  | _, _, _, _, _, .apply form fn arg => fn.specializedGoalWeight + arg.specializedGoalWeight +
      (arg.formation.size + form.size + 3) + (form.size + 2)
  | _, _, _, _, _, .pair form one two => one.specializedGoalWeight + two.specializedGoalWeight +
      (form.size + 2) + (one.formation.size + form.size + 2)
  | _, _, _, _, _, .first form child => child.specializedGoalWeight + (form.size + 4) + (form.size + 1)
  | _, _, _, _, _, .second form child => child.specializedGoalWeight + (form.size + 4) + (form.size + 2)
  | _, _, _, _, _, .convert form _ child => child.specializedGoalWeight + (form.size + 1)
  | _, _, _, _, _, .substitute _ _ child => child.specializedGoalWeight + (child.formation.size + 2)
  | _, _, _, _, _, .path child => child.specializedGoalWeight + (child.formation.size + 2)
  | _, _, _, _, _, .pathAt ends body _ =>
      (ends false).specializedGoalWeight + (ends true).specializedGoalWeight + body.specializedGoalWeight +
      3 * (body.formation.size + 2)
  | _, _, _, _, _, .pathApply form _ child _ => child.specializedGoalWeight + 2 * (form.size + 2)
  | _, _, _, _, _, .kan (arity := arity) _ form cap walls _ =>
      cap.specializedGoalWeight + wallWeight (fun i => (walls i).specializedGoalWeight) +
      (arity + 2) * (form.size + 2)
  | _, _, _, _, _, .glue formed base part _ => base.specializedGoalWeight + part.specializedGoalWeight + (formed.tree.size + 1)
  | _, _, _, _, _, .unglue formed child => child.specializedGoalWeight + (formed.tree.size + 2) + (formed.base.size + 1)
  | _, _, _, _, _, .russell _ code child => code.specializedGoalWeight + child.specializedGoalWeight + 3

private theorem cast_annotation {c : Presheaf.{0}} {s : Telescope c n} {A : Small c}
    {a b : Section A} (same : a = b) (proof : NativeJudgement false s a) (coordinate : IdentityAnnotationCount) :
    (same ▸ proof : NativeJudgement false s b).allowCuts.identityAnnotationCount coordinate =
      proof.allowCuts.identityAnnotationCount coordinate := by
  cases same
  rfl

private theorem atLine_annotation {c lineContext : Presheaf.{0}} {s : Telescope c n} {A : Small lineContext}
    {first next : PathLine c A.family.projection} (same : first = next)
    {value : Section (first.fibrant A.kan)} (proof : NativeJudgement false s value) (coordinate : IdentityAnnotationCount) :
    (atLine same proof).allowCuts.identityAnnotationCount coordinate = proof.allowCuts.identityAnnotationCount coordinate := by
  cases same
  rfl

private theorem wallWeight_addConstant {arity : Nat} (weights : Fin arity → Nat) (size : Nat) :
    wallWeight (fun i => weights i + size) = wallWeight weights + arity * size := by
  induction arity with
  | zero => simp only [wallWeight, Nat.zero_mul, Nat.add_zero]
  | succ arity ih => simp only [wallWeight, ih, Nat.succ_mul]; omega

/-- The weight is independent of the map and target, although every
premise, including each ordered Kan wall, uses its own typed pullback. -/
theorem eliminateAlong_conversionGoals {c new : Presheaf.{0}} {s : Telescope c n}
    {A : Small c} {a : Section A} (proof : NativeJudgement mode s a)
    (target : Telescope new m) (change : Map new c) :
    (proof.eliminateAlong target change).allowCuts.identityAnnotationCount .conversionGoals = proof.specializedGoalWeight := by
  induction proof generalizing new m with
  | kan faces form cap walls valid capIH wallIH =>
    simp only [eliminateAlong, pullKan, reassembleKan, finish, cast_annotation, allowCuts, identityAnnotationCount,
      localizeProof, specializedGoalWeight, Derivation.size]
    have pointwise : (fun i =>
        ((walls i).eliminateAlong (pulledKanWallScope faces target change i) (kanWallChange faces change i))
          |>.allowCuts.identityAnnotationCount .conversionGoals) = fun i => (walls i).specializedGoalWeight := by
      funext i
      exact wallIH i (pulledKanWallScope faces target change i) (kanWallChange faces change i)
    have withLocal : (fun i =>
        ((walls i).eliminateAlong (pulledKanWallScope faces target change i) (kanWallChange faces change i)).allowCuts.identityAnnotationCount
          .conversionGoals + (form.size + 1 + 1)) = fun i => (walls i).specializedGoalWeight + (form.size + 1 + 1) := by
      funext i
      exact congrFun (congrArg (fun values => fun j => values j + (form.size + 1 + 1)) pointwise) i
    erw [withLocal, capIH target change]
    rw [wallWeight_addConstant, Nat.add_mul]
    simp only [Nat.add_assoc form.size 1 1]
    omega
  | glue formed base part fits baseIH partIH =>
    simp only [eliminateAlong, pullGlue, finish, cast_annotation, allowCuts, identityAnnotationCount, specializedGoalWeight, Derivation.size]
    erw [baseIH target change, partIH (.face target (formed.input.face.pull change)) (formed.input.face.contextMap change)]
  | path body ih =>
    simp only [eliminateAlong, pullPath, finish, cast_annotation, allowCuts, identityAnnotationCount, specializedGoalWeight,
      DependentPaths.formPath, Derivation.size]
    erw [atLine_annotation]
    simp only [allowCuts, identityAnnotationCount, ih]
  | pathAt endpoints body fits endpointIH bodyIH =>
    simp only [eliminateAlong, pullPathAt, finish, cast_annotation, allowCuts, identityAnnotationCount, specializedGoalWeight,
      DependentPaths.formPath, Derivation.size]
    erw [atLine_annotation]
    simp only [allowCuts, identityAnnotationCount, recoverPremise, localizeProof,
      endpointIH, bodyIH, Derivation.size]
    omega
  | unglue formed child ih =>
    simp only [eliminateAlong, pullUnglue, finish]
    erw [cast_annotation]
    simp only [allowCuts, identityAnnotationCount, localizeProof, specializedGoalWeight, Derivation.size]
    erw [ih target change]
    have size : (pullGlueFormation formed change).tree.size = formed.tree.size + 2 := by
      simp only [pullGlueFormation, DependentGlue.Formation.tree, Derivation.size]
      omega
    rw [size]
  | _ =>
    simp_all only [eliminateAlong, specializedGoalWeight, finish, cast_annotation, localizeProof, pullPathApply, pullRussell,
      allowCuts, identityAnnotationCount, Derivation.size, DependentRussell.selectedFormation, DependentRussell.form]
    all_goals omega

private theorem wallWeight_mono {arity : Nat} {first next : Fin arity → Nat} (monotone : ∀ i, next i ≤ first i) :
    wallWeight next ≤ wallWeight first := by
  induction arity with
  | zero => exact Nat.le_refl _
  | succ arity ih =>
    simp only [wallWeight]
    exact Nat.add_le_add (monotone 0) (ih (fun i => monotone i.succ))

/-- A supplied retag never increases the selected formation size or
the conversion-goal total generated by structural specialization.
Proof positions include both declared endpoints and all ordered walls. -/
theorem CompatibleStep.suppliedRetag_specializedGoalWeight {c : Presheaf.{0}} {s : Telescope c n}
    {A : Small c} {a : Section A} {first next : NativeJudgement true s a}
    (move : CompatibleStep suppliedUnitalRoots.align first next) :
    next.formation.size ≤ first.formation.size ∧ next.specializedGoalWeight ≤ first.specializedGoalWeight := by
  induction move with
  | root edge =>
    have actual : SuppliedUnitalStep _ _ := edge
    cases actual with
    | retag _ unital => exact ⟨Nat.le_of_lt unital.decreases, Nat.le_refl _⟩
  | pathEndpoint body fit side move others ih =>
    cases side
    · simp only [formation, specializedGoalWeight, others true (by decide)]
      exact ⟨Nat.le_refl _, by omega⟩
    · simp only [formation, specializedGoalWeight, others false (by decide)]
      exact ⟨Nat.le_refl _, by omega⟩
  | kanWall faces form base fit row move others ih =>
    constructor
    · exact Nat.le_refl _
    · simp only [specializedGoalWeight]
      apply Nat.add_le_add_right
      apply Nat.add_le_add_left
      apply wallWeight_mono
      intro i
      by_cases focused : i = row
      · subst i
        exact ih.2
      · rw [others i focused]
        exact Nat.le_refl _
  | _ =>
    simp only [formation, specializedGoalWeight, DependentPaths.formPath, Derivation.size]
    all_goals obtain ⟨formationLe, goalsLe⟩ := by assumption
    all_goals constructor <;> omega

/-- The old strict conversion-goal condition already fails for a
fixed explicit conversion of a supplied judgement. -/
theorem suppliedRetag_underConvert_goal_weight_tie {c new : Presheaf.{0}} {s : Telescope c n}
    {A B : Small c} {a : Section A} {first next : Derivation c A}
    (_tag : UnitalPullStep first next) (goal : Derivation c B) (iso : FibrantIso A B)
    (target : Telescope new m) (change : Map new c) :
    (eliminateAlong (NativeJudgement.convert goal iso (.supplied first a) : NativeJudgement false s (DependentPiSigma.convert iso a))
      target change).allowCuts.identityAnnotationCount .conversionGoals =
    (eliminateAlong (NativeJudgement.convert goal iso (.supplied next a) : NativeJudgement false s (DependentPiSigma.convert iso a))
      target change).allowCuts.identityAnnotationCount .conversionGoals := by
  rw [eliminateAlong_conversionGoals, eliminateAlong_conversionGoals]
  simp only [specializedGoalWeight]

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement
