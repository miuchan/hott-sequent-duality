import CubicalNativeLambdaUnitCoherence
import CubicalNativeBoundarySpecializationReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open NativeJudgement (CompatibleStep Rule RuleTree)
open SimpleFunctions (ReductionPath ReductionJoin)

variable {c : Presheaf.{0}} {s : Telescope c n}

private inductive Shape where
  | leaf | intro | pulled | localized | blocked

/-- A localized Glue operand retains the two formation changes generated
by specialization. Identity erasure may remove outer conversions, or
conversions within the supplied leaves, without exposing an introduction. -/
private def Shield : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {A : Small context} → {a : Section A} → NativeJudgement true scope a → Shape → Prop
  | _, _, _, _, _, .supplied _ _, shape => shape = .leaf
  | _, _, _, _, _, .glue _ left right _, shape => shape = .intro ∧ Shield left .leaf ∧ Shield right .leaf
  | _, _, _, _, _, .unglue _ child, shape => shape = .blocked ∧ Shield child .localized
  | _, _, _, _, _, .convert _ _ child, .leaf => Shield child .leaf
  | _, _, _, _, _, .convert _ _ _, .intro => False
  | _, _, _, _, _, .convert goal _ child, .pulled => goal.rootIsPull = true ∧ Shield child .intro
  | _, _, _, _, _, .convert goal _ child, .localized => goal.rootIsPull = false ∧ Shield child .pulled
  | _, _, _, _, _, .convert _ _ child, .blocked => Shield child .blocked
  | _, _, _, _, _, _, _ => False

private def headRule : RuleTree → Rule
  | .node head _ => head

private def shapeRule : Shape → Rule
  | .leaf => .leaf
  | .intro | .pulled | .localized => .glue
  | .blocked => .unglue

private theorem Shield.head {A : Small c} {a : Section A} {proof : NativeJudgement true s a} {shape : Shape}
    (shield : Shield proof shape) : headRule proof.tree = shapeRule shape := by
  induction proof generalizing shape with
  | supplied => cases (show shape = .leaf from shield); rfl
  | glue => cases shield.1; rfl
  | unglue => cases shield.1; rfl
  | convert form _ _ ih =>
    cases shape with
    | leaf => exact ih shield
    | intro => exact shield.elim
    | pulled => exact ih (shape := .intro) shield.2
    | localized => exact ih (shape := .pulled) shield.2
    | blocked => exact ih shield
  | _ => exact shield.elim

private theorem Shield.noCuts {A : Small c} {a : Section A} {proof : NativeJudgement true s a} {shape : Shape}
    (shield : Shield proof shape) : proof.explicitCuts = 0 := by
  induction proof generalizing shape with
  | supplied => rfl
  | glue _ _ _ _ ihLeft ihRight => simp only [NativeJudgement.explicitCuts, ihLeft shield.2.1, ihRight shield.2.2, Nat.add_zero]
  | unglue _ _ ih => exact ih shield.2
  | convert form _ _ ih =>
    cases shape with
    | leaf => exact ih shield
    | intro => exact shield.elim
    | pulled => exact ih shield.2
    | localized => exact ih shield.2
    | blocked => exact ih shield
  | _ => exact shield.elim

private theorem Shield.intro_notPull {A : Small c} {a : Section A} {proof : NativeJudgement true s a}
    (shield : Shield proof .intro) : proof.formation.rootIsPull = false := by
  cases proof with
  | supplied => cases (show Shape.intro = .leaf from shield)
  | glue => rfl
  | unglue => cases (show Shape.intro = .blocked from shield.1)
  | _ => exact shield.elim

private theorem Shield.pulled_isPull {A : Small c} {a : Section A} {proof : NativeJudgement true s a}
    (shield : Shield proof .pulled) : proof.formation.rootIsPull = true := by
  cases proof with
  | supplied => cases (show Shape.pulled = .leaf from shield)
  | glue => cases (show Shape.pulled = .intro from shield.1)
  | unglue => cases (show Shape.pulled = .blocked from shield.1)
  | convert => exact shield.1
  | _ => exact shield.elim

private def RespectsShield (roots : NativeJudgement.RootRelation) : Prop :=
  ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
    {first next : NativeJudgement true s a}, roots.moves first next → ∀ {shape}, Shield first shape → Shield next shape

private theorem Shield.contextual {roots : NativeJudgement.RootRelation} (root : RespectsShield roots)
    {A : Small c} {a : Section A} {first next : NativeJudgement true s a}
    (step : CompatibleStep roots first next) {shape : Shape} (shield : Shield first shape) : Shield next shape := by
  induction step generalizing shape with
  | root edge => exact root edge shield
  | glueBase _ _ _ _ ih => exact ⟨shield.1, ih shield.2.1, shield.2.2⟩
  | gluePart _ _ _ _ ih => exact ⟨shield.1, shield.2.1, ih shield.2.2⟩
  | unglue _ _ ih => exact ⟨shield.1, ih shield.2⟩
  | convert _ _ _ ih =>
    cases shape with
    | leaf => exact ih shield
    | intro => exact shield.elim
    | pulled => exact ⟨shield.1, ih shield.2⟩
    | localized => exact ⟨shield.1, ih shield.2⟩
    | blocked => exact ih shield
  | _ => exact shield.elim

private def isShieldHead : Rule → Bool
  | .leaf | .glue | .unglue => true
  | _ => false

private theorem no_other_head {A : Small c} {a : Section A} {proof : NativeJudgement true s a} {shape : Shape}
    (shield : Shield proof shape) {rule : Rule} (isHead : headRule proof.tree = rule)
    (outside : isShieldHead rule = false) : False := by
  have inside : isShieldHead (shapeRule shape) = true := by cases shape <;> rfl
  have equal := congrArg isShieldHead (isHead.symm.trans shield.head)
  exact Bool.noConfusion (outside.symm.trans (equal.trans inside))

private theorem shield_no_ordinary {first next : NativeCutProof s} {shape : Shape}
    (shield : Shield first.proof shape) (move : OrdinaryBeta first next) : False := by
  cases move
  case lambda => exact no_other_head shield (rule := .apply) rfl rfl
  case first => exact no_other_head shield (rule := .first) rfl rfl
  case second => exact no_other_head shield (rule := .second) rfl rfl

private theorem shield_no_computed {first next : NativeCutProof s} {shape : Shape}
    (shield : Shield first.proof shape) (move : ComputedPathBeta first next) : False := by
  cases move
  exact no_other_head shield (rule := .pathApply) rfl rfl

private theorem shield_no_declared {first next : NativeCutProof s} {shape : Shape}
    (shield : Shield first.proof shape) (move : DeclaredPathRoot first next) : False := by
  cases move <;> exact no_other_head shield (rule := .pathApply) rfl rfl

private theorem shield_no_glue {first next : NativeCutProof s} {shape : Shape}
    (shield : Shield first.proof shape) (move : GlueBeta first next) : False := by
  cases move
  case checked => cases (show Shape.localized = .intro from shield.2.1)
  case identity => cases (show Shape.localized = .intro from shield.2.1)

private theorem shield_no_kan {first next : NativeCutProof s} {shape : Shape}
    (shield : Shield first.proof shape) (move : KanFullBeta first next) : False := by
  cases move
  exact no_other_head shield (rule := .kan) rfl rfl

private theorem shield_no_pathSpecialization {first next : NativeCutProof s} {shape : Shape}
    (shield : Shield first.proof shape) (move : PathSpecializationReplay first next) : False := by
  cases move with
  | @afterCut old oldCount original change outer ambient value body position inner =>
    have isHead : headRule ((computedPathRedex body position).structuralSpecialization s change).proof.tree = .pathApply := by
      rw [structuralSpecialization_tree]
      rfl
    exact no_other_head shield isHead rfl

private theorem shield_no_ordinarySpecialization {first next : NativeCutProof s} {shape : Shape}
    (shield : Shield first.proof shape) (move : OrdinarySpecializationReplay first next) : False := by
  cases move with
  | @afterCut old oldCount source change outer first next beta =>
    have sourceHead := congrArg headRule (structuralSpecialization_tree first s change)
    cases beta
    case lambda => exact no_other_head shield (rule := .apply) sourceHead rfl
    case first => exact no_other_head shield (rule := .first) sourceHead rfl
    case second => exact no_other_head shield (rule := .second) sourceHead rfl

private theorem shield_compute : RespectsShield specializedBoundaryRoots := by
  intro c n s A a first next move shape shield
  rcases move with ((((ordinary | declared) | (glue | kan)) | path) | specialized)
  · rcases ordinary with computed | beta
    · exact (shield_no_computed shield computed).elim
    · exact (shield_no_ordinary shield beta).elim
  · exact (shield_no_declared shield declared).elim
  · exact (shield_no_glue shield glue).elim
  · exact (shield_no_kan shield kan).elim
  · exact (shield_no_pathSpecialization shield path).elim
  · exact (shield_no_ordinarySpecialization shield specialized).elim

private theorem shield_identity : RespectsShield identityRoots := by
  intro c n s A a first next step shape shield
  cases step
  cases shape with
  | leaf => exact shield
  | intro => exact shield.elim
  | pulled =>
    have falseMark := shield.2.intro_notPull
    exact Bool.noConfusion (falseMark.symm.trans shield.1)
  | localized =>
    have trueMark := shield.2.pulled_isPull
    exact Bool.noConfusion (trueMark.symm.trans shield.1)
  | blocked => exact shield

private theorem shield_retag : RespectsShield suppliedUnitalRoots.align := by
  intro c n s A a first next step shape shield
  have actual : SuppliedUnitalStep _ _ := step
  cases actual
  exact shield

private theorem shield_lambda : RespectsShield lambdaUnitRoots.align := by
  intro c n s A a first next step shape shield
  have actual : LambdaUnitCoherence _ _ := step
  have same := actual.rank.1
  cases actual
  exact (no_other_head shield (rule := .lambda) (congrArg headRule same) rfl).elim

private theorem Shield.preserved {first next : NativeCutProof s} {shape : Shape}
    (move : NativeWithLambdaUnitCuts first next) (shield : Shield first.proof shape) : Shield next.proof shape := by
  rcases move with (((structural | logicalOrFusion) | unit) | retag) | lambda
  · cases structural with
    | atProof step => exact (((NativeJudgement.InnermostCut.terminal_iff _).mpr shield.noCuts) _ step).elim
  · cases logicalOrFusion with
    | atProof step =>
      rcases step.splitUnion with logical | fusion
      · rcases logical.splitUnion with compute | identity
        · exact shield.contextual shield_compute compute
        · exact shield.contextual shield_identity identity
      · have decreases := fusion.preservesTree_decreasesCuts (fun edge => by
          have actual : LiteralNativeCutFusion _ _ := edge
          exact ⟨actual.rank.1, Nat.lt_of_succ_le (Nat.le_of_eq actual.rank.2)⟩)
        exact ((Nat.not_lt_of_ge (Nat.zero_le _)) (shield.noCuts ▸ decreases.2)).elim
  · cases unit with
    | atProof step =>
      have decreases := step.preservesTree_decreasesCuts (fun edge => by
        have actual : LiteralNativeUnitalCut _ _ := edge
        exact ⟨actual.rank.1, Nat.lt_of_succ_le (Nat.le_of_eq actual.rank.2)⟩)
      exact ((Nat.not_lt_of_ge (Nat.zero_le _)) (shield.noCuts ▸ decreases.2)).elim
  · cases retag with
    | atProof move => exact shield.contextual shield_retag move
  · cases lambda with
    | atProof move => exact shield.contextual shield_lambda move

private theorem Shield.along {first next : NativeCutProof s} {shape : Shape}
    (path : ReductionPath NativeWithLambdaUnitCuts first next) (shield : Shield first.proof shape) : Shield next.proof shape := by
  induction path with
  | refl => exact shield
  | more move _ ih => exact ih (shield.preserved move)

private theorem cast_shield {A : Small c} {a b : Section A} (same : a = b)
    (proof : NativeJudgement false s a) {shape : Shape} (shield : Shield proof.allowCuts shape) :
    Shield (same ▸ proof : NativeJudgement false s b).allowCuts shape := by
  cases same
  exact shield

private theorem include_specialized {first next : NativeCutProof s}
    (step : ContextualComputation specializedBoundaryRoots first next) : NativeWithLambdaUnitCuts first next := by
  refine .inl (.inl (.inl (step.imp id ?_)))
  intro move
  exact move.weakenRoots (larger := nativeFusionRoots) (fun edge => .inl (.inl edge))

private theorem glue_in_specialized : gluePackedRoots.align.Subset specializedBoundaryRoots :=
  fun move => .inl (.inl (.inr (.inl move)))

private theorem boundaryHead_in_specialized : boundaryHeadPackedRoots.align.Subset specializedBoundaryRoots := by
  intro c n s A a first next edge
  rcases edge with glue | kan
  · exact glue_in_specialized glue
  · exact .inl (.inl (.inr (.inr kan)))

/-- Enlarge the original native schedule by its witnessed Glue and full-wall Kan residuals. -/
abbrev NativeWithBoundarySpecialization (first next : NativeCutProof s) : Prop :=
  NativeWithLambdaUnitCuts first next ∨ Compatible boundaryHeadSpecializationPackedRoots.align first next

theorem nativeWithBoundarySpecialization_preserves_unital {first next : NativeCutProof s}
    (step : NativeWithBoundarySpecialization first next) : first.inferredMember.unital = next.inferredMember.unital := by
  rcases step with old | replay
  · exact nativeWithLambdaUnitCuts_preserves_unital old
  · exact congrArg InferredMember.unital (replay.preserves_inferredMember boundaryHeadSpecialization_preservesFormation)

theorem nativeWithBoundarySpecialization_rank_lt {first next : NativeCutProof s}
    (step : NativeWithBoundarySpecialization first next) :
    EndpointSkeletonOrder next.endpointSkeletonRank first.endpointSkeletonRank := by
  rcases step with old | replay
  · exact nativeWithLambdaUnitCuts_rank_lt old
  · exact .left _ _ (.left _ _ (.left _ _ (replay.decreases_tree boundaryHeadSpecialization_decreasesTree)))

theorem nativeWithBoundarySpecialization_stronglyNormalizing :
    WellFounded (fun next first : NativeCutProof s => NativeWithBoundarySpecialization first next) :=
  Subrelation.wf (fun step => nativeWithBoundarySpecialization_rank_lt step) (InvImage.wf endpointSkeletonRank
    (Prod.lex (Prod.lex (Prod.lex Nat.lt_wfRel Nat.lt_wfRel) Nat.lt_wfRel) Nat.lt_wfRel).wf)

private theorem boundarySpecialization_expands {first next : NativeCutProof s}
    (step : NativeWithBoundarySpecialization first next) : SymmetricConversion NativeWithLambdaUnitCuts first next := by
  rcases step with old | replay
  · exact .single (.inl old)
  · have span {siteContext : Presheaf.{0}} {n : Nat} {site : Telescope siteContext n}
        {left right : NativeCutProof site} (move : boundaryHeadSpecializationPackedRoots.moves left right) :
        ∃ common, ReductionPath (ContextualComputation specializedBoundaryRoots) common left ∧
          ReductionPath (ContextualComputation specializedBoundaryRoots) common right := by
      obtain ⟨source, branch, toLeft, computes, toRight⟩ := PrincipalSpecializationReplay.witnessed
        boundaryHeadPackedRoots_preservesJudgement boundaryHeadPackedRoots_cutFree move
      exact ⟨source, .single (.inl toLeft), .more (.inr (computes.weakenRoots boundaryHead_in_specialized))
        (toRight.lift id (fun move => .single (.inl move)))⟩
    obtain ⟨_, left, right⟩ := boundaryHeadSpecializationPackedRoots.lift_root_span
      specializedBoundaryRoots_preservesFormation span replay
    exact (SymmetricConversion.of_path (left.lift id (fun edge => .single (include_specialized edge)))).reverse.trans
      (SymmetricConversion.of_path (right.lift id (fun edge => .single (include_specialized edge))))

/-- The contextual boundary residuals preserve exactly the old finite native conversion. -/
theorem nativeWithBoundarySpecialization_conversion_iff {first next : NativeCutProof s} :
    SymmetricConversion NativeWithBoundarySpecialization first next ↔ SymmetricConversion NativeWithLambdaUnitCuts first next := by
  constructor
  · intro paired
    exact paired.lift id (fun edge => edge.elim boundarySpecialization_expands
      (fun reverse => (boundarySpecialization_expands reverse).reverse))
  · intro paired
    exact paired.lift id (fun edge => .single (edge.imp Or.inl Or.inl))

/-- Both admitted boundary-principal roots join their structural-first schedule
in the revised relation, at the literal specialization of their principal target. -/
theorem nativeBoundary_structural_principal_joins {new : Presheaf.{0}} (target : Telescope new m)
    {change : Map new c} (outer : MixedSubstitution.Code new s change)
    {first next : NativeCutProof s} (beta : GlueBeta first next ∨ KanFullBeta first next) :
    ReductionJoin NativeWithBoundarySpecialization (first.structuralSpecialization target change)
      (next.underSubstitution target outer) := by
  have residual : PrincipalSpecializationReplay boundaryHeadPackedRoots
      (first.structuralSpecialization target change) (next.structuralSpecialization target change) := .afterCut outer beta
  have repair := boundaryHeadSpecializationPackedRoots.compatible residual
    (residual.preserves_inferredMember boundaryHeadPackedRoots_preservesJudgement)
  exact ⟨_, .single (.inr repair), (next.structuralSpecialization_reaches target outer).lift id
    (fun step => .single (.inl (include_specialized (.inl step))))⟩

section Specialization

variable {new : Presheaf.{0}} (target : Telescope new m) (change : Map new c)
  (formed : DependentGlue.Formation c) {whole : Section formed.input.base} {side : Section formed.input.part}
  (fit : DependentGlue.Compatible formed.input whole side)

private theorem pullGlue_shield
    (base : NativeJudgement false target (whole.pull change))
    (part : NativeJudgement false (.face target (formed.input.face.pull change))
      (side.pull (formed.input.face.contextMap change)))
    (baseLeaf : Shield base.allowCuts .leaf) (partLeaf : Shield part.allowCuts .leaf) :
    Shield (NativeJudgement.pullGlue formed fit target change base part).allowCuts .pulled := by
  unfold NativeJudgement.pullGlue NativeJudgement.finish
  apply cast_shield
  exact ⟨rfl, rfl, baseLeaf, partLeaf⟩

private theorem structural_glue_shield :
    Shield (structuralSpecialization
      (glueRedex (scope := s) formed (.supplied formed.base whole) (.supplied formed.part side) fit) target change).proof .blocked := by
  let redex : NativeJudgement false s (DependentGlue.unglue formed.input
      (DependentGlue.introduce formed.input formed.extension whole side fit)) :=
    .unglue formed (.glue formed (.supplied formed.base whole) (.supplied formed.part side) fit)
  change Shield (redex.allowCuts.normalizeCuts.eliminateAlong target change).allowCuts .blocked
  rw [NativeJudgement.normalizeCuts_allowCuts]
  simp only [redex, NativeJudgement.eliminateAlong]
  unfold NativeJudgement.pullUnglue NativeJudgement.finish
  apply cast_shield
  refine ⟨rfl, rfl, ?_⟩
  exact pullGlue_shield target change formed fit _ _ rfl rfl

private theorem structural_supplied_shield {A : Small c} (form : Derivation c A) (value : Section A) :
    Shield (structuralSpecialization (⟨_, value, .supplied form value⟩ : NativeCutProof s) target change).proof .leaf := rfl

/-- Reducing under a mixed cut before structural specialization gives
an exact pulled base. Specializing first preserves the exact inferred
judgment while placing two formation-changing comparisons between
Unglue and Glue. The existing compatible computations, including
supplied retag and lambda coherence, cannot expose the blocked redex. -/
theorem nativeGlue_structural_principal_nonjoinable (outer : MixedSubstitution.Code new s change) :
    let redex := glueRedex (scope := s) formed (.supplied formed.base whole) (.supplied formed.part side) fit
    let base : NativeCutProof s := ⟨_, whole, .supplied formed.base whole⟩
    let source := redex.underSubstitution target outer
    let structural := redex.structuralSpecialization target change
    let principal := base.structuralSpecialization target change
    ReductionPath NativeWithLambdaUnitCuts source structural ∧
      ReductionPath NativeWithLambdaUnitCuts source principal ∧
      structural.inferredMember = principal.inferredMember ∧
      ¬ ReductionJoin NativeWithLambdaUnitCuts structural principal := by
  intro redex base source structural principal
  have beta : GlueBeta redex base := .checked formed (.supplied formed.base whole) (.supplied formed.part side) fit rfl
  have lifted : Compatible specializedBoundaryRoots source (base.underSubstitution target outer) :=
    ((gluePackedRoots.compatible beta beta.preserves_inferredMember).weakenRoots
      glue_in_specialized).underSubstitution target outer
  have computation : NativeWithLambdaUnitCuts source (base.underSubstitution target outer) :=
    include_specialized (.inr lifted)
  have structuralPath {before after : NativeCutProof target} (path : ReductionPath Step before after) :
      ReductionPath NativeWithLambdaUnitCuts before after :=
    path.lift id (fun step => .single (include_specialized (.inl step)))
  refine ⟨structuralPath (redex.structuralSpecialization_reaches target outer),
    .more computation (structuralPath (base.structuralSpecialization_reaches target outer)), ?_, ?_⟩
  · dsimp only [structural, principal]
    rw [structuralSpecialization_inferred, structuralSpecialization_inferred]
    exact congrArg (fun key : InferredMember c => key.onPullback change) beta.preserves_inferredMember
  · rintro ⟨common, leftPath, rightPath⟩
    have blocked := (structural_glue_shield (s := s) target change formed fit).along leftPath
    have leaf := (structural_supplied_shield (s := s) target change formed.base whole).along rightPath
    cases (blocked.head.symm.trans leaf.head : Rule.unglue = Rule.leaf)

end Specialization

/-- A full identity Glue of a natural number supplies a closed instance of the obstruction. -/
theorem nativeWithLambdaUnitCuts_glue_not_confluent :
    ∃ source first next : NativeCutProof (Telescope.empty PresheafNat.terminal),
      ReductionPath NativeWithLambdaUnitCuts source first ∧ ReductionPath NativeWithLambdaUnitCuts source next ∧
        first.inferredMember = next.inferredMember ∧ ¬ ReductionJoin NativeWithLambdaUnitCuts first next := by
  let site := Telescope.empty PresheafNat.terminal
  let formed := DependentGlue.FullIdentity.formation PresheafNat.fibrantNat (.given PresheafNat.fibrantNat)
  let value : Section PresheafNat.fibrantNat :=
    ⟨⟨fun point => ⟨point, (0 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  have fit : DependentGlue.Compatible formed.input value (DependentGlue.FullIdentity.part PresheafNat.fibrantNat value) :=
    DependentGlue.FullIdentity.compatible PresheafNat.fibrantNat value
  exact ⟨_, _, _, nativeGlue_structural_principal_nonjoinable site (Map.identityMap _) formed fit (.parameters _)⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof
