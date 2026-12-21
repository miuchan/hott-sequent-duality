import CubicalNativeUnitalCutPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin ReductionPath)

/-- A supplied leaf or a lambda over a supplied leaf, optionally
retaining the conversion to an explicit pull formation. These are
the exact proof shapes of the two identity-cut reducts considered here. -/
inductive UnitIntroShape where
  | leaf | lambda | pulledLambda

def UnitIntro : {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} → {A : Small c} →
    {member : Section A} → (proof : NativeJudgement true s member) → UnitIntroShape → Prop
  | _, _, _, _, _, .supplied _ _, shape => shape = .leaf
  | _, _, _, _, _, .lambda _ body, shape => shape = .lambda ∧ UnitIntro body .leaf
  | _, _, _, _, _, .convert goal _ body, shape =>
    shape = .pulledLambda ∧ goal.rootIsPull = true ∧ UnitIntro body .lambda
  | _, _, _, _, _, _, _ => False

private def introTree : UnitIntroShape → NativeJudgement.RuleTree
  | .leaf => .node .leaf []
  | .lambda | .pulledLambda => .node .lambda [.node .leaf []]

private theorem UnitIntro.tree {c : Presheaf.{0}} {s : Telescope c n} {type : Small c} {member : Section type}
    {proof : NativeJudgement true s member} {shape : UnitIntroShape} (intro : UnitIntro proof shape) :
    proof.tree = introTree shape := by
  induction proof generalizing shape with
  | supplied => obtain rfl : shape = .leaf := intro; rfl
  | lambda _ _ ih =>
    obtain ⟨rfl, child⟩ := intro
    simp only [NativeJudgement.tree, introTree, ih child]
  | convert _ _ _ ih =>
    obtain ⟨rfl, _, child⟩ := intro
    exact ih (shape := .lambda) child
  | _ => exact intro.elim

private theorem UnitIntro.noCuts {c : Presheaf.{0}} {s : Telescope c n} {type : Small c} {member : Section type}
    {proof : NativeJudgement true s member} {shape : UnitIntroShape} (intro : UnitIntro proof shape) :
    proof.explicitCuts = 0 := by
  induction proof generalizing shape with
  | supplied => rfl
  | lambda _ _ ih => exact ih intro.2
  | convert _ _ _ ih => exact ih intro.2.2
  | _ => exact intro.elim

private theorem UnitIntro.formation_notPull {c : Presheaf.{0}} {s : Telescope c n} {type : Small c} {member : Section type}
    {proof : NativeJudgement true s member} (intro : UnitIntro proof .lambda) : proof.formation.rootIsPull = false := by
  cases proof with
  | supplied => cases (show UnitIntroShape.lambda = .leaf from intro)
  | lambda => rfl
  | convert => cases (show UnitIntroShape.lambda = .pulledLambda from intro.1)
  | _ => exact intro.elim

private theorem UnitIntro.noIdentity {c : Presheaf.{0}} {s : Telescope c n} {type : Small c} {member : Section type}
    {proof : NativeJudgement true s member} {shape : UnitIntroShape} (intro : UnitIntro proof shape) :
    ¬ hasSameFormationConversion proof := by
  induction proof generalizing shape with
  | supplied => exact id
  | lambda _ _ ih => exact ih intro.2
  | convert goal _ body ih =>
    intro erases
    rcases erases with same | inner
    · have root := congrArg (fun key : ExpectedType _ => key.form.rootIsPull) same
      change goal.rootIsPull = body.formation.rootIsPull at root
      rw [intro.2.1, intro.2.2.formation_notPull] at root
      cases root
    · exact ih intro.2.2 inner
  | _ => exact intro.elim

private theorem UnitIntro.formation_isPull {c : Presheaf.{0}} {s : Telescope c n} {type : Small c} {member : Section type}
    {proof : NativeJudgement true s member} (intro : UnitIntro proof .pulledLambda) : proof.formation.rootIsPull = true := by
  cases proof with
  | supplied => cases (show UnitIntroShape.pulledLambda = .leaf from intro)
  | lambda => cases (show UnitIntroShape.pulledLambda = .lambda from intro.1)
  | convert => exact intro.2.1
  | _ => exact intro.elim

private theorem ordinary_redex_not_introTree {c : Presheaf.{0}} {s : Telescope c n} {first next : NativeCutProof s}
    (move : OrdinaryBeta first next) (shape : UnitIntroShape) : first.proof.tree ≠ introTree shape := by
  cases shape <;> cases move <;> intro impossible <;> cases impossible

private theorem computed_redex_not_introTree {c : Presheaf.{0}} {s : Telescope c n} {first next : NativeCutProof s}
    (move : ComputedPathBeta first next) (shape : UnitIntroShape) : first.proof.tree ≠ introTree shape := by
  cases shape <;> cases move <;> intro impossible <;> cases impossible

private theorem declared_not_introTree {c : Presheaf.{0}} {s : Telescope c n} {first next : NativeCutProof s}
    (move : DeclaredPathRoot first next) (shape : UnitIntroShape) : first.proof.tree ≠ introTree shape := by
  cases shape <;> cases move <;> intro impossible <;> cases impossible

private theorem glue_not_introTree {c : Presheaf.{0}} {s : Telescope c n} {first next : NativeCutProof s}
    (move : GlueBeta first next) (shape : UnitIntroShape) : first.proof.tree ≠ introTree shape := by
  cases shape <;> cases move <;> intro impossible <;> cases impossible

private theorem kan_not_introTree {c : Presheaf.{0}} {s : Telescope c n} {first next : NativeCutProof s}
    (move : KanFullBeta first next) (shape : UnitIntroShape) : first.proof.tree ≠ introTree shape := by
  cases shape <;> cases move <;> intro impossible <;> cases impossible

private theorem pathSpecialization_not_introTree
    {c : Presheaf.{0}} {s : Telescope c n} {first next : NativeCutProof s}
    (move : PathSpecializationReplay first next) (shape : UnitIntroShape) : first.proof.tree ≠ introTree shape := by
  cases move with
  | afterCut outer body position inner =>
    rw [structuralSpecialization_tree]
    exact computed_redex_not_introTree (.contract body position inner) shape

private theorem ordinarySpecialization_not_introTree
    {c : Presheaf.{0}} {s : Telescope c n} {first next : NativeCutProof s}
    (move : OrdinarySpecializationReplay first next) (shape : UnitIntroShape) : first.proof.tree ≠ introTree shape := by
  cases move with
  | afterCut outer beta =>
    rw [structuralSpecialization_tree]
    exact ordinary_redex_not_introTree beta shape

private theorem specialized_not_introTree {c : Presheaf.{0}} {s : Telescope c n} {type : Small c} {member : Section type}
    {first next : NativeJudgement true s member} (move : specializedBoundaryRoots.moves first next)
    (shape : UnitIntroShape) : first.tree ≠ introTree shape := by
  rcases move with ((((ordinary | declared) | (glue | kan)) | path) | specialized)
  · rcases ordinary with computed | beta
    · exact computed_redex_not_introTree computed shape
    · exact ordinary_redex_not_introTree beta shape
  · exact declared_not_introTree declared shape
  · exact glue_not_introTree glue shape
  · exact kan_not_introTree kan shape
  · exact pathSpecialization_not_introTree path shape
  · exact ordinarySpecialization_not_introTree specialized shape

private theorem UnitIntro.noSpecialized {c : Presheaf.{0}} {s : Telescope c n} {type : Small c} {member : Section type}
    {first next : NativeJudgement true s member} {shape : UnitIntroShape} (move : NativeJudgement.CompatibleStep specializedBoundaryRoots first next)
    (intro : UnitIntro first shape) : False := by
  induction move generalizing shape with
  | root edge => exact specialized_not_introTree edge shape intro.tree
  | lambda _ _ ih => exact ih intro.2
  | convert _ _ _ ih => exact ih intro.2.2
  | _ => exact intro

private theorem UnitIntro.retag {c : Presheaf.{0}} {s : Telescope c n} {type : Small c} {member : Section type}
    {first next : NativeJudgement true s member} {shape : UnitIntroShape}
    (move : NativeJudgement.CompatibleStep suppliedUnitalRoots.align first next) (intro : UnitIntro first shape) : UnitIntro next shape := by
  induction move generalizing shape with
  | root edge =>
    have actual : SuppliedUnitalStep _ _ := edge
    cases actual
    exact intro
  | lambda form _ ih => exact ⟨intro.1, ih intro.2⟩
  | convert goal iso _ ih => exact ⟨intro.1, intro.2.1, ih intro.2.2⟩
  | _ => exact intro.elim

private theorem UnitIntro.preserved {c : Presheaf.{0}} {s : Telescope c n} {first next : NativeCutProof s}
    {shape : UnitIntroShape} (move : NativeWithSuppliedUnitalCuts first next) (intro : UnitIntro first.proof shape) :
    UnitIntro next.proof shape := by
  rcases move with ((structural | logicalOrFusion) | unit) | retag
  · cases structural with
    | atProof step => exact (((NativeJudgement.InnermostCut.terminal_iff _).mpr intro.noCuts) _ step).elim
  · cases logicalOrFusion with
    | atProof step =>
      rcases step.splitUnion with logical | fusion
      · rcases logical.splitUnion with compute | identity
        · exact (intro.noSpecialized compute).elim
        · exact (intro.noIdentity (Compatible.identity_source_hasSameFormationConversion (.atProof identity))).elim
      · have decreases := fusion.preservesTree_decreasesCuts (fun edge => by
          have actual : LiteralNativeCutFusion _ _ := edge
          exact ⟨actual.rank.1, Nat.lt_of_succ_le (Nat.le_of_eq actual.rank.2)⟩)
        exact ((Nat.not_lt_of_ge (Nat.zero_le _)) (intro.noCuts ▸ decreases.2)).elim
  · cases unit with
    | atProof step =>
      have decreases := step.preservesTree_decreasesCuts (fun edge => by
        have actual : LiteralNativeUnitalCut _ _ := edge
        exact ⟨actual.rank.1, Nat.lt_of_succ_le (Nat.le_of_eq actual.rank.2)⟩)
      exact ((Nat.not_lt_of_ge (Nat.zero_le _)) (intro.noCuts ▸ decreases.2)).elim
  · cases retag with
    | atProof step => exact intro.retag step

private theorem UnitIntro.along {c : Presheaf.{0}} {s : Telescope c n} {first next : NativeCutProof s}
    {shape : UnitIntroShape} (path : ReductionPath NativeWithSuppliedUnitalCuts first next) (intro : UnitIntro first.proof shape) :
    UnitIntro next.proof shape := by
  induction path with
  | refl => exact intro
  | more move _ ih => exact ih (intro.preserved move)

section Lambda

open NativeJudgement (allowCuts eliminateAlong finish normalizeCuts)

variable {c : Presheaf.{0}} {s : Telescope c n} {domain : Small c} {family : Small domain.family.total}
  (head : Derivation c domain) (form : Derivation domain.family.total family) (body : Section family)

def suppliedLambda : NativeCutProof s := ⟨_, _, .lambda head (.supplied form body)⟩

private theorem castFresh_intro {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    {before after : Section type} (same : before = after) (proof : NativeJudgement false scope before)
    {shape : UnitIntroShape} (intro : UnitIntro proof.allowCuts shape) :
    UnitIntro (same ▸ proof : NativeJudgement false scope after).allowCuts shape := by
  cases same
  exact intro

private theorem structural_lambda_has_pull :
    UnitIntro ((suppliedLambda (s := s) head form body).structuralSpecialization s (Map.identityMap c)).proof .pulledLambda := by
  change UnitIntro ((NativeJudgement.lambda head (.supplied form body)).eliminateAlong s (Map.identityMap c)).allowCuts .pulledLambda
  simp only [eliminateAlong]
  unfold finish
  apply castFresh_intro
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Leaf retagging does not repair the corresponding peak through
a logical lambda. The structural branch retains an outer pull
formation, while bare erasure keeps a literal Pi formation. Both
invariants hold along arbitrary paths of the repaired native system. -/
theorem nativeLambdaUnit_nonconfluence_after_supplied_retag
    (code : MixedSubstitution.Code c s (Map.identityMap c)) :
    let plain := suppliedLambda (s := s) head form body
    let input := plain.underSubstitution s code
    let moved := plain.structuralSpecialization s (Map.identityMap c)
    ReductionPath NativeWithSuppliedUnitalCuts input plain ∧
      ReductionPath NativeWithSuppliedUnitalCuts input moved ∧
      plain.inferredMember.unital = moved.inferredMember.unital ∧
      ¬ ReductionJoin NativeWithSuppliedUnitalCuts plain moved := by
  intro plain input moved
  have erased : NativeWithSuppliedUnitalCuts input plain :=
    .inl (.inr (LiteralNativeUnitalCut.eraseIdentity plain code).compatible)
  have pulled : ReductionPath NativeWithSuppliedUnitalCuts input moved :=
    (plain.structuralSpecialization_reaches s code).lift id (fun edge => .single (.inl (.inl (.inl edge))))
  have same : plain.inferredMember.unital = moved.inferredMember.unital := by
    dsimp only [moved]
    rw [structuralSpecialization_inferred]
    exact plain.inferredMember.unital_pull_identity.symm
  refine ⟨.single erased, pulled, same, ?_⟩
  rintro ⟨common, leftPath, rightPath⟩
  have naked : UnitIntro plain.proof .lambda := ⟨rfl, rfl⟩
  have decorated : UnitIntro moved.proof .pulledLambda := structural_lambda_has_pull head form body
  have left := (naked.along leftPath).formation_notPull
  have right := (decorated.along rightPath).formation_isPull
  exact Bool.noConfusion (left.symm.trans right)

end Lambda

section Repair

variable {c : Presheaf.{0}} {s : Telescope c n}

/-- Contract the specific administrative wrappers made by actual
native identity specialization of a lambda with supplied body. -/
inductive LambdaUnitCoherence : NativeCutProof s → NativeCutProof s → Prop where
  | witnessed {domain : Small c} {family : Small domain.family.total}
      (head : Derivation c domain) (form : Derivation domain.family.total family) (body : Section family)
      {before : NativeCutProof s}
      (retagged : ReductionPath (Compatible suppliedUnitalRoots.align)
        ((suppliedLambda (s := s) head form body).structuralSpecialization s (Map.identityMap c)) before) :
      LambdaUnitCoherence before (suppliedLambda head form body)

theorem LambdaUnitCoherence.contract {domain : Small c} {family : Small domain.family.total}
    (head : Derivation c domain) (form : Derivation domain.family.total family) (body : Section family) :
    LambdaUnitCoherence ((suppliedLambda (s := s) head form body).structuralSpecialization s (Map.identityMap c))
      (suppliedLambda head form body) :=
  .witnessed head form body (.refl _)

/-- Any earlier supplied-leaf retagging leaves the actual coherence
contraction available with the same original lambda as its target. -/
theorem LambdaUnitCoherence.after_retag {before next result : NativeCutProof s}
    (move : LambdaUnitCoherence before result) (retag : Compatible suppliedUnitalRoots.align before next) :
    LambdaUnitCoherence next result := by
  cases move with
  | witnessed head form body prior => exact .witnessed head form body (prior.trans (.single retag))

theorem suppliedRetagPath_unital_eq {first next : NativeCutProof s}
    (path : ReductionPath (Compatible suppliedUnitalRoots.align) first next) :
    first.inferredMember.unital = next.inferredMember.unital := by
  induction path with
  | refl => rfl
  | more step _ ih => exact (nativeWithSuppliedUnitalCuts_preserves_unital (.inr step)).trans ih

theorem LambdaUnitCoherence.preserves_unital {before after : NativeCutProof s}
    (move : LambdaUnitCoherence before after) : before.inferredMember.unital = after.inferredMember.unital := by
  cases move with
  | witnessed head form body prior =>
    refine (suppliedRetagPath_unital_eq prior).symm.trans ?_
    rw [structuralSpecialization_inferred]
    exact (suppliedLambda (s := s) head form body).inferredMember.unital_pull_identity

private theorem castFresh_conversionCount {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    {before after : Section type} (same : before = after) (proof : NativeJudgement false scope before) :
    (same ▸ proof : NativeJudgement false scope after).allowCuts.conversionCount = proof.allowCuts.conversionCount := by
  cases same
  rfl

private theorem specialized_lambda_has_conversion {domain : Small c} {family : Small domain.family.total}
    (head : Derivation c domain) (form : Derivation domain.family.total family) (body : Section family) :
    0 < ((suppliedLambda (s := s) head form body).structuralSpecialization s (Map.identityMap c)).proof.conversionCount := by
  change 0 < ((NativeJudgement.lambda head (.supplied form body)).eliminateAlong s (Map.identityMap c)).allowCuts.conversionCount
  simp only [NativeJudgement.eliminateAlong, NativeJudgement.finish, castFresh_conversionCount,
    NativeJudgement.allowCuts, NativeJudgement.conversionCount]
  exact Nat.zero_lt_succ _

private theorem retag_invariants {first next : NativeCutProof s}
    (move : Compatible suppliedUnitalRoots.align first next) :
    first.proof.tree = next.proof.tree ∧ first.proof.explicitCuts = next.proof.explicitCuts ∧
      first.proof.conversionCount = next.proof.conversionCount := by
  cases move with
  | atProof step =>
    have unchanged := step.preserves_tree_and_cuts (fun root => by
      have actual : SuppliedUnitalStep _ _ := root
      cases actual
      exact ⟨rfl, rfl⟩)
    exact ⟨unchanged.1, unchanged.2, compatible_preserves_conversionCount (fun root => by
      have actual : SuppliedUnitalStep _ _ := root
      cases actual
      rfl) step⟩

theorem suppliedRetagPath_invariants {first next : NativeCutProof s}
    (path : ReductionPath (Compatible suppliedUnitalRoots.align) first next) :
    first.proof.tree = next.proof.tree ∧ first.proof.explicitCuts = next.proof.explicitCuts ∧
      first.proof.conversionCount = next.proof.conversionCount := by
  induction path with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | more move _ ih =>
    obtain ⟨tree, cuts, conversions⟩ := retag_invariants move
    exact ⟨tree.trans ih.1, cuts.trans ih.2.1, conversions.trans ih.2.2⟩

theorem LambdaUnitCoherence.rank {before after : NativeCutProof s} (move : LambdaUnitCoherence before after) :
    before.proof.tree = after.proof.tree ∧ before.proof.explicitCuts = after.proof.explicitCuts ∧
      after.proof.conversionCount < before.proof.conversionCount := by
  cases move with
  | witnessed head form body prior =>
    obtain ⟨tree, cuts, conversions⟩ := suppliedRetagPath_invariants prior
    have shape := structural_lambda_has_pull (s := s) head form body
    refine ⟨tree.symm.trans (structuralSpecialization_tree _ _ _), cuts.symm.trans shape.noCuts, ?_⟩
    rw [← conversions]
    exact specialized_lambda_has_conversion head form body

def lambdaUnitRoots : PackedRoots := ⟨LambdaUnitCoherence⟩

abbrev NativeWithLambdaUnitCuts (first next : NativeCutProof s) : Prop :=
  NativeWithSuppliedUnitalCuts first next ∨ Compatible lambdaUnitRoots.align first next

/-- A root preserving the unital reading may change its literal
formation. Its type and section are still the exact typed indices
needed by every compatible native context. -/
theorem PackedRoots.compatible_of_unital (roots : PackedRoots) {first next : NativeCutProof s}
    (root : roots.moves first next) (same : first.inferredMember.unital = next.inferredMember.unital) :
    Compatible roots.align first next := by
  cases first with
  | mk type value firstProof =>
    cases next with
    | mk nextType nextValue nextProof =>
      obtain ⟨types, members, _⟩ := InferredMember.mk.inj same
      change type = nextType at types
      subst nextType
      have sameValue : value = nextValue := eq_of_heq members
      subst nextValue
      exact .atProof (.root root)

theorem Compatible.preserves_unital_of_roots {roots : PackedRoots} {first next : NativeCutProof s}
    (sound : ∀ {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {before after : NativeCutProof scope},
      roots.moves before after → before.inferredMember.unital = after.inferredMember.unital)
    (move : Compatible roots.align first next) : first.inferredMember.unital = next.inferredMember.unital := by
  cases move with
  | atProof step =>
    have same := step.preserves_unital_formation (fun {_ _ _ type value before after} root => by
      have equal := sound (before := ⟨type, value, before⟩) (after := ⟨type, value, after⟩) root
      exact eq_of_heq (InferredMember.mk.inj equal).2.2)
    exact congrArg (InferredMember.mk _ _) same

theorem Compatible.rank_lt_of_decreasesConversions {roots : PackedRoots} {first next : NativeCutProof s}
    (decrease : ∀ {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {before after : NativeCutProof scope},
      roots.moves before after → before.proof.tree = after.proof.tree ∧ before.proof.explicitCuts = after.proof.explicitCuts ∧
        after.proof.conversionCount < before.proof.conversionCount)
    (move : Compatible roots.align first next) :
    EndpointSkeletonOrder next.endpointSkeletonRank first.endpointSkeletonRank := by
  cases move with
  | @atProof type value left right step =>
    have fixed := step.preserves_tree_and_cuts (fun root => ⟨(decrease root).1, (decrease root).2.1⟩)
    have smaller := step.decreases_conversions (fun root => (decrease root).2.2)
    apply Prod.Lex.left
    change Prod.Lex _ _ ((sizeOf right.tree, right.explicitCuts), right.conversionCount)
      ((sizeOf left.tree, left.explicitCuts), left.conversionCount)
    rw [fixed.1, fixed.2]
    exact .right _ smaller

theorem LambdaUnitCoherence.contextual {first next : NativeCutProof s} (move : LambdaUnitCoherence first next) :
    NativeWithLambdaUnitCuts first next :=
  .inr (lambdaUnitRoots.compatible_of_unital move move.preserves_unital)

theorem nativeWithLambdaUnitCuts_preserves_unital {first next : NativeCutProof s}
    (move : NativeWithLambdaUnitCuts first next) : first.inferredMember.unital = next.inferredMember.unital :=
  move.elim nativeWithSuppliedUnitalCuts_preserves_unital
    (Compatible.preserves_unital_of_roots (roots := lambdaUnitRoots) LambdaUnitCoherence.preserves_unital)

theorem nativeWithLambdaUnitCuts_rank_lt {first next : NativeCutProof s} (move : NativeWithLambdaUnitCuts first next) :
    EndpointSkeletonOrder next.endpointSkeletonRank first.endpointSkeletonRank :=
  move.elim nativeWithSuppliedUnitalCuts_rank_lt
    (Compatible.rank_lt_of_decreasesConversions (roots := lambdaUnitRoots) LambdaUnitCoherence.rank)

theorem nativeWithLambdaUnitCuts_stronglyNormalizing :
    WellFounded (fun next first : NativeCutProof s => NativeWithLambdaUnitCuts first next) :=
  Subrelation.wf (fun step => nativeWithLambdaUnitCuts_rank_lt step) (InvImage.wf endpointSkeletonRank
    (Prod.lex (Prod.lex (Prod.lex Nat.lt_wfRel Nat.lt_wfRel) Nat.lt_wfRel) Nat.lt_wfRel).wf)

/-- The extra compatible root joins the actual structural reduct
to the bare erasure reduct. It removes the wrapper, including the
locally pulled lambda and supplied annotations generated with it. -/
theorem nativeLambdaUnit_join_after_coherence {domain : Small c} {family : Small domain.family.total}
    (head : Derivation c domain) (form : Derivation domain.family.total family) (body : Section family) :
    let plain := suppliedLambda (s := s) head form body
    ReductionJoin NativeWithLambdaUnitCuts plain (plain.structuralSpecialization s (Map.identityMap c)) :=
  ⟨_, .refl _, .single (LambdaUnitCoherence.contract head form body).contextual⟩

/-- The competing branch can first retag a leaf at any compatible
position of the specialized proof. Its residual coherence step
still reaches the same literal unpulled lambda. -/
theorem lambdaUnit_retag_peak {before retagged result : NativeCutProof s}
    (coherence : LambdaUnitCoherence before result) (retag : Compatible suppliedUnitalRoots.align before retagged) :
    ReductionJoin NativeWithLambdaUnitCuts result retagged :=
  ⟨_, .refl _, .single ((coherence.after_retag retag).contextual)⟩

end Repair

namespace ClosedLambda

open PresheafNat (terminal fibrantNat)

private abbrev site := Telescope.empty terminal
private def family : Small fibrantNat.family.total := fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩
private def value : Section family := ⟨⟨fun point => ⟨point, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

/-- The failure of the leaf-only repair occurs at an actual closed
function with natural-number domain and constant numeral body. -/
theorem leaf_only_native_repair_not_confluent :
    ¬ ∀ {first left right : NativeCutProof site},
      ReductionPath NativeWithSuppliedUnitalCuts first left → ReductionPath NativeWithSuppliedUnitalCuts first right →
        ReductionJoin NativeWithSuppliedUnitalCuts left right := by
  intro confluent
  obtain ⟨left, right, _, noJoin⟩ := nativeLambdaUnit_nonconfluence_after_supplied_retag
    (s := site) (.given fibrantNat) (.given family) value (MixedSubstitution.Code.factor site (Map.identityMap terminal))
  exact noJoin (confluent left right)

end ClosedLambda

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof
