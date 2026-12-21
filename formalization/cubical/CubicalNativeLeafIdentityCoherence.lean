import CubicalNativeCompositeSpecialization

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

open ScheduledRussellProducts (Small)
open LexicalRussell.Direct.CutSource (wallWeight)

/-- Two independent counts of proof annotations. Supplied-leaf
formation retagging changes neither count. Conversion goals are
counted separately from the formation attached to a supplied leaf. -/
inductive IdentityAnnotationCount where
  | supplied | conversionGoals

def identityAnnotationCount (coordinate : IdentityAnnotationCount) :
    {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} → {A : Small c} → {a : Section A} →
      NativeJudgement true s a → Nat
  | _, _, _, _, _, .supplied _ _ => match coordinate with | .supplied => 1 | .conversionGoals => 0
  | _, _, _, _, _, .variable _ _ => 0
  | _, _, _, _, _, .lambda _ child | _, _, _, _, _, .substitute _ _ child
  | _, _, _, _, _, .first _ child | _, _, _, _, _, .second _ child
  | _, _, _, _, _, .path child | _, _, _, _, _, .pathApply _ _ child _
  | _, _, _, _, _, .unglue _ child => child.identityAnnotationCount coordinate
  | _, _, _, _, _, .convert form _ child => child.identityAnnotationCount coordinate +
      (match coordinate with | .supplied => 0 | .conversionGoals => form.size)
  | _, _, _, _, _, .apply _ left right | _, _, _, _, _, .pair _ left right
  | _, _, _, _, _, .glue _ left right _ | _, _, _, _, _, .russell _ left right =>
      left.identityAnnotationCount coordinate + right.identityAnnotationCount coordinate
  | _, _, _, _, _, .pathAt ends body _ => (ends false).identityAnnotationCount coordinate +
      (ends true).identityAnnotationCount coordinate + body.identityAnnotationCount coordinate
  | _, _, _, _, _, .kan _ _ cap walls _ => cap.identityAnnotationCount coordinate +
      wallWeight (fun slot => (walls slot).identityAnnotationCount coordinate)

private theorem wallWeight_shift {arity : Nat} {first next : Fin arity → Nat} (slot : Fin arity)
    {amount : Nat} (selected : first slot = next slot + amount)
    (unchanged : ∀ i, i ≠ slot → first i = next i) : wallWeight first = wallWeight next + amount := by
  induction arity with
  | zero => exact slot.elim0
  | succ arity ih =>
    cases slot using Fin.cases with
    | zero =>
      have tail : (fun i : Fin arity => first i.succ) = fun i => next i.succ :=
        funext fun i => unchanged i.succ (Fin.succ_ne_zero i)
      simp only [wallWeight, tail, selected]
      omega
    | succ slot =>
      have tail := ih slot selected fun i different =>
        unchanged i.succ (fun same => different (Fin.succ_inj.mp same))
      simp only [wallWeight, unchanged 0 (Ne.symm (Fin.succ_ne_zero slot)), tail]
      omega

/-- A compatible native context transports the exact change in an
annotation count. In a table only the selected dependent row changes. -/
theorem CompatibleStep.identityAnnotationShift {roots : RootRelation} (coordinate : IdentityAnnotationCount)
    (P : Nat → Prop)
    (root : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
      {before after : NativeJudgement true s a}, roots.moves before after →
      ∃ amount, P amount ∧ before.identityAnnotationCount coordinate = after.identityAnnotationCount coordinate + amount)
    {c : Presheaf.{0}} {s : Telescope c n} {A : Small c} {a : Section A} {first next : NativeJudgement true s a}
    (step : CompatibleStep roots first next) :
    ∃ amount, P amount ∧ first.identityAnnotationCount coordinate = next.identityAnnotationCount coordinate + amount := by
  induction step with
  | root edge => exact root edge
  | pathEndpoint body fit side _ siblings ih =>
    obtain ⟨amount, properties, changed⟩ := ih
    refine ⟨amount, properties, ?_⟩
    cases side
    · simp only [identityAnnotationCount, siblings true (by decide), changed]
      omega
    · simp only [identityAnnotationCount, siblings false (by decide), changed]
      omega
  | kanWall faces form base fit slot _ siblings ih =>
    obtain ⟨amount, properties, changed⟩ := ih
    have table := wallWeight_shift slot changed (fun i off => congrArg (identityAnnotationCount coordinate) (siblings i off))
    exact ⟨amount, properties, by simp only [identityAnnotationCount, table]; omega⟩
  | _ =>
    obtain ⟨amount, properties, changed⟩ := by assumption
    refine ⟨amount, properties, ?_⟩
    simp only [identityAnnotationCount, changed]
    all_goals omega

private theorem cast_annotationCount (coordinate : IdentityAnnotationCount)
    {c : Presheaf.{0}} {s : Telescope c n} {A : Small c} {first next : Section A}
    (same : first = next) (proof : NativeJudgement false s first) :
    (same ▸ proof : NativeJudgement false s next).allowCuts.identityAnnotationCount coordinate =
      proof.allowCuts.identityAnnotationCount coordinate := by
  cases same
  rfl

/-- A zero-overhead proof is a supplied or variable leaf with a
chain of conversions. Specialization emits a supplied leaf and
adds exactly one pull node to each conversion goal in that chain. -/
theorem zeroOverhead_specialization_annotations {c new : Presheaf.{0}} {s : Telescope c n} {A : Small c} {a : Section A}
    (proof : NativeJudgement false s a) (zero : proof.specializationOverhead = 0)
    (target : Telescope new m) (change : Map new c) :
    proof.allowCuts.identityAnnotationCount .supplied ≤ 1 ∧
      (proof.eliminateAlong target change).allowCuts.identityAnnotationCount .supplied = 1 ∧
      (proof.eliminateAlong target change).allowCuts.identityAnnotationCount .conversionGoals =
        proof.allowCuts.identityAnnotationCount .conversionGoals + proof.allowCuts.conversionCount := by
  induction proof generalizing new m with
  | supplied | «variable» => simp only [eliminateAlong, allowCuts, identityAnnotationCount, conversionCount]; decide
  | convert form iso tail ih =>
    obtain ⟨originalLeaf, specializedLeaf, goals⟩ := ih zero target change
    simp only [eliminateAlong, cast_annotationCount, allowCuts, identityAnnotationCount, conversionCount, FormationCompiler.Derivation.size]
    exact ⟨by omega, by omega, by omega⟩
  | substitute impossible _ _ _ => cases impossible
  | _ => simp only [specializationOverhead] at zero; omega

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open ScheduledRussellProducts (Small)
open NativeJudgement (IdentityAnnotationCount)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {c : Presheaf.{0}} {s : Telescope c n}

private theorem compatible_retag_annotations {first next : NativeCutProof s} (retag : Compatible suppliedUnitalRoots.align first next)
    (coordinate : IdentityAnnotationCount) : first.proof.identityAnnotationCount coordinate = next.proof.identityAnnotationCount coordinate := by
  cases retag with
  | atProof step =>
    obtain ⟨amount, noShift, exact⟩ := step.identityAnnotationShift coordinate (fun amount => amount = 0) (fun edge => by
      have actual : SuppliedUnitalStep _ _ := edge
      cases actual
      exact ⟨0, rfl, rfl⟩)
    simpa only [noShift, Nat.add_zero] using exact

private theorem retagged_annotations {first next : NativeCutProof s}
    (path : ReductionPath (Compatible suppliedUnitalRoots.align) first next) (coordinate : IdentityAnnotationCount) :
    first.proof.identityAnnotationCount coordinate = next.proof.identityAnnotationCount coordinate := by
  induction path with
  | refl => rfl
  | more step _ ih => exact (compatible_retag_annotations step coordinate).trans ih

private theorem packedSpecialization_leaf_stats {old : Presheaf.{0}} {source : Telescope old k}
    (body : NativeCutProof source) (target : Telescope c n) (change : Map c old)
    (leaf : body.proof.tree = .node .leaf []) :
    let moved := body.structuralSpecialization target change
    let original := body.proof.normalizeCuts.allowCuts
    moved.proof.identityAnnotationCount .supplied = 1 ∧ moved.proof.conversionCount = original.conversionCount ∧
      moved.proof.identityAnnotationCount .conversionGoals =
        original.identityAnnotationCount .conversionGoals + original.conversionCount := by
  have normalizedLeaf : body.proof.normalizeCuts.tree = .node .leaf [] :=
    (NativeJudgement.normalizeCuts_tree _).trans leaf
  have zero := (NativeJudgement.specializationOverhead_zero_iff_leaf _).mpr normalizedLeaf
  obtain ⟨_, supplied, goals⟩ := body.proof.normalizeCuts.zeroOverhead_specialization_annotations zero target change
  have counts := body.proof.normalizeCuts.eliminateAlong_conversionCount target change
  rw [zero, Nat.add_zero] at counts
  exact ⟨supplied, counts, goals⟩

private theorem staged_leaf_stats {old middle : Presheaf.{0}} {source : Telescope old k}
    (body : NativeCutProof source) (intermediate : Telescope middle l) (target : Telescope c n)
    (first : Map middle old) (next : Map c middle) (leaf : body.proof.tree = .node .leaf []) :
    let staged := body.stagedStructuralSpecialization intermediate target first next
    let direct := body.structuralSpecialization target (next.thenMap first)
    staged.proof.identityAnnotationCount .supplied = 1 ∧ direct.proof.identityAnnotationCount .supplied = 1 ∧
      staged.proof.conversionCount = direct.proof.conversionCount ∧
      staged.proof.identityAnnotationCount .conversionGoals =
        direct.proof.identityAnnotationCount .conversionGoals + direct.proof.conversionCount := by
  have leafMid := (structuralSpecialization_tree body intermediate first).trans leaf
  have mid := packedSpecialization_leaf_stats body intermediate first leaf
  have fromMid := packedSpecialization_leaf_stats (body.structuralSpecialization intermediate first) target next leafMid
  have direct := packedSpecialization_leaf_stats body target (next.thenMap first) leaf
  change ((body.structuralSpecialization intermediate first).structuralSpecialization target next).proof.identityAnnotationCount _ = _ ∧ _ at fromMid
  have normalizeMid : (body.structuralSpecialization intermediate first).proof.normalizeCuts.allowCuts =
      (body.structuralSpecialization intermediate first).proof :=
    congrArg NativeJudgement.allowCuts (NativeJudgement.normalizeCuts_allowCuts _)
  rw [normalizeMid] at fromMid
  refine ⟨fromMid.1, direct.1, fromMid.2.1.trans (mid.2.1.trans direct.2.1.symm), ?_⟩
  exact fromMid.2.2.trans (by rw [mid.2.2, mid.2.1, direct.2.2, direct.2.1])

/-- Recover the exact native leaf proof after identity specialization.
Either the leaf was a variable or the specialization pulled at least
one conversion goal. Prior compatible supplied retags are admitted. -/
inductive LeafSpecializationCoherence : NativeCutProof s → NativeCutProof s → Prop where
  | witnessed {A : Small c} {a : Section A} (proof : NativeJudgement false s a)
      (leaf : proof.specializationOverhead = 0)
      (restores : proof.allowCuts.identityAnnotationCount .supplied = 0 ∨ 0 < proof.allowCuts.conversionCount)
      {start : NativeCutProof s}
      (retagged : ReductionPath (Compatible suppliedUnitalRoots.align)
        ((packedCutFree proof).structuralSpecialization s (Map.identityMap c)) start) :
      LeafSpecializationCoherence start (packedCutFree proof)
  | composite {old middle : Presheaf.{0}} {source : Telescope old k}
      (body : NativeCutProof source) (intermediate : Telescope middle l)
      {firstMap : Map middle old} {nextMap : Map c middle}
      (first : MixedSubstitution.Code middle source firstMap) (next : MixedSubstitution.Code c intermediate nextMap)
      (leaf : body.proof.tree = .node .leaf [])
      (hasConversion : 0 < (body.structuralSpecialization s (nextMap.thenMap firstMap)).proof.conversionCount)
      {start : NativeCutProof s}
      (retagged : ReductionPath (Compatible suppliedUnitalRoots.align)
        (body.stagedStructuralSpecialization intermediate s firstMap nextMap) start) :
      LeafSpecializationCoherence start (body.structuralSpecialization s (nextMap.thenMap firstMap))

theorem LeafSpecializationCoherence.after_retag {before next final : NativeCutProof s}
    (coherence : LeafSpecializationCoherence before final) (retag : Compatible suppliedUnitalRoots.align before next) :
    LeafSpecializationCoherence next final := by
  cases coherence with
  | witnessed proof leaf restores prior => exact .witnessed proof leaf restores (prior.trans (.single retag))
  | composite body mid first next leaf conversions prior =>
    exact .composite body mid first next leaf conversions (prior.trans (.single retag))

theorem LeafSpecializationCoherence.preserves_unital {first next : NativeCutProof s}
    (move : LeafSpecializationCoherence first next) : first.inferredMember.unital = next.inferredMember.unital := by
  cases move with
  | witnessed proof leaf restores prior =>
    refine (suppliedRetagPath_unital_eq prior).symm.trans ?_
    rw [structuralSpecialization_inferred]
    exact (packedCutFree proof).inferredMember.unital_pull_identity
  | composite body mid first next leaf conversions prior =>
    exact (suppliedRetagPath_unital_eq prior).symm.trans (stagedStructuralSpecialization_unital_eq body mid s _ _)

theorem LeafSpecializationCoherence.core_invariants {first next : NativeCutProof s} (move : LeafSpecializationCoherence first next) :
    first.proof.tree = next.proof.tree ∧ first.proof.explicitCuts = next.proof.explicitCuts ∧
      first.proof.conversionCount = next.proof.conversionCount := by
  cases move with
  | witnessed proof leaf restores prior =>
    obtain ⟨trees, cuts, counts⟩ := suppliedRetagPath_invariants prior
    refine ⟨trees.symm.trans (structuralSpecialization_tree _ _ _), cuts.symm.trans ?_, counts.symm.trans ?_⟩
    · exact (NativeJudgement.allowCuts_count _).trans (NativeJudgement.allowCuts_count _).symm
    · change (proof.allowCuts.normalizeCuts.eliminateAlong s (Map.identityMap c)).allowCuts.conversionCount =
        proof.allowCuts.conversionCount
      rw [NativeJudgement.normalizeCuts_allowCuts, NativeJudgement.eliminateAlong_conversionCount, leaf, Nat.add_zero]
  | composite body mid first next leaf conversions prior =>
    obtain ⟨trees, cuts, counts⟩ := suppliedRetagPath_invariants prior
    refine ⟨trees.symm.trans ?_, cuts.symm.trans ?_, counts.symm.trans (staged_leaf_stats body mid s _ _ leaf).2.2.1⟩
    · unfold stagedStructuralSpecialization
      rw [structuralSpecialization_tree, structuralSpecialization_tree, structuralSpecialization_tree]
    · exact (NativeJudgement.allowCuts_count _).trans (NativeJudgement.allowCuts_count _).symm

theorem LeafSpecializationCoherence.decreases_annotations {first next : NativeCutProof s} (move : LeafSpecializationCoherence first next) :
    next.proof.identityAnnotationCount .supplied < first.proof.identityAnnotationCount .supplied ∨
      (first.proof.identityAnnotationCount .supplied = next.proof.identityAnnotationCount .supplied ∧
        next.proof.identityAnnotationCount .conversionGoals < first.proof.identityAnnotationCount .conversionGoals) := by
  cases move with
  | witnessed proof leaf restores prior =>
    have counts (coordinate : IdentityAnnotationCount) :
        (proof.eliminateAlong s (Map.identityMap c)).allowCuts.identityAnnotationCount coordinate =
          first.proof.identityAnnotationCount coordinate := by
      have exactCount := retagged_annotations prior coordinate
      change (proof.allowCuts.normalizeCuts.eliminateAlong s (Map.identityMap c)).allowCuts.identityAnnotationCount coordinate =
        first.proof.identityAnnotationCount coordinate at exactCount
      rwa [NativeJudgement.normalizeCuts_allowCuts] at exactCount
    obtain ⟨originalLeaf, specializedLeaf, goals⟩ := proof.zeroOverhead_specialization_annotations leaf s (Map.identityMap c)
    change proof.allowCuts.identityAnnotationCount .supplied < _ ∨
      (_ = proof.allowCuts.identityAnnotationCount .supplied ∧ proof.allowCuts.identityAnnotationCount .conversionGoals < _)
    rw [← counts .supplied, ← counts .conversionGoals, specializedLeaf, goals]
    rcases restores with variableLeaf | hasConversion
    · exact .inl (by omega)
    · omega
  | composite body mid first next leaf conversions prior =>
    obtain ⟨staged, direct, _, goals⟩ := staged_leaf_stats body mid s _ _ leaf
    have retainedLeaves := retagged_annotations prior .supplied
    have retainedGoals := retagged_annotations prior .conversionGoals
    exact .inr ⟨retainedLeaves.symm.trans (staged.trans direct.symm), by rw [← retainedGoals, goals]; omega⟩

abbrev AdministrativeCoreOrder := Prod.Lex (Prod.Lex Nat.lt Nat.lt) Nat.lt

private theorem core_decreasesCuts {first next : NativeCutProof s}
    (tree : first.proof.tree = next.proof.tree) (cuts : next.proof.explicitCuts < first.proof.explicitCuts) :
    AdministrativeCoreOrder next.endpointReplayRank first.endpointReplayRank := by
  apply Prod.Lex.left
  change Prod.Lex _ _ (sizeOf next.proof.tree, next.proof.explicitCuts) (sizeOf first.proof.tree, first.proof.explicitCuts)
  rw [tree]
  exact .right _ cuts

private theorem core_decreasesConversions {first next : NativeCutProof s}
    (tree : first.proof.tree = next.proof.tree) (cuts : first.proof.explicitCuts = next.proof.explicitCuts)
    (conversions : next.proof.conversionCount < first.proof.conversionCount) :
    AdministrativeCoreOrder next.endpointReplayRank first.endpointReplayRank := by
  change Prod.Lex _ _ ((sizeOf next.proof.tree, next.proof.explicitCuts), next.proof.conversionCount)
    ((sizeOf first.proof.tree, first.proof.explicitCuts), first.proof.conversionCount)
  rw [tree, cuts]
  exact .right _ conversions

/-- Among the preceding reductions, only supplied-leaf retagging
uses the last skeleton coordinate of the termination measure. -/
theorem administrativeCore_decreases_or_retags {first next : NativeCutProof s}
    (move : NativeWithAdministrativeCoherence first next) :
    AdministrativeCoreOrder next.endpointReplayRank first.endpointReplayRank ∨ Compatible suppliedUnitalRoots.align first next := by
  rcases move with ((prior | specialization) | boundary)
  · rcases prior with (mixed | retag)
    · rcases mixed with (exact | unital)
      · rcases exact with (cut | contextual)
        · cases cut with
          | atProof step => exact .inl (core_decreasesCuts step.tree_eq step.decreases)
        · cases contextual with
          | atProof step =>
            rcases step.splitUnion with old | fusion
            · rcases old.splitUnion with logical | identity
              · exact .inl (.left _ _ (.left _ _ (logical.decreases_tree specializedBoundaryRoots_decreasesTree)))
              · have invariant := Compatible.identity_invariants (.atProof identity)
                exact .inl (core_decreasesConversions invariant.1 invariant.2.1 invariant.2.2)
            · have cut := fusion.preservesTree_decreasesCuts (fun edge => by
                have actual : LiteralNativeCutFusion _ _ := edge
                exact ⟨actual.rank.1, Nat.lt_of_succ_le (Nat.le_of_eq actual.rank.2)⟩)
              exact .inl (core_decreasesCuts cut.1 cut.2)
      · cases unital with
        | atProof step =>
          have cuts := step.preservesTree_decreasesCuts (fun edge => by
            have actual : LiteralNativeUnitalCut _ _ := edge
            exact ⟨actual.rank.1, Nat.lt_of_succ_le (Nat.le_of_eq actual.rank.2)⟩)
          exact .inl (core_decreasesCuts cuts.1 cuts.2)
    · exact .inr retag
  · cases specialization with
    | atProof step =>
      have fixed := step.preserves_tree_and_cuts (fun edge => by
        have actual : IdentitySpecializationCoherence _ _ := edge
        exact ⟨actual.rank.1, actual.rank.2.1⟩)
      have smaller := step.decreases_conversions (fun edge => by
        have actual : IdentitySpecializationCoherence _ _ := edge
        exact actual.rank.2.2)
      exact .inl (core_decreasesConversions fixed.1 fixed.2 smaller)
  · exact .inl (.left _ _ (.left _ _ (boundary.decreases_tree boundaryHeadSpecialization_decreasesTree)))

def leafSpecializationRoots : PackedRoots := ⟨LeafSpecializationCoherence⟩

private def restoresVariableRoots : NativeJudgement.RootRelation :=
  ⟨fun first next => leafSpecializationRoots.align.moves first next ∧
    next.identityAnnotationCount .supplied < first.identityAnnotationCount .supplied⟩

private def restoresConversionRoots : NativeJudgement.RootRelation :=
  ⟨fun first next => leafSpecializationRoots.align.moves first next ∧
    first.identityAnnotationCount .supplied = next.identityAnnotationCount .supplied ∧
    next.identityAnnotationCount .conversionGoals < first.identityAnnotationCount .conversionGoals⟩

private theorem compatible_leaf_annotationDecrease {first next : NativeCutProof s}
    (move : Compatible leafSpecializationRoots.align first next) :
    next.proof.identityAnnotationCount .supplied < first.proof.identityAnnotationCount .supplied ∨
      (first.proof.identityAnnotationCount .supplied = next.proof.identityAnnotationCount .supplied ∧
        next.proof.identityAnnotationCount .conversionGoals < first.proof.identityAnnotationCount .conversionGoals) := by
  cases move with
  | @atProof type value left right step =>
    change right.identityAnnotationCount .supplied < left.identityAnnotationCount .supplied ∨
      (left.identityAnnotationCount .supplied = right.identityAnnotationCount .supplied ∧
        right.identityAnnotationCount .conversionGoals < left.identityAnnotationCount .conversionGoals)
    have split := (step.weakenRoots (nextRules := restoresVariableRoots.union restoresConversionRoots) (fun edge => by
      have actual : LeafSpecializationCoherence _ _ := edge
      exact actual.decreases_annotations.imp (fun smaller => ⟨edge, smaller⟩) (fun smaller => ⟨edge, smaller⟩))).splitUnion
    rcases split with restoresVariable | restoresGoal
    · obtain ⟨amount, positive, exact⟩ := restoresVariable.identityAnnotationShift .supplied (fun amount => 0 < amount)
        (fun {_ _ _ _ _ left right} edge => by
          have smaller : right.identityAnnotationCount .supplied < left.identityAnnotationCount .supplied := edge.2
          exact ⟨left.identityAnnotationCount .supplied - right.identityAnnotationCount .supplied, by omega, by omega⟩)
      exact .inl (by omega)
    · obtain ⟨amount, positive, exact⟩ := restoresGoal.identityAnnotationShift .conversionGoals (fun amount => 0 < amount)
        (fun {_ _ _ _ _ left right} edge => by
          have smaller : right.identityAnnotationCount .conversionGoals < left.identityAnnotationCount .conversionGoals := edge.2.2
          exact ⟨left.identityAnnotationCount .conversionGoals - right.identityAnnotationCount .conversionGoals,
            by omega, by omega⟩)
      obtain ⟨_, zero, unchanged⟩ := restoresGoal.identityAnnotationShift .supplied (fun amount => amount = 0)
        (fun {_ _ _ _ _ before after} edge => by
          have fixed : before.identityAnnotationCount .supplied = after.identityAnnotationCount .supplied := edge.2.1
          exact ⟨0, rfl, fixed.trans (Nat.add_zero _).symm⟩)
      exact .inr ⟨by omega, by omega⟩

private theorem compatible_leaf_core_eq {first next : NativeCutProof s} (move : Compatible leafSpecializationRoots.align first next) :
    first.endpointReplayRank = next.endpointReplayRank := by
  cases move with
  | atProof step =>
    have same := step.preserves_tree_and_cuts (fun edge => by
      have actual : LeafSpecializationCoherence _ _ := edge
      exact ⟨actual.core_invariants.1, actual.core_invariants.2.1⟩)
    have conversions := compatible_preserves_conversionCount (fun edge => by
      have actual : LeafSpecializationCoherence _ _ := edge
      exact actual.core_invariants.2.2) step
    exact Prod.ext (Prod.ext (congrArg sizeOf same.1) same.2) conversions

noncomputable def cutSpecializationRank (proof : NativeCutProof s) : ((((Nat × Nat) × Nat) × Nat) × Nat) × Nat :=
  (((proof.endpointReplayRank, proof.proof.identityAnnotationCount .supplied),
    proof.proof.identityAnnotationCount .conversionGoals), proof.proof.skeleton.number)

abbrev CutSpecializationOrder := Prod.Lex (Prod.Lex (Prod.Lex AdministrativeCoreOrder Nat.lt) Nat.lt) Nat.lt

private theorem compositeCore_decreases_or_retags {first next : NativeCutProof s}
    (move : NativeWithCompositeSpecialization first next) :
    AdministrativeCoreOrder next.endpointReplayRank first.endpointReplayRank ∨ Compatible suppliedUnitalRoots.align first next := by
  rcases move with prior | specialization
  · exact administrativeCore_decreases_or_retags prior
  · cases specialization with
    | atProof step =>
      have fixed := step.preserves_tree_and_cuts (fun edge => by
        have actual : CompositeSpecializationCoherence _ _ := edge
        exact ⟨actual.rank.1, actual.rank.2.1⟩)
      have smaller := step.decreases_conversions (fun edge => by
        have actual : CompositeSpecializationCoherence _ _ := edge
        exact actual.rank.2.2)
      exact .inl (core_decreasesConversions fixed.1 fixed.2 smaller)

/-- The previous mixed native relation now also keeps exact leaf
restoration, with a rank for every compatible contextual occurrence. -/
abbrev NativeWithCutSpecialization (first next : NativeCutProof s) : Prop :=
  NativeWithCompositeSpecialization first next ∨ Compatible leafSpecializationRoots.align first next

theorem LeafSpecializationCoherence.contextual {first next : NativeCutProof s} (move : LeafSpecializationCoherence first next) :
    NativeWithCutSpecialization first next :=
  .inr (leafSpecializationRoots.compatible_of_unital move move.preserves_unital)

theorem nativeWithCutSpecialization_preserves_unital {first next : NativeCutProof s}
    (step : NativeWithCutSpecialization first next) : first.inferredMember.unital = next.inferredMember.unital :=
  step.elim nativeWithCompositeSpecialization_preserves_unital
    (Compatible.preserves_unital_of_roots (roots := leafSpecializationRoots) LeafSpecializationCoherence.preserves_unital)

theorem nativeWithCutSpecialization_rank_lt {first next : NativeCutProof s} (step : NativeWithCutSpecialization first next) :
    CutSpecializationOrder next.cutSpecializationRank first.cutSpecializationRank := by
  rcases step with old | restoration
  · rcases compositeCore_decreases_or_retags old with smaller | retag
    · exact .left _ _ (.left _ _ (.left _ _ smaller))
    · obtain ⟨tree, cuts, conversions⟩ := suppliedRetagPath_invariants (.single retag)
      have core : first.endpointReplayRank = next.endpointReplayRank := Prod.ext (Prod.ext (congrArg sizeOf tree) cuts) conversions
      have supplied := compatible_retag_annotations retag .supplied
      have goals := compatible_retag_annotations retag .conversionGoals
      have smaller : next.proof.skeleton.number < first.proof.skeleton.number := by
        cases retag with
        | atProof move =>
          exact move.decreases_skeleton (fun edge => by
            have actual : SuppliedUnitalStep _ _ := edge
            cases actual with
            | retag _ step => exact NativeJudgement.supplied_unital_decreases_skeleton _ step)
      unfold cutSpecializationRank
      rw [core, supplied, goals]
      exact .right _ smaller
  · have core := compatible_leaf_core_eq restoration
    rcases compatible_leaf_annotationDecrease restoration with fewer | ⟨same, fewer⟩
    · unfold cutSpecializationRank
      rw [core]
      exact .left _ _ (.left _ _ (.right _ fewer))
    · unfold cutSpecializationRank
      rw [core, same]
      exact .left _ _ (.right _ fewer)

theorem nativeWithCutSpecialization_stronglyNormalizing :
    WellFounded (fun next first : NativeCutProof s => NativeWithCutSpecialization first next) :=
  Subrelation.wf (fun step => nativeWithCutSpecialization_rank_lt step) (InvImage.wf cutSpecializationRank
    (Prod.lex (Prod.lex (Prod.lex (Prod.lex (Prod.lex Nat.lt_wfRel Nat.lt_wfRel) Nat.lt_wfRel) Nat.lt_wfRel)
      Nat.lt_wfRel) Nat.lt_wfRel).wf)

private theorem supplied_of_leaf_annotation_counts {A : Small c} {a : Section A} (proof : NativeJudgement true s a)
    (shape : proof.tree = .node .leaf []) (noCuts : proof.explicitCuts = 0) (noConversions : proof.conversionCount = 0)
    (oneSupplied : proof.identityAnnotationCount .supplied = 1) :
    ∃ form, proof = .supplied form a := by
  cases proof with
  | supplied form value => exact ⟨form, rfl⟩
  | «variable» => cases oneSupplied
  | substitute _ _ _ => simp only [NativeJudgement.explicitCuts] at noCuts; omega
  | convert _ _ _ => simp only [NativeJudgement.conversionCount] at noConversions; omega
  | _ => cases shape

private theorem supplied_join_in_specialization {first next : NativeCutProof s}
    (firstLeaf : ∃ form, first.proof = .supplied form first.member)
    (nextLeaf : ∃ form, next.proof = .supplied form next.member)
    (same : first.inferredMember.unital = next.inferredMember.unital) : ReductionJoin NativeWithCutSpecialization first next := by
  cases first with
  | mk firstType firstValue firstProof =>
    cases next with
    | mk nextType nextValue nextProof =>
      obtain ⟨firstForm, firstExact⟩ := firstLeaf
      obtain ⟨nextForm, nextExact⟩ := nextLeaf
      change FormationCompiler.Derivation c firstType at firstForm
      change FormationCompiler.Derivation c nextType at nextForm
      change firstProof = .supplied firstForm firstValue at firstExact
      change nextProof = .supplied nextForm nextValue at nextExact
      subst firstProof
      subst nextProof
      obtain ⟨joined, fromFirst, fromNext⟩ :=
        (nativeWithSuppliedUnitalCuts_leaf_join_iff firstForm nextForm firstValue nextValue).mpr same
      exact ⟨joined, fromFirst.lift id (fun step => .single (.inl (.inl (.inl (.inl step))))),
        fromNext.lift id (fun step => .single (.inl (.inl (.inl (.inl step)))))⟩

/-- The actual mixed peak between native identity-cut erasure and
structural execution joins for every cut-free operand. This covers
variables and chains of conversions as well as every non-leaf rule. -/
theorem nativeIdentity_structural_join_all {A : Small c} {a : Section A} (proof : NativeJudgement false s a)
    (code : MixedSubstitution.Code c s (Map.identityMap c)) :
    let plain := packedCutFree proof
    ReductionJoin NativeWithCutSpecialization plain (plain.structuralSpecialization s (Map.identityMap c)) := by
  intro plain
  by_cases leaf : proof.tree = .node .leaf []
  · have zero := (NativeJudgement.specializationOverhead_zero_iff_leaf _).mpr leaf
    by_cases restores : proof.allowCuts.identityAnnotationCount .supplied = 0 ∨ 0 < proof.allowCuts.conversionCount
    · exact ⟨plain, .refl _, .single (LeafSpecializationCoherence.witnessed proof zero restores (.refl _)).contextual⟩
    · have noConversions : proof.allowCuts.conversionCount = 0 := by omega
      have plainTree : plain.proof.tree = .node .leaf [] := by
        change proof.allowCuts.tree = _
        rw [← NativeJudgement.eliminate_tree proof.allowCuts, NativeJudgement.allowCuts_eliminate]
        exact leaf
      have stats := packedSpecialization_leaf_stats plain s (Map.identityMap c) plainTree
      have suppliedCount := (proof.zeroOverhead_specialization_annotations zero s (Map.identityMap c)).1
      have oneSupplied : proof.allowCuts.identityAnnotationCount .supplied = 1 := by omega
      have movedTree := (plain.structuralSpecialization_tree s (Map.identityMap c)).trans plainTree
      have movedCounts := stats.2.1
      change _ = proof.allowCuts.normalizeCuts.allowCuts.conversionCount at movedCounts
      rw [NativeJudgement.normalizeCuts_allowCuts, noConversions] at movedCounts
      apply supplied_join_in_specialization
      · exact supplied_of_leaf_annotation_counts _ plainTree (NativeJudgement.allowCuts_count _) noConversions oneSupplied
      · exact supplied_of_leaf_annotation_counts _ movedTree (NativeJudgement.allowCuts_count _) movedCounts stats.1
      · rw [structuralSpecialization_inferred]
        exact plain.inferredMember.unital_pull_identity.symm
  · obtain ⟨_, _, common, left, right⟩ := nativeIdentity_structural_join_of_nonleaf proof leaf code
    exact ⟨common, left.lift id (fun step => .single (.inl (.inl (.inl step)))),
      right.lift id (fun step => .single (.inl (.inl (.inl step))))⟩

/-- Adjacent typed-cut fusion and staged structural execution join
for every native operand, also when the operand has existing cuts.
The zero-overhead case keeps or coherently transports its leaf data. -/
theorem nativeComposite_structural_join_all {old middle : Presheaf.{0}} {source : Telescope old k}
    (body : NativeCutProof source) (intermediate : Telescope middle l) (target : Telescope c n)
    {firstMap : Map middle old} {nextMap : Map c middle}
    (first : MixedSubstitution.Code middle source firstMap) (next : MixedSubstitution.Code c intermediate nextMap) :
    ReductionJoin NativeWithCutSpecialization (body.stagedStructuralSpecialization intermediate target firstMap nextMap)
      (body.structuralSpecialization target (nextMap.thenMap firstMap)) := by
  by_cases leaf : body.proof.tree = .node .leaf []
  · let direct := body.structuralSpecialization target (nextMap.thenMap firstMap)
    by_cases hasConversions : 0 < direct.proof.conversionCount
    · exact ⟨_, .single (LeafSpecializationCoherence.composite body intermediate first next leaf hasConversions (.refl _)).contextual,
        .refl _⟩
    · obtain ⟨stagedLeaves, directLeaves, conversions, _⟩ := staged_leaf_stats body intermediate target firstMap nextMap leaf
      have noDirect : direct.proof.conversionCount = 0 := by omega
      have directTree := (body.structuralSpecialization_tree target (nextMap.thenMap firstMap)).trans leaf
      have stagedTree := ((body.structuralSpecialization intermediate firstMap).structuralSpecialization_tree target nextMap).trans
        ((body.structuralSpecialization_tree intermediate firstMap).trans leaf)
      apply supplied_join_in_specialization
      · exact supplied_of_leaf_annotation_counts _ stagedTree (NativeJudgement.allowCuts_count _) (conversions.trans noDirect) stagedLeaves
      · exact supplied_of_leaf_annotation_counts _ directTree (NativeJudgement.allowCuts_count _) noDirect directLeaves
      · exact stagedStructuralSpecialization_unital_eq body intermediate target firstMap nextMap
  · obtain ⟨common, left, right⟩ := nativeComposite_structural_join_of_nonleaf body intermediate target first next leaf
    exact ⟨common, left.lift id (fun step => .single (.inl step)), right.lift id (fun step => .single (.inl step))⟩

theorem leafSpecialization_retag_peak {first retagged result : NativeCutProof s}
    (move : LeafSpecializationCoherence first result) (retag : Compatible suppliedUnitalRoots.align first retagged) :
    ReductionJoin NativeWithCutSpecialization result retagged :=
  ⟨_, .refl _, .single ((move.after_retag retag).contextual)⟩

private theorem leafSpecialization_root_span {first next : NativeCutProof s} (edge : LeafSpecializationCoherence first next) :
    ∃ origin, ReductionPath (Compatible administrativePackedRoots) origin first ∧
      ReductionPath (Compatible administrativePackedRoots) origin next := by
  have packed {left right : NativeCutProof s} (path : ReductionPath NativeWithAdministrativeCoherence left right) :
      ReductionPath (Compatible administrativePackedRoots) left right :=
    path.lift id (fun step => .single (nativeWithAdministrativeCoherence_iff_compatible.mp step))
  have retag {left right : NativeCutProof s} (path : ReductionPath (Compatible suppliedUnitalRoots.align) left right) :
      ReductionPath NativeWithAdministrativeCoherence left right :=
    path.lift id (fun step => .single (.inl (.inl (.inr step))))
  cases edge with
  | witnessed proof leaf restores prior =>
    let body := packedCutFree proof
    let code := MixedSubstitution.Code.factor s (Map.identityMap c)
    let origin := body.underSubstitution s code
    have toMoved : ReductionPath NativeWithAdministrativeCoherence origin (body.structuralSpecialization s (Map.identityMap c)) :=
      (body.structuralSpecialization_reaches s code).lift id (fun step => .single (.inl (.inl (.inl (.inl (.inl step))))))
    have toOriginal : NativeWithAdministrativeCoherence origin body :=
      .inl (.inl (.inl (.inr (LiteralNativeUnitalCut.eraseIdentity body code).compatible)))
    exact ⟨origin, packed (toMoved.trans (retag prior)), packed (.single toOriginal)⟩
  | composite body mid first next leaf conversions prior =>
    have schedules := nativeComposite_structural_schedules body mid s first next
    exact ⟨_, packed (schedules.1.trans (retag prior)), packed schedules.2⟩

private theorem cutSpecialization_expands {first next : NativeCutProof s} (edge : NativeWithCutSpecialization first next) :
    SymmetricConversion NativeWithAdministrativeCoherence first next := by
  rcases edge with old | leaf
  · exact nativeWithCompositeSpecialization_conversion_iff.mp (.single (.inl old))
  · obtain ⟨_, firstPath, nextPath⟩ := leafSpecializationRoots.lift_root_span_of_unital
      (fun step => nativeWithAdministrativeCoherence_preserves_unital (nativeWithAdministrativeCoherence_iff_compatible.mpr step))
      leafSpecialization_root_span leaf
    have oldPath {left right : NativeCutProof s} (path : ReductionPath (Compatible administrativePackedRoots) left right) :
        SymmetricConversion NativeWithAdministrativeCoherence left right :=
      SymmetricConversion.of_path (path.lift id (fun step => .single (nativeWithAdministrativeCoherence_iff_compatible.mpr step)))
    exact (oldPath firstPath).reverse.trans (oldPath nextPath)

/-- The two orientation repairs add no finite symmetric conversions.
The actual typed cuts supply a shared predecessor, and the witness
lifts through every dependent native proof context. -/
theorem nativeWithCutSpecialization_conversion_iff {first next : NativeCutProof s} :
    SymmetricConversion NativeWithCutSpecialization first next ↔ SymmetricConversion NativeWithAdministrativeCoherence first next := by
  constructor
  · intro path
    exact path.lift id (fun step => step.elim cutSpecialization_expands (fun reverse => (cutSpecialization_expands reverse).reverse))
  · intro path
    exact path.lift id (fun step => .single (step.imp (fun old => .inl (.inl old)) (fun old => .inl (.inl old))))

def cutSpecializationPackedRoots : NativeJudgement.RootRelation :=
  (administrativePackedRoots.union compositeSpecializationRoots.align).union leafSpecializationRoots.align

private theorem compatible_union_iff {first next : NativeCutProof s} {left right : NativeJudgement.RootRelation} :
    Compatible (left.union right) first next ↔ Compatible left first next ∨ Compatible right first next := by
  constructor
  · intro combined
    cases combined with
    | atProof move => exact move.splitUnion.imp Compatible.atProof Compatible.atProof
  · rintro (one | two)
    · exact one.weakenRoots Or.inl
    · exact two.weakenRoots Or.inr

theorem nativeWithCutSpecialization_iff_compatible {first next : NativeCutProof s} :
    NativeWithCutSpecialization first next ↔ Compatible cutSpecializationPackedRoots first next := by
  unfold cutSpecializationPackedRoots
  rw [compatible_union_iff, compatible_union_iff, ← nativeWithAdministrativeCoherence_iff_compatible]

/-- Both verified root joins insert into an arbitrary typed proof
premise whose frame is compatible with native contextual steps. -/
theorem cutSpecialization_join_underPremise {A : Small c} {value : Section A}
    {first next : NativeJudgement true s value}
    (join : ReductionJoin NativeWithCutSpecialization ⟨A, value, first⟩ ⟨A, value, next⟩)
    {targetContext : Presheaf.{0}} {target : Telescope targetContext k}
    {B : Small targetContext} {member : Section B}
    (plug : NativeJudgement true s value → NativeJudgement true target member)
    (frame : ∀ {left right}, NativeJudgement.CompatibleStep cutSpecializationPackedRoots left right →
      NativeJudgement.CompatibleStep cutSpecializationPackedRoots (plug left) (plug right)) :
    ReductionJoin NativeWithCutSpecialization ⟨B, member, plug first⟩ ⟨B, member, plug next⟩ := by
  have preserves {before after : NativeCutProof s} (path : ReductionPath NativeWithCutSpecialization before after) :
      before.inferredMember.unital = after.inferredMember.unital := by
    induction path with
    | refl => rfl
    | more move _ tail => exact (nativeWithCutSpecialization_preserves_unital move).trans tail
  obtain ⟨⟨type, sectionValue, common⟩, fromFirst, fromNext⟩ := join
  obtain ⟨types, sections, _⟩ := InferredMember.mk.inj (preserves fromFirst)
  change A = type at types
  subst type
  have exactValue : value = sectionValue := eq_of_heq sections
  subst sectionValue
  have lift {before after : NativeJudgement true s value}
      (path : ReductionPath NativeWithCutSpecialization ⟨A, value, before⟩ ⟨A, value, after⟩) :
      ReductionPath NativeWithCutSpecialization ⟨B, member, plug before⟩ ⟨B, member, plug after⟩ := by
    have typed := Compatible.path_atProof_iff.mp (path.lift id (fun move => .single
      (nativeWithCutSpecialization_iff_compatible.mp move)))
    exact ((typed.lift (NativeCutProof.mk B member ∘ plug) (fun edge => .single (Compatible.atProof (frame edge)))).lift id
      (fun edge => .single (nativeWithCutSpecialization_iff_compatible.mpr edge)))
  exact ⟨⟨B, member, plug common⟩, lift fromFirst, lift fromNext⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof
