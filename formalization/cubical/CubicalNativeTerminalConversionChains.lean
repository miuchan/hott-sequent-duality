import CubicalNativeAllFrameRetagTransport

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open FormationCompiler (Derivation UnitalPullStep)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath ReductionJoin)
open NativeJudgement (CompatibleStep)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}

/-- A supplied formation is already fixed, and every retained conversion
has a literal non-pull target distinct from its premise's formation. -/
def TerminalConversionChain : {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} →
    {A : Small c} → {a : Section A} → NativeJudgement true s a → Prop
  | _, _, _, _, _, .supplied form _ => form.rootIsPull = false ∧ ∀ next, ¬ UnitalPullStep form next
  | _, _, _, A, _, .convert goal _ child => goal.rootIsPull = false ∧
      (⟨A, goal⟩ : ExpectedType _) ≠ ⟨_, child.formation⟩ ∧ TerminalConversionChain child
  | _, _, _, _, _, _ => False

private theorem TerminalConversionChain.stats {A : Small c} {a : Section A} {proof : NativeJudgement true s a}
    (quiet : TerminalConversionChain proof) : proof.tree = .node .leaf [] ∧ proof.explicitCuts = 0 ∧
      proof.formation.rootIsPull = false ∧ ¬ hasSameFormationConversion proof := by
  induction proof with
  | supplied => exact ⟨rfl, rfl, quiet.1, id⟩
  | convert goal iso body ih =>
    obtain ⟨tree, cuts, _, noSame⟩ := ih quiet.2.2
    exact ⟨tree, cuts, quiet.1, fun contrary => contrary.elim quiet.2.1 noSame⟩
  | _ => exact quiet.elim

private def PulledGoal : {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} →
    {A : Small c} → {a : Section A} → NativeJudgement true s a → Prop
  | _, _, _, _, _, .convert goal _ _ => goal.rootIsPull = true
  | _, _, _, _, _, _ => False

private theorem quiet_noPulledGoal {A : Small c} {a : Section A} {proof : NativeJudgement true s a}
    (quiet : TerminalConversionChain proof) : ¬ PulledGoal proof := by
  intro pulled
  cases proof with
  | convert => exact Bool.noConfusion (quiet.1.symm.trans pulled)
  | _ => exact pulled.elim

private theorem PulledGoal.cast {A : Small c} {a b : Section A} (same : a = b)
    (proof : NativeJudgement false s a) (pulled : PulledGoal proof.allowCuts) :
    PulledGoal (same ▸ proof : NativeJudgement false s b).allowCuts := by
  cases same
  exact pulled

private theorem PulledGoal.retag_step {first next : NativeCutProof s} (retag : Compatible suppliedUnitalRoots.align first next)
    (pulled : PulledGoal first.proof) : PulledGoal next.proof := by
  cases retag with
  | atProof moved =>
    cases moved with
    | root edge =>
      have actual : SuppliedUnitalStep _ _ := edge
      cases actual
      exact pulled.elim
    | convert => exact pulled
    | _ => exact pulled.elim

private theorem PulledGoal.retag_path {first next : NativeCutProof s}
    (retag : ReductionPath (Compatible suppliedUnitalRoots.align) first next)
    (pulled : PulledGoal first.proof) : PulledGoal next.proof := by
  induction retag with
  | refl => exact pulled
  | more edge _ tail => exact tail (pulled.retag_step edge)

private theorem leaf_eliminateAlong_pulls {old : Presheaf.{0}} {site : Telescope old k} {A : Small old} {a : Section A}
    (proof : NativeJudgement false site a) (leaf : proof.tree = .node .leaf []) (change : Map c old)
    (nonzero : 0 < (proof.eliminateAlong s change).allowCuts.conversionCount) :
    PulledGoal (proof.eliminateAlong s change).allowCuts := by
  cases proof with
  | supplied | «variable» => exact (Nat.lt_irrefl 0 nonzero).elim
  | convert =>
    simp only [NativeJudgement.eliminateAlong]
    apply PulledGoal.cast
    rfl
  | substitute impossible => cases impossible
  | _ => cases leaf

private theorem leaf_specialization_pulls {old : Presheaf.{0}} {source : Telescope old k}
    (proof : NativeCutProof source) (leaf : proof.proof.tree = .node .leaf []) (change : Map c old)
    (hasConv : 0 < (proof.structuralSpecialization s change).proof.conversionCount) :
    PulledGoal (proof.structuralSpecialization s change).proof := by
  have source : proof.proof.normalizeCuts.tree = .node .leaf [] := (NativeJudgement.normalizeCuts_tree _).trans leaf
  exact leaf_eliminateAlong_pulls proof.proof.normalizeCuts source change hasConv

private theorem nonempty_leaf_conversion {s : Telescope c 0} {A : Small c} {a : Section A} (proof : NativeJudgement false s a)
    (leaf : proof.tree = .node .leaf []) (restores : proof.allowCuts.identityAnnotationCount .supplied = 0 ∨ 0 < proof.allowCuts.conversionCount) :
    0 < proof.allowCuts.conversionCount := by
  rcases restores with noSupplied | positive
  · cases proof with
    | supplied => cases (show 1 = 0 from noSupplied)
    | «variable» _ i => exact i.elim0
    | convert => exact Nat.zero_lt_succ _
    | substitute impossible => cases impossible
    | _ => cases leaf
  · exact positive

private theorem leaf_restore_excluded {first next : NativeCutProof s} (move : LeafSpecializationCoherence first next)
    (quiet : TerminalConversionChain first.proof) (empty : n = 0) : False := by
  subst n
  cases move with
  | witnessed proof overhead restores prior =>
    have leaf := (NativeJudgement.specializationOverhead_zero_iff_leaf proof).mp overhead
    have positive := nonempty_leaf_conversion proof leaf restores
    have pulled : PulledGoal ((packedCutFree proof).structuralSpecialization s (Map.identityMap c)).proof := by
      change PulledGoal (proof.allowCuts.normalizeCuts.eliminateAlong s (Map.identityMap c)).allowCuts
      rw [NativeJudgement.normalizeCuts_allowCuts]
      apply leaf_eliminateAlong_pulls proof leaf
      rw [NativeJudgement.eliminateAlong_conversionCount]
      omega
    exact quiet_noPulledGoal quiet (pulled.retag_path prior)
  | @composite old mid k l source body middle firstMap nextMap firstCode nextCode leaf positive start prior =>
    have unchanged := (suppliedRetagPath_invariants prior).2.2
    have ranks := (LeafSpecializationCoherence.composite body middle firstCode nextCode leaf positive prior).core_invariants.2.2
    have stages : 0 < ((body.stagedStructuralSpecialization middle s firstMap nextMap).proof.conversionCount) := by
      rw [unchanged, ranks]
      exact positive
    have localLeaf := (body.structuralSpecialization_tree middle firstMap).trans leaf
    have pulled := leaf_specialization_pulls (body.structuralSpecialization middle firstMap) localLeaf nextMap stages
    exact quiet_noPulledGoal quiet (pulled.retag_path prior)

private theorem specialization_rootPull {old : Presheaf.{0}} {source : Telescope old k}
    (input : NativeCutProof source) (change : Map c old) : (input.structuralSpecialization s change).proof.formation.rootIsPull = true := by
  exact congrArg (fun observed : InferredMember c => observed.formation.rootIsPull)
    (input.structuralSpecialization_inferred s change)

private theorem cutFreePacked_tree {A : Small c} {a : Section A} (proof : NativeJudgement false s a) :
    (packedCutFree proof).proof.tree = proof.tree := by
  change proof.allowCuts.tree = proof.tree
  rw [← NativeJudgement.eliminate_tree proof.allowCuts, NativeJudgement.allowCuts_eliminate]

private theorem quietRoot_terminal {A : Small c} {a : Section A} {first next : NativeJudgement true s a}
    (quiet : TerminalConversionChain first) (empty : n = 0) (step : allFrameRetagPackedRoots.moves first next) : False := by
  obtain ⟨head, cuts, finalForm, noIdentity⟩ := quiet.stats
  rcases step with (((old | lambdaRepair) | introRepair) | allFrame)
  · rcases old with ((structural | ((((native | literal) | retag) | identity) | boundary)) | composite) | leaf
    · have actual : NativeJudgement.InnermostCutRoot first next := structural
      cases actual
      exact quiet.elim
    · rcases native with ((compute | erasure) | fusion)
      · exact terminalWithIdentity_of_leaf specializedBoundaryRoots_decreasesTree cuts head noIdentity _
          (.inl (.inr (.atProof (.root compute))))
      · exact noIdentity (Compatible.identity_source_hasSameFormationConversion (.atProof (.root erasure)))
      · have actual : LiteralNativeCutFusion ⟨A, a, first⟩ ⟨A, a, next⟩ := fusion
        have rank := actual.rank.2
        change next.explicitCuts + 1 = first.explicitCuts at rank
        omega
    · have actual : LiteralNativeUnitalCut ⟨A, a, first⟩ ⟨A, a, next⟩ := literal
      have rank := actual.rank.2
      change next.explicitCuts + 1 = first.explicitCuts at rank
      omega
    · have actual : SuppliedUnitalStep ⟨A, a, first⟩ ⟨A, a, next⟩ := retag
      have excluded : ∀ {before after : NativeCutProof s}, SuppliedUnitalStep before after → TerminalConversionChain before.proof → False := by
        intro _ _ edge terminal
        cases edge with
        | retag _ contraction => exact terminal.2 _ contraction
      exact excluded actual quiet
    · have actual : IdentitySpecializationCoherence ⟨A, a, first⟩ ⟨A, a, next⟩ := identity
      have excluded : ∀ {before after : NativeCutProof s}, IdentitySpecializationCoherence before after →
          before.proof.tree = .node .leaf [] → False := by
        intro _ _ edge leaf
        cases edge with
        | witnessed proof overhead prior =>
          rw [← (suppliedRetagPath_invariants prior).1, structuralSpecialization_tree, cutFreePacked_tree] at leaf
          have zero := (NativeJudgement.specializationOverhead_zero_iff_leaf proof).mpr leaf
          omega
      exact excluded actual head
    · exact terminalWithIdentity_of_leaf boundaryHeadSpecialization_decreasesTree cuts head noIdentity _
        (.inl (.inr (.atProof (.root boundary))))
    · have actual : CompositeSpecializationCoherence ⟨A, a, first⟩ ⟨A, a, next⟩ := composite
      have excluded : ∀ {before after : NativeCutProof s}, CompositeSpecializationCoherence before after →
          before.proof.tree = .node .leaf [] → False := by
        intro _ _ edge leaf
        cases edge with
        | witnessed intermediate body firstCode nextCode nonleaf prior =>
          rw [← (suppliedRetagPath_invariants prior).1, stagedStructuralSpecialization,
            structuralSpecialization_tree, structuralSpecialization_tree] at leaf
          exact nonleaf leaf
      exact excluded actual head
    · exact leaf_restore_excluded leaf quiet empty
  · have actual : ForeignLambdaRetag ⟨A, a, first⟩ ⟨A, a, next⟩ := lambdaRepair
    have excluded : ∀ {before after : NativeCutProof s}, ForeignLambdaRetag before after →
        before.proof.tree = .node .leaf [] → False := by
      intro _ _ edge leaf
      cases edge with
      | witnessed head tag value code foreign prior =>
        rw [← (suppliedRetagPath_invariants prior).1, structuralSpecialization_tree] at leaf
        cases leaf
    exact excluded actual head
  · have actual : IntroductionRetagTransport ⟨A, a, first⟩ ⟨A, a, next⟩ := introRepair
    have excluded : ∀ {before after : NativeCutProof s}, IntroductionRetagTransport before after →
        before.proof.tree = .node .leaf [] → False := by
      intro _ _ edge leaf
      cases edge with
      | witnessed move nonleaf code prior =>
        rw [← (suppliedRetagPath_invariants prior).1, structuralSpecialization_tree, cutFreePacked_tree] at leaf
        exact nonleaf leaf
    exact excluded actual head
  · have actual : AllFrameRetagTransport ⟨A, a, first⟩ ⟨A, a, next⟩ := allFrame
    have excluded : ∀ {before after : NativeCutProof s}, AllFrameRetagTransport before after →
        before.proof.formation.rootIsPull = false → False := by
      intro _ _ edge noPull
      cases edge with
      | witnessed retag code => exact Bool.noConfusion (noPull.symm.trans (specialization_rootPull _ _))
    exact excluded actual finalForm

private theorem quietCompatible_terminal {A : Small c} {a : Section A} {first next : NativeJudgement true s a}
    (move : CompatibleStep allFrameRetagPackedRoots first next) : TerminalConversionChain first → n = 0 → False := by
  induction move with
  | root edge => exact fun quiet empty => quietRoot_terminal quiet empty edge
  | convert form iso move ih => exact fun quiet empty => ih quiet.2.2 empty
  | _ => exact fun quiet _ => quiet

/-- With no ordinary variables to restore, a quiet conversion chain
is terminal for the full native relation with all-frame retag transport. -/
theorem terminalConversionChain_terminal {scope : Telescope c 0} {first : NativeCutProof scope}
    (quiet : TerminalConversionChain first.proof) (next : NativeCutProof scope) : ¬ NativeWithAllFrameRetag first next := by
  intro move
  cases nativeWithAllFrameRetag_iff_compatible.mp move with
  | atProof edge => exact quietCompatible_terminal edge quiet rfl

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof
