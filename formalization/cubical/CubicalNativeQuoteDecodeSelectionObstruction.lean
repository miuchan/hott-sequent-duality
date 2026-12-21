import CubicalNativeTerminalConversionChains
import CubicalLexicalDirectCodeAscription
import CubicalCheckedCodeExposureCompletion

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open FormationCompiler (Derivation UnitalPullStep)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath ReductionJoin)
open NativeJudgement (CompatibleStep)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}

/-- A supplied formation is already fixed, and every retained conversion
has a literal non-pull target and no actual identity-erasure root. -/
def ExactTerminalConversionChain : {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} →
    {A : Small c} → {a : Section A} → NativeJudgement true s a → Prop
  | _, _, _, _, _, .supplied form _ => form.rootIsPull = false ∧ ∀ next, ¬ UnitalPullStep form next
  | _, _, scope, _, _, .convert goal iso child => goal.rootIsPull = false ∧
      (∀ next : NativeCutProof scope, ¬ IdentityErasure ⟨_, _, .convert goal iso child⟩ next) ∧
      ExactTerminalConversionChain child
  | _, _, _, _, _, _ => False

private theorem ExactTerminalConversionChain.stats {A : Small c} {a : Section A} {proof : NativeJudgement true s a}
    (quiet : ExactTerminalConversionChain proof) : proof.tree = .node .leaf [] ∧ proof.explicitCuts = 0 ∧
      proof.formation.rootIsPull = false := by
  induction proof with
  | supplied => exact ⟨rfl, rfl, quiet.1⟩
  | convert goal iso body ih =>
    obtain ⟨tree, cuts, _⟩ := ih quiet.2.2
    exact ⟨tree, cuts, quiet.1⟩
  | _ => exact quiet.elim

private def PulledGoal : {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} →
    {A : Small c} → {a : Section A} → NativeJudgement true s a → Prop
  | _, _, _, _, _, .convert goal _ _ => goal.rootIsPull = true
  | _, _, _, _, _, _ => False

private theorem quiet_noPulledGoal {A : Small c} {a : Section A} {proof : NativeJudgement true s a}
    (quiet : ExactTerminalConversionChain proof) : ¬ PulledGoal proof := by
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
    (quiet : ExactTerminalConversionChain first.proof) (empty : n = 0) : False := by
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

private theorem treeSize_atLeastLeaf (tree : NativeJudgement.RuleTree) :
    sizeOf (NativeJudgement.RuleTree.node .leaf []) ≤ sizeOf tree := by
  cases tree with
  | node rule children =>
    have listSize : 1 ≤ sizeOf children := by
      cases children <;> simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec] <;> omega
    have ruleSize : sizeOf rule = sizeOf NativeJudgement.Rule.leaf := by cases rule <;> rfl
    simp only [NativeJudgement.RuleTree.node.sizeOf_spec, List.nil.sizeOf_spec, ruleSize]
    omega

private theorem exactChain_noIdentityRoot {A : Small c} {a : Section A} {first : NativeJudgement true s a}
    (quiet : ExactTerminalConversionChain first) {next : NativeCutProof s}
    (erase : IdentityErasure ⟨A, a, first⟩ next) : False := by
  cases first with
  | supplied => exact (Compatible.identity_source_hasSameFormationConversion
      (identityPackedRoots.compatible erase erase.preserves_inferredMember)).elim
  | convert => exact quiet.2.1 _ erase
  | _ => exact quiet.elim

private theorem leaf_noDecreasingRoot {roots : NativeJudgement.RootRelation} (decrease : roots.DecreasesTree)
    {A : Small c} {a : Section A} {first next : NativeJudgement true s a} (head : first.tree = .node .leaf [])
    (move : roots.moves first next) : False := by
  have smaller := decrease move
  rw [head] at smaller
  exact (Nat.not_lt_of_ge (treeSize_atLeastLeaf next.tree)) smaller

private theorem quietRoot_terminal {A : Small c} {a : Section A} {first next : NativeJudgement true s a}
    (quiet : ExactTerminalConversionChain first) (empty : n = 0) (step : allFrameRetagPackedRoots.moves first next) : False := by
  obtain ⟨head, cuts, finalForm⟩ := quiet.stats
  rcases step with (((old | lambdaRepair) | introRepair) | allFrame)
  · rcases old with ((structural | ((((native | literal) | retag) | identity) | boundary)) | composite) | leaf
    · have actual : NativeJudgement.InnermostCutRoot first next := structural
      cases actual
      exact quiet.elim
    · rcases native with ((compute | erasure) | fusion)
      · exact leaf_noDecreasingRoot specializedBoundaryRoots_decreasesTree head compute
      · exact exactChain_noIdentityRoot quiet erasure
      · have actual : LiteralNativeCutFusion ⟨A, a, first⟩ ⟨A, a, next⟩ := fusion
        have rank := actual.rank.2
        change next.explicitCuts + 1 = first.explicitCuts at rank
        omega
    · have actual : LiteralNativeUnitalCut ⟨A, a, first⟩ ⟨A, a, next⟩ := literal
      have rank := actual.rank.2
      change next.explicitCuts + 1 = first.explicitCuts at rank
      omega
    · have actual : SuppliedUnitalStep ⟨A, a, first⟩ ⟨A, a, next⟩ := retag
      have excluded : ∀ {before after : NativeCutProof s}, SuppliedUnitalStep before after → ExactTerminalConversionChain before.proof → False := by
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
    · exact leaf_noDecreasingRoot boundaryHeadSpecialization_decreasesTree head boundary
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
    (move : CompatibleStep allFrameRetagPackedRoots first next) : ExactTerminalConversionChain first → n = 0 → False := by
  induction move with
  | root edge => exact fun quiet empty => quietRoot_terminal quiet empty edge
  | convert form iso move ih => exact fun quiet empty => ih quiet.2.2 empty
  | _ => exact fun quiet _ => quiet

/-- With no ordinary variables to restore, a quiet conversion chain
is terminal for the full native relation with all-frame retag transport. -/
theorem exactTerminalConversionChain_terminal {scope : Telescope c 0} {first : NativeCutProof scope}
    (quiet : ExactTerminalConversionChain first.proof) (next : NativeCutProof scope) : ¬ NativeWithAllFrameRetag first next := by
  intro move
  cases nativeWithAllFrameRetag_iff_compatible.mp move with
  | atProof edge => exact quietCompatible_terminal edge quiet rfl

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.QuoteDecodeSelection

open FormationCompiler (Derivation UnitalPullStep)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin ReductionPath)
open NativeCutProof (IdentityErasure NativeWithAllFrameRetag TerminalConversionChain ExactTerminalConversionChain ofReading)
open PresheafNat (terminal fibrantNat)

private abbrev scope := Telescope.empty terminal
private abbrev decls := VariableDeclarations.default scope
private def natural : Lexical.TypeReading terminal := ⟨⟨fibrantNat, .given fibrantNat⟩, none⟩
private def code : Reading terminal := .fromFormation natural
private def numeral : Section fibrantNat :=
  ⟨⟨fun point => ⟨point, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def exchange : Nat → Nat
  | 0 => 1
  | 1 => 0
  | value + 2 => value + 2

private theorem exchange_twice (value : Nat) : exchange (exchange value) = value := by
  cases value with
  | zero => rfl
  | succ value => cases value <;> rfl

private def exchangeMap : FamilyMap fibrantNat.family.projection fibrantNat.family.projection (Map.identityMap terminal) where
  value := ⟨fun value => ⟨value.1, exchange value.2⟩, fun _ _ => rfl⟩
  over _ := rfl

private def exchangeIso : FibrantIso fibrantNat fibrantNat where
  forward := exchangeMap
  backward := exchangeMap
  backward_forward value := Sigma.ext rfl (heq_of_eq (exchange_twice value.2))
  forward_backward value := Sigma.ext rfl (heq_of_eq (exchange_twice value.2))
  forward_preserves := by intro d box allowed; rfl
  backward_preserves := by intro d box allowed; rfl

private theorem exchange_ne_identity : exchangeIso ≠ FibrantIso.identity fibrantNat := by
  intro equal
  have witness := congrArg (fun iso : FibrantIso fibrantNat fibrantNat => (iso.forward.value.apply (d := 0) ⟨(), (0 : Nat)⟩).2) equal
  cases (show 1 = 0 from witness)

private theorem exchange_fixes_numeral : DependentPiSigma.convert exchangeIso numeral = numeral := by
  exact section_eq_of_member (Map.equal_of_apply_eq fun _ => rfl)

private def isDecode {c : Presheaf.{0}} {type : Small c} : Derivation c type → Bool
  | .universeTerm _ => true
  | _ => false

private def requirement : Bool → ConversionRequirement
  | false => ⟨⟨terminal, fibrantNat, fibrantNat, natural.expected.form, natural.expected.form⟩, exchangeIso⟩
  | true => ⟨⟨terminal, fibrantNat, code.asType.type, natural.expected.form, code.asType.form⟩, decodedTarget code exchangeIso⟩

private theorem requirements_distinct : (requirement false).key ≠ (requirement true).key := by
  intro same
  have tag := congrArg (fun key : ConversionKey => isDecode key.target) same
  cases (show false = true from tag)

private theorem requests_coherent : ConversionRequirement.Coherent requirement := by
  intro first next same
  cases first <;> cases next
  · rfl
  · exact (requirements_distinct same).elim
  · exact (requirements_distinct same.symm).elim
  · rfl

private def absent : Conversions := ⟨fun _ _ => none⟩

private noncomputable def registry : Conversions := ConversionRequirement.install requirement absent

private theorem chosen (direct : Bool) : registry.readKey (requirement direct).key = some (requirement direct).answer :=
  ConversionRequirement.install_satisfies requirement absent requests_coherent direct

private def supplied {n : Nat} (localScope : Telescope terminal n) : SurfaceReading localScope :=
  .ofDecorated (.given natural.expected.form numeral)

private noncomputable def host : Host where
  lexical := {
    conversions := registry
    typeName {c} {_} _ _ := by
      classical
      exact if same : c = terminal then some (same.symm ▸ natural.expected) else none
    termName {c} {_} localScope _ := by
      classical
      by_cases same : c = terminal
      · subst c
        exact some (supplied localScope)
      · exact none
    pathHead _ := none
    pathBoundary _ := none
    glueBoundary _ := none
    kanBoundary _ _ := none }
  name _ _ := none
  meaning _ _ _ := none
  extension {_} {_} _ {_} {_} _ _ := none

private abbrev written : Expr .code 0 scope.dimensionCount := .quote (.name 0)
private abbrev operand : CutSource scope decls := .name 7
private abbrev builtSource : CutSource scope decls := .ascribeBuiltCode written operand
private abbrev exposedSource : CutSource scope decls := .ascribeBuilt (.decode written) operand

private theorem formed : Forms host scope decls written code :=
  .quote (.typeName (by classical simp [host, natural]))

private theorem operandAt : Derives host operand (supplied scope) :=
  .name (by classical simp [host])

private theorem exposure : CodeAscriptionExposureRoot host builtSource exposedSource :=
  .expose formed operandAt (chosen false) (chosen true)

private def innerChecked : SurfaceAt scope code.formed.expected.form :=
  ⟨_, .convert code.formed.expected.form exchangeIso (supplied scope).term, rfl⟩

private def decodedChecked : SurfaceAt scope code.asType.form :=
  ⟨_, .convert code.asType.form (decodedTarget code exchangeIso) (supplied scope).term, rfl⟩

private def builtRead : SurfaceReading scope := .ofDecorated (code.atDecodedFormation innerChecked).term
private def exposedRead : SurfaceReading scope := .ofDecorated decodedChecked.term

private theorem checkedBuilt : Derives host builtSource builtRead :=
  .ascribeBuiltCode formed operandAt ((supplied scope).coerce_exact registry _ innerChecked |>.mpr
    ⟨exchangeIso, chosen false, rfl⟩)

private theorem checkedExposed : Derives host exposedSource exposedRead :=
  .ascribeBuilt (.decode formed) operandAt ((supplied scope).coerce_exact registry _ decodedChecked |>.mpr
    ⟨decodedTarget code exchangeIso, chosen true, rfl⟩)

private theorem exact_same_read : builtRead.inferredMember = exposedRead.inferredMember := by
  obtain ⟨actual⟩ := exposure.exact
  rw [sameReading checkedBuilt actual.sourceAt, sameReading checkedExposed actual.targetAt]
  exact actual.reads

private def headIdentity {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A} :
    NativeJudgement true s a → Prop
  | .convert (before := before) _ iso _ => HEq iso (FibrantIso.identity before)
  | _ => False

private def headSameFormation {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A} :
    NativeJudgement true s a → Prop
  | .convert (before := before) goal _ child => (⟨A, goal⟩ : ExpectedType c) = ⟨before, child.formation⟩
  | _ => False

private theorem identity_hasMarkers {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {first next : NativeCutProof s}
    (erase : IdentityErasure first next) : headIdentity first.proof ∧ headSameFormation first.proof := by
  cases erase
  exact ⟨HEq.rfl, rfl⟩

private theorem supplied_chain : ExactTerminalConversionChain (ofReading (supplied scope)).proof := by
  refine ⟨rfl, ?_⟩
  exact UnitalPullStep.unital_terminal (.given fibrantNat)

private theorem checked_inner_chain : ExactTerminalConversionChain (ofReading (.ofDecorated innerChecked.term)).proof := by
  refine ⟨rfl, ?_, supplied_chain⟩
  intro next erase
  exact exchange_ne_identity (eq_of_heq (identity_hasMarkers erase).1)

private theorem built_chain : ExactTerminalConversionChain (ofReading builtRead).proof := by
  refine ⟨rfl, ?_, checked_inner_chain⟩
  intro next erase
  have marked := (identity_hasMarkers erase).2
  change (⟨code.asType.type, code.asType.form⟩ : ExpectedType terminal) = ⟨fibrantNat, natural.expected.form⟩ at marked
  have tag := congrArg (fun expected : ExpectedType terminal => isDecode expected.form) marked
  cases (show true = false from tag)

private theorem exposed_chain : ExactTerminalConversionChain (ofReading exposedRead).proof := by
  refine ⟨rfl, ?_, supplied_chain⟩
  intro next erase
  have marked := (identity_hasMarkers erase).2
  change (⟨code.asType.type, code.asType.form⟩ : ExpectedType terminal) = ⟨fibrantNat, natural.expected.form⟩ at marked
  have tag := congrArg (fun expected : ExpectedType terminal => isDecode expected.form) marked
  cases (show true = false from tag)

private theorem built_observes_numeral : builtRead.inferredMember =
    ⟨code.asType.type, cast (congrArg Section code.decodes.symm) numeral, code.asType.form⟩ := by
  change InferredMember.mk _ (code.atDecodedFormation innerChecked).member code.asType.form = _
  apply congrArg (fun member => InferredMember.mk _ member code.asType.form)
  rw [code.atDecodedFormation_member]
  exact congrArg (cast (congrArg Section code.decodes.symm)) exchange_fixes_numeral

private theorem expected_nonjoin : ¬ ReductionJoin NativeWithAllFrameRetag (ofReading builtRead) (ofReading exposedRead) := by
  rintro ⟨join, fromBuilt, fromExposed⟩
  have same := (fromBuilt.eq_of_normal (NativeCutProof.exactTerminalConversionChain_terminal built_chain)).trans
    (fromExposed.eq_of_normal (NativeCutProof.exactTerminalConversionChain_terminal exposed_chain)).symm
  have counts := congrArg (fun proof : NativeCutProof scope => proof.proof.conversionCount) same
  cases (show 2 = 1 from counts)

/-- The literal code-exposure rule uses the actual selected nonidentity
map and its exact decode transport. Both checks use one registry and
have the same inferred result. Their two native proof chains are already
terminal, so no directed native common reduct realizes this written step. -/
theorem checked_quote_decode_native_nonjoinable :
    ∃ (host : Host) (built exposed : CutSource scope decls) (before after : SurfaceReading scope),
      CodeAscriptionExposureRoot host built exposed ∧ Derives host built before ∧ Derives host exposed after ∧
      before.inferredMember = after.inferredMember ∧
      before.inferredMember = ⟨code.asType.type, cast (congrArg Section code.decodes.symm) numeral, code.asType.form⟩ ∧
      ¬ ReductionJoin NativeWithAllFrameRetag (ofReading before) (ofReading after) :=
  ⟨host, builtSource, exposedSource, builtRead, exposedRead, exposure, checkedBuilt, checkedExposed, exact_same_read,
    built_observes_numeral, expected_nonjoin⟩

/-- Any exact initial native traces of the two accepted written terms
are already their literal elaborations, since the terms have no cuts. -/
theorem checked_quote_decode_exact_traces_nonjoinable :
    ∃ (host : Host) (built exposed : CutSource scope decls) (before after : SurfaceReading scope),
      CodeAscriptionExposureRoot host built exposed ∧ Derives host built before ∧ Derives host exposed after ∧
      before.inferredMember = after.inferredMember ∧
      ∀ (left : ExactNativeTrace before built.explicitCuts) (right : ExactNativeTrace after exposed.explicitCuts),
        ¬ ReductionJoin NativeWithAllFrameRetag left.atProof right.atProof := by
  refine ⟨host, builtSource, exposedSource, builtRead, exposedRead, exposure, checkedBuilt, checkedExposed, exact_same_read, ?_⟩
  intro left right
  rw [left.atProof_of_zeroCuts rfl, right.atProof_of_zeroCuts rfl]
  exact expected_nonjoin

private abbrev canonicalSource : CutSource scope decls := .ascribeBuilt (.name 0) operand

private theorem canonicalSource_terminal :
    ∀ next, ¬ ContextStep geometricUnitalRoots canonicalSource next := by
  intro next move
  exact Nat.not_lt_zero _ move.geometric_unital_decreases_cuts

private theorem canonicalSource_eliminates :
    ∃ read, eliminateUnital host canonicalSource = some read := by
  have atType : infer host scope decls (.name (kind := .formation) 0) = some natural :=
    (Forms.typeName (by classical simp [host, natural])).accepts
  have atOperand : host.lexical.termName scope 7 = some (supplied scope) := by
    classical
    simp [host]
  let body := unitalReading (supplied scope)
  let chosenRead : SurfaceAt scope natural.expected.form :=
    ⟨_, .convert natural.expected.form exchangeIso body.term, rfl⟩
  have selected : body.coerce host.lexical.conversions natural.expected.form = some chosenRead :=
    (body.coerce_exact _ _ chosenRead).mpr ⟨exchangeIso, chosen false, rfl⟩
  refine ⟨unitalReading (.ofDecorated chosenRead.term), ?_⟩
  change eliminateWith host unitalReading canonicalSource = some _
  simp only [eliminateWith, atType, atOperand, Option.bind_some, Option.map_some, Option.bind_eq_bind, Option.pure_def]
  change ((body.coerce host.lexical.conversions natural.expected.form).bind
    (fun checked => some (SurfaceReading.ofDecorated checked.term))).map unitalReading = _
  rw [selected]
  rfl

/-- The same host accepts the two original scripts in the canonical
code-presentation compiler, and both emit literally the same proof.
This is a change to the checking presentation verified separately
from the failure of directed joining for the original emissions. -/
theorem checked_quote_decode_canonical_emission :
    ∃ read, eliminateCanonicalExposure host (scriptClass builtSource) = some read ∧
      eliminateCanonicalExposure host (scriptClass exposedSource) = some read := by
  have reached : canonicalUnitalClass (scriptClass canonicalSource) = scriptClass canonicalSource :=
    (canonicalUnitalClass_unique (.refl _) ((unitalClass_terminal_iff_noGeometricStep canonicalSource).mpr
      canonicalSource_terminal)).symm
  obtain ⟨read, accepted⟩ := canonicalSource_eliminates
  have built : eliminateCanonicalExposure host (scriptClass builtSource) = some read := by
    change eliminateUnitalClass host (canonicalUnitalClass (scriptClass canonicalSource)) = some read
    rw [reached]
    exact accepted
  have move : QuotientScriptStep (checkedCodeExposureRules host) (scriptClass builtSource) (scriptClass exposedSource) :=
    ⟨_, _, .root (.inr exposure), rfl, rfl⟩
  exact ⟨read, built, (eliminateCanonicalExposure_step host move).symm.trans built⟩


end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.QuoteDecodeSelection
