import CubicalNativeIntroductionRetagTransport

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open FormationCompiler (Derivation UnitalPullStep)
open SimpleFunctions (ReductionJoin ReductionPath)
open ScheduledRussellProducts (Small)
open NativeJudgement (RuleTree Rule CompatibleStep)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}

private def ExternalPull : {c : Presheaf.{0}} → {A : Small c} → Derivation c A → Prop
  | c, _, @Derivation.pull old _ _ _ _ => old ≠ c
  | _, _, _ => False

private theorem ExternalPull.isPull {A : Small c} {form : Derivation c A} (external : ExternalPull form) :
    form.rootIsPull = true := by
  cases form <;> first | rfl | exact external.elim

private inductive Layout where
  | leaf | path | translated

private def HasLayout : {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} → {A : Small c} → {a : Section A} →
    NativeJudgement true s a → Layout → Prop
  | _, _, _, _, _, .supplied .., shape | _, _, _, _, _, .variable .., shape => shape = .leaf
  | _, _, _, _, _, .path child, shape => shape = .path ∧ HasLayout child .leaf
  | _, _, _, _, _, .convert form _ child, shape => shape = .translated ∧ ExternalPull form ∧ HasLayout child .path
  | _, _, _, _, _, _, _ => False

private def leafTree : RuleTree := .node .leaf []
private def pathTree : RuleTree := .node .path [leafTree]

private def layoutTree : Layout → RuleTree
  | .leaf => leafTree
  | .path | .translated => pathTree

private def layoutCount : Layout → Nat
  | .translated => 1
  | _ => 0

private theorem HasLayout.stats {A : Small c} {a : Section A} {proof : NativeJudgement true s a} {layout : Layout}
    (shape : HasLayout proof layout) : proof.tree = layoutTree layout ∧ proof.explicitCuts = 0 ∧
      proof.conversionCount = layoutCount layout := by
  induction proof generalizing layout with
  | supplied | «variable» => cases (show layout = .leaf from shape); exact ⟨rfl, rfl, rfl⟩
  | path _ ih =>
    obtain ⟨rfl, child⟩ := shape
    obtain ⟨tree, cuts, conversions⟩ := ih child
    exact ⟨by simp only [NativeJudgement.tree, tree, layoutTree, pathTree], cuts, conversions⟩
  | convert _ _ _ ih =>
    obtain ⟨rfl, _, child⟩ := shape
    obtain ⟨tree, cuts, conversions⟩ := ih child
    exact ⟨tree, cuts, congrArg (fun value => value + 1) conversions⟩
  | _ => exact shape.elim

private theorem HasLayout.leaf_of_stats {A : Small c} {a : Section A} (proof : NativeJudgement true s a)
    (tree : proof.tree = leafTree) (cuts : proof.explicitCuts = 0) (conversions : proof.conversionCount = 0) :
    HasLayout proof .leaf := by
  cases proof with
  | supplied | «variable» => rfl
  | substitute => simp only [NativeJudgement.explicitCuts] at cuts; omega
  | convert => simp only [NativeJudgement.conversionCount] at conversions; omega
  | _ => cases tree

private theorem HasLayout.path_notPull {A : Small c} {a : Section A} {proof : NativeJudgement true s a}
    (shape : HasLayout proof .path) : proof.formation.rootIsPull = false := by
  cases proof with
  | supplied | «variable» => cases (show Layout.path = .leaf from shape)
  | path => rfl
  | convert => cases (show Layout.path = .translated from shape.1)
  | _ => exact shape.elim

private theorem HasLayout.translated_external {A : Small c} {a : Section A} {proof : NativeJudgement true s a}
    (shape : HasLayout proof .translated) : ExternalPull proof.formation := by
  cases proof with
  | supplied | «variable» => cases (show Layout.translated = .leaf from shape)
  | path => cases (show Layout.translated = .path from shape.1)
  | convert => exact shape.2.1
  | _ => exact shape.elim

private def topConversion : {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} → {A : Small c} → {a : Section A} →
    NativeJudgement true s a → Option (Derivation c A)
  | _, _, _, _, _, .convert form .. => some form
  | _, _, _, _, _, _ => none

private theorem topConversion_retag {first next : NativeCutProof s}
    (step : Compatible suppliedUnitalRoots.align first next) :
    HEq (topConversion first.proof) (topConversion next.proof) := by
  cases step with
  | atProof move =>
    cases move with
    | root edge =>
      have actual : SuppliedUnitalStep _ _ := edge
      cases actual
      exact HEq.rfl
    | _ => exact HEq.rfl

private theorem topConversion_retagged {first next : NativeCutProof s}
    (path : ReductionPath (Compatible suppliedUnitalRoots.align) first next) :
    HEq (topConversion first.proof) (topConversion next.proof) := by
  induction path with
  | refl => exact HEq.rfl
  | more edge _ tail => exact (topConversion_retag edge).trans tail

private theorem hasExternalConversion {proof : NativeCutProof s} (shape : HasLayout proof.proof .translated) :
    ∃ goal, topConversion proof.proof = some goal ∧ ExternalPull goal := by
  cases proof with
  | mk A a actual =>
    cases actual with
    | supplied | «variable» => cases (show Layout.translated = .leaf from shape)
    | path => cases (show Layout.translated = .path from shape.1)
    | convert => exact ⟨_, rfl, shape.2.1⟩
    | _ => exact shape.elim

private theorem topConversion_tracks_formation {A : Small c} {a : Section A} {proof : NativeJudgement true s a}
    {goal : Derivation c A} (top : topConversion proof = some goal) : proof.formation = goal := by
  cases proof with
  | convert => exact Option.some.inj top
  | _ => cases top

private theorem identity_specialization_excluded {first next : NativeCutProof s} {layout : Layout}
    (move : IdentitySpecializationCoherence first next) (shape : HasLayout first.proof layout) : False := by
  cases layout with
  | leaf | path =>
    have decreased := move.rank.2.2
    have count := shape.stats.2.2
    change first.proof.conversionCount = 0 at count
    omega
  | translated =>
    cases move with
    | witnessed body positive prior =>
      have sameTypes := (InferredMember.mk.inj (suppliedRetagPath_unital_eq prior)).1
      obtain ⟨goal, top, external⟩ := hasExternalConversion shape
      generalize hSpecialized : (packedCutFree body).structuralSpecialization s (Map.identityMap c) = specialized at prior sameTypes
      have originalTop := topConversion_retagged prior
      have formation := structuralSpecialization_inferred (packedCutFree body) s (Map.identityMap c)
      have originExternal : ExternalPull specialized.proof.formation := by
        cases specialized with
        | mk specializedType specializedValue proof =>
          cases first with
          | mk firstType firstValue firstProof =>
            change specializedType = firstType at sameTypes
            subst firstType
            have exactTop := (eq_of_heq originalTop).trans top
            exact topConversion_tracks_formation exactTop ▸ external
      have expected : ¬ ExternalPull ((packedCutFree body).structuralSpecialization s (Map.identityMap c)).proof.formation := by
        intro impossible
        have exactFormation := congrArg (fun reading : InferredMember c => ExternalPull reading.formation) formation
        exact exactFormation.mp impossible rfl
      exact expected (hSpecialized ▸ originExternal)

private theorem composite_specialization_excluded {first next : NativeCutProof s} {layout : Layout}
    (move : CompositeSpecializationCoherence first next) (shape : HasLayout first.proof layout) : False := by
  have maxCount : first.proof.conversionCount ≤ 1 := by rw [shape.stats.2.2]; cases layout <;> decide
  cases move with
  | @witnessed old middle oldCount midCount source mid body firstMap nextMap firstCode nextCode nonleaf start prior =>
    have firstHead : body.proof.normalizeCuts.tree ≠ leafTree := by
      rw [NativeJudgement.normalizeCuts_tree]
      exact nonleaf
    have firstOverhead := body.proof.normalizeCuts.specializationOverhead_pos_of_nonleaf firstHead
    have nextHead : (body.proof.normalizeCuts.eliminateAlong mid firstMap).tree ≠ leafTree := by
      rw [NativeJudgement.eliminateAlong_tree]
      exact firstHead
    have nextOverhead := (body.proof.normalizeCuts.eliminateAlong mid firstMap).specializationOverhead_pos_of_nonleaf nextHead
    have counts := (suppliedRetagPath_invariants prior).2.2
    rw [stagedStructuralSpecialization_conversionCount] at counts
    change (body.proof.normalizeCuts.eliminateAlong s (nextMap.thenMap firstMap)).allowCuts.conversionCount + _ = _ at counts
    rw [NativeJudgement.eliminateAlong_conversionCount] at counts
    omega

private def isLeafOrPath : RuleTree → Bool
  | .node .leaf _ | .node .path _ => true
  | _ => false

private theorem HasLayout.isLeafOrPath {A : Small c} {a : Section A} {proof : NativeJudgement true s a} {layout : Layout}
    (shape : HasLayout proof layout) : isLeafOrPath proof.tree = true := by
  rw [shape.stats.1]
  cases layout <;> rfl

private def LogicalRoot (first next : NativeCutProof s) : Prop :=
  (((((ComputedPathBeta first next ∨ OrdinaryBeta first next) ∨ DeclaredPathRoot first next) ∨
      (GlueBeta first next ∨ KanFullBeta first next)) ∨ PathSpecializationReplay first next) ∨ OrdinarySpecializationReplay first next)

private theorem logical_root_not_leaf_or_path {first next : NativeCutProof s} (move : LogicalRoot first next) :
    isLeafOrPath first.proof.tree = false := by
  rcases move with ((((ordinary | declared) | (glue | kan)) | path) | specialized)
  · rcases ordinary with computed | beta
    · cases computed <;> rfl
    · cases beta <;> rfl
  · cases declared <;> rfl
  · cases glue <;> rfl
  · cases kan <;> rfl
  · cases path with
    | afterCut code body position selected => rw [structuralSpecialization_tree]; rfl
  · cases specialized with
    | afterCut code beta => rw [structuralSpecialization_tree]; cases beta <;> rfl

private theorem boundary_root_not_leaf_or_path {first next : NativeCutProof s}
    (move : PrincipalSpecializationReplay boundaryHeadPackedRoots first next) :
    isLeafOrPath first.proof.tree = false := by
  cases move with
  | afterCut code beta =>
    rw [structuralSpecialization_tree]
    rcases beta with glue | kan
    · cases glue <;> rfl
    · cases kan <;> rfl

private theorem identity_erase_excluded {first next : NativeCutProof s} {layout : Layout}
    (move : IdentityErasure first next) (shape : HasLayout first.proof layout) : False := by
  cases move with
  | erase proof =>
    have child := shape.2.2.path_notPull
    have goal := shape.2.1.isPull
    exact Bool.noConfusion (child.symm.trans goal)

private theorem leaf_restore_result {first next : NativeCutProof s} {layout : Layout}
    (move : LeafSpecializationCoherence first next) (shape : HasLayout first.proof layout) :
    layout = .leaf ∧ HasLayout next.proof .leaf := by
  have fixed := move.core_invariants
  have nextLeaf : next.proof.tree = leafTree := by
    cases move with
    | witnessed proof overhead restores prior =>
      have leaf := (NativeJudgement.specializationOverhead_zero_iff_leaf proof).mp overhead
      change proof.allowCuts.tree = leafTree
      rw [← NativeJudgement.eliminate_tree proof.allowCuts, NativeJudgement.allowCuts_eliminate]
      exact leaf
    | composite body middle firstCode nextCode leaf contains prior =>
      rw [structuralSpecialization_tree]
      exact leaf
  have layoutLeaf : layout = .leaf := by
    have values := shape.stats.1.symm.trans (fixed.1.trans nextLeaf)
    cases layout <;> first | rfl | cases values
  subst layout
  exact ⟨rfl, HasLayout.leaf_of_stats next.proof nextLeaf (fixed.2.1.symm.trans shape.stats.2.1)
    (fixed.2.2.symm.trans shape.stats.2.2)⟩

private theorem root_preserves_layout {A : Small c} {a : Section A} {first next : NativeJudgement true s a}
    (step : cutSpecializationPackedRoots.moves first next) {layout : Layout} (shape : HasLayout first layout) :
    HasLayout next layout ∧ (layout = .translated → first.formation = next.formation) := by
  rcases step with ((structural | ((((native | literal) | retag) | identity) | boundary)) | composite) | leaf
  · have actual : NativeJudgement.InnermostCutRoot first next := structural
    cases actual
    exact shape.elim
  · rcases native with ((logical | identityErase) | fusion)
    · have actual : LogicalRoot ⟨A, a, first⟩ ⟨A, a, next⟩ := logical
      exact Bool.noConfusion (shape.isLeafOrPath.symm.trans (logical_root_not_leaf_or_path actual))
    · have actual : IdentityErasure ⟨A, a, first⟩ ⟨A, a, next⟩ := identityErase
      exact (identity_erase_excluded actual shape).elim
    · have actual : LiteralNativeCutFusion ⟨A, a, first⟩ ⟨A, a, next⟩ := fusion
      have cuts := actual.rank.2
      change next.explicitCuts + 1 = first.explicitCuts at cuts
      have zero := shape.stats.2.1
      omega
  · have actual : LiteralNativeUnitalCut ⟨A, a, first⟩ ⟨A, a, next⟩ := literal
    have cuts := actual.rank.2
    change next.explicitCuts + 1 = first.explicitCuts at cuts
    have zero := shape.stats.2.1
    omega
  · have actual : SuppliedUnitalStep ⟨A, a, first⟩ ⟨A, a, next⟩ := retag
    cases actual
    exact ⟨shape, fun impossible => Layout.noConfusion (shape.symm.trans impossible)⟩
  · have actual : IdentitySpecializationCoherence ⟨A, a, first⟩ ⟨A, a, next⟩ := identity
    exact (identity_specialization_excluded actual shape).elim
  · have actual : PrincipalSpecializationReplay boundaryHeadPackedRoots ⟨A, a, first⟩ ⟨A, a, next⟩ := boundary
    exact Bool.noConfusion (shape.isLeafOrPath.symm.trans (boundary_root_not_leaf_or_path actual))
  · have actual : CompositeSpecializationCoherence ⟨A, a, first⟩ ⟨A, a, next⟩ := composite
    exact (composite_specialization_excluded actual shape).elim
  · have actual : LeafSpecializationCoherence ⟨A, a, first⟩ ⟨A, a, next⟩ := leaf
    obtain ⟨rfl, restored⟩ := leaf_restore_result actual shape
    exact ⟨restored, fun impossible => Layout.noConfusion impossible⟩

private theorem foreignLambda_source_not_path {first next : NativeCutProof s} (move : ForeignLambdaRetag first next) :
    isLeafOrPath first.proof.tree = false := by
  cases move with
  | witnessed head retag body code foreign prior =>
    rw [← (suppliedRetagPath_invariants prior).1, structuralSpecialization_tree]
    rfl

private theorem compatible_preserves_layout {A : Small c} {a : Section A} {first next : NativeJudgement true s a}
    (step : CompatibleStep (cutSpecializationPackedRoots.union foreignLambdaRetagRoots.align) first next) {layout : Layout} (shape : HasLayout first layout) :
    HasLayout next layout ∧ (layout = .translated → first.formation = next.formation) := by
  induction step generalizing layout with
  | root move =>
    rcases move with original | lambdaTransport
    · exact root_preserves_layout original shape
    · have actual : ForeignLambdaRetag ⟨_, _, _⟩ ⟨_, _, _⟩ := lambdaTransport
      exact Bool.noConfusion (shape.isLeafOrPath.symm.trans (foreignLambda_source_not_path actual))
  | path move ih =>
    obtain ⟨rfl, child⟩ := shape
    exact ⟨⟨rfl, (ih child).1⟩, fun impossible => Layout.noConfusion impossible⟩
  | convert form iso move ih =>
    obtain ⟨rfl, external, child⟩ := shape
    exact ⟨⟨rfl, external, (ih child).1⟩, fun _ => rfl⟩
  | _ => exact shape.elim

private theorem translated_preserved_along {first next : NativeCutProof s}
    (path : ReductionPath NativeWithForeignLambdaRetag first next) (shape : HasLayout first.proof .translated) :
    HasLayout next.proof .translated ∧ first.inferredMember = next.inferredMember := by
  induction path with
  | refl => exact ⟨shape, rfl⟩
  | more step _ ih =>
    have actual : Compatible (cutSpecializationPackedRoots.union foreignLambdaRetagRoots.align) _ _ :=
      step.elim (fun old => (nativeWithCutSpecialization_iff_compatible.mp old).weakenRoots Or.inl)
        (fun transport => transport.weakenRoots Or.inr)
    cases actual with
    | atProof moved =>
      obtain ⟨retained, same⟩ := compatible_preserves_layout moved shape
      obtain ⟨finalShape, full⟩ := ih retained
      exact ⟨finalShape, (congrArg (InferredMember.mk _ _) (same rfl)).trans full⟩

private theorem cast_layout {A : Small c} {a b : Section A} (equal : a = b)
    (proof : NativeJudgement false s a) {layout : Layout} (shape : HasLayout proof.allowCuts layout) :
    HasLayout (equal ▸ proof : NativeJudgement false s b).allowCuts layout := by
  cases equal
  exact shape

private theorem atLine_layout {lineContext : Presheaf.{0}} {A : Small lineContext}
    {first next : PathLine c A.family.projection} (same : first = next)
    {a : Section (first.fibrant A.kan)} (proof : NativeJudgement false s a) {layout : Layout}
    (shape : HasLayout proof.allowCuts layout) : HasLayout (NativeJudgement.atLine same proof).allowCuts layout := by
  cases same
  exact shape

private theorem specialized_path_layout {old : Presheaf.{0}} {source : Telescope old k}
    {ambient : DependentPaths.Ambient old} (tail : Derivation _ ambient) (body : Section ambient)
    (change : Map c old) (foreign : old ≠ c) :
    HasLayout ((packedCutFree (.path (scope := source) (.supplied tail body))).structuralSpecialization s change).proof
      .translated := by
  let plain : NativeJudgement false source (DependentPaths.abstract body) := .path (.supplied tail body)
  change HasLayout (plain.allowCuts.normalizeCuts.eliminateAlong s change).allowCuts .translated
  rw [NativeJudgement.normalizeCuts_allowCuts]
  simp only [plain, NativeJudgement.eliminateAlong, NativeJudgement.pullPath, NativeJudgement.finish]
  apply cast_layout
  refine ⟨rfl, foreign, ?_⟩
  apply atLine_layout
  exact ⟨rfl, rfl⟩

private theorem structural_steps {first next : NativeCutProof s} (path : ReductionPath Step first next) :
    ReductionPath NativeWithForeignLambdaRetag first next :=
  path.lift id (fun edge => .single (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl edge)))))))))

private theorem path_preserves_unital {first next : NativeCutProof s}
    (path : ReductionPath NativeWithForeignLambdaRetag first next) : first.inferredMember.unital = next.inferredMember.unital := by
  induction path with
  | refl => rfl
  | more edge _ tail => exact (nativeWithForeignLambdaRetag_preserves_unital edge).trans tail

/-- The lambda repair leaves the analogous failure for computed Path
introduction. A genuine nonidentity structural substitution and a
retag of the supplied line retain two different literal formations. -/
theorem foreignPath_structural_retag_nonjoinable {old : Presheaf.{0}} {source : Telescope old k}
    {ambient : DependentPaths.Ambient old} {first next : Derivation _ ambient}
    (retag : UnitalPullStep first next) (body : Section ambient)
    {change : Map c old} (code : MixedSubstitution.Code c source change) (foreign : old ≠ c) :
    let before := packedCutFree (.path (scope := source) (.supplied first body))
    let after := packedCutFree (.path (scope := source) (.supplied next body))
    let input := before.underSubstitution s code
    let structural := before.structuralSpecialization s change
    let other := after.structuralSpecialization s change
    ReductionPath NativeWithForeignLambdaRetag input structural ∧
      ReductionPath NativeWithForeignLambdaRetag input other ∧
      structural.inferredMember.unital = other.inferredMember.unital ∧
      ¬ ReductionJoin NativeWithForeignLambdaRetag structural other := by
  intro before after input structural other
  have inner : Compatible suppliedUnitalRoots.align before after := by
    change Compatible suppliedUnitalRoots.align
      ⟨_, _, .path (.supplied first body)⟩ ⟨_, _, .path (.supplied next body)⟩
    exact .atProof (.path (.root (.retag body retag)))
  have outerRetag : NativeWithForeignLambdaRetag input (after.underSubstitution s code) :=
    .inl (.inl (.inl (.inl (.inl (.inr (inner.underSubstitution s code))))))
  have toLeft := structural_steps (before.structuralSpecialization_reaches s code)
  have toRight := ReductionPath.more outerRetag (structural_steps (after.structuralSpecialization_reaches s code))
  have observable := (path_preserves_unital toLeft).symm.trans (path_preserves_unital toRight)
  refine ⟨toLeft, toRight, observable, ?_⟩
  rintro ⟨common, left, right⟩
  have beforeLayout := specialized_path_layout (s := s) (source := source) first body change foreign
  have afterLayout := specialized_path_layout (s := s) (source := source) next body change foreign
  have same := (translated_preserved_along left beforeLayout).2.trans (translated_preserved_along right afterLayout).2.symm
  change (before.structuralSpecialization s change).inferredMember = (after.structuralSpecialization s change).inferredMember at same
  rw [structuralSpecialization_inferred, structuralSpecialization_inferred] at same
  have sizes := congrArg (fun result : InferredMember c => result.formation.size) same
  change first.size + 1 + 1 = next.size + 1 + 1 at sizes
  have decreases := retag.decreases
  omega

/-- The introduction-spine transport repairs the exact two Path
branches, keeping the original chosen line and structural map. -/
theorem foreignPath_structural_retag_repaired {old : Presheaf.{0}} {source : Telescope old k}
    {ambient : DependentPaths.Ambient old} {first next : Derivation _ ambient}
    (retag : UnitalPullStep first next) (body : Section ambient)
    {change : Map c old} (code : MixedSubstitution.Code c source change) :
    let before := packedCutFree (.path (scope := source) (.supplied first body))
    let after := packedCutFree (.path (scope := source) (.supplied next body))
    ReductionJoin NativeWithIntroductionRetag (before.structuralSpecialization s change)
      (after.structuralSpecialization s change) := by
  intro before after
  have transported := IntroductionRetagTransport.witnessed (s := s) (.path (.supplied body retag))
    (by intro impossible; cases impossible) code (.refl _)
  exact ⟨_, .single transported.contextual, .refl _⟩

private def boolParameters : Presheaf.{0} where
  At _ := Bool
  restrict point _ := point
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

private theorem terminal_ne_boolParameters : PresheafNat.terminal ≠ boolParameters := by
  intro same
  have singleton : Subsingleton (boolParameters.At 0) := by
    rw [← same]
    change Subsingleton PUnit
    infer_instance
  exact Bool.noConfusion (@Subsingleton.elim Bool singleton false true)

/-- A constant natural-number line over two Boolean parameter sites
instantiates the Path obstruction in the relation with the lambda repair. -/
theorem nativeWithForeignLambdaRetag_path_not_confluent :
    ∃ source first next : NativeCutProof (Telescope.empty boolParameters),
      ReductionPath NativeWithForeignLambdaRetag source first ∧ ReductionPath NativeWithForeignLambdaRetag source next ∧
      first.inferredMember.unital = next.inferredMember.unital ∧ ¬ ReductionJoin NativeWithForeignLambdaRetag first next := by
  let origin := Telescope.empty PresheafNat.terminal
  let destination := Telescope.empty boolParameters
  let family : DependentPaths.Ambient PresheafNat.terminal := PresheafNat.fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩
  let form : Derivation _ family := .given family
  let value : Section family :=
    ⟨⟨fun point => ⟨point, (0 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  let change : Map boolParameters PresheafNat.terminal := ⟨fun _ => (), fun _ _ => rfl⟩
  have rule := UnitalPullStep.unit form (FormationCompiler.UnitMap.identity _)
  exact ⟨_, _, _, foreignPath_structural_retag_nonjoinable (s := destination) (source := origin)
    rule (value.pull (Map.identityMap _)) (.parameters change) terminal_ne_boolParameters⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof
