import CubicalNativeLiteralCutFusion

namespace NatCubical.Glue.Sections.MixedSubstitution.Code

open ReflectedTelescope (Telescope)

theorem factor_unique {source target : Presheaf.{0}} {telescope : Telescope target count} {map : Map source target}
    (written : Code source telescope map) : factor telescope map = written := by
  induction written with
  | parameters map => rfl
  | @term target count type before earlier earlierCode field ih =>
    cases field with
    | mk member indexed =>
      have same : member.thenMap type.family.projection = before := Map.equal_of_apply_eq indexed
      subst before
      change Code.term (factor earlier (member.thenMap type.family.projection)) (TermField.ofMap type member) = _
      rw [ih]
      rfl
  | @dimension target count before earlier earlierCode coordinate ih =>
    simp only [factor]
    change Code.dimension (factor earlier before) coordinate = .dimension earlierCode coordinate
    rw [ih]
  | @face target count before earlier face earlierCode active ih =>
    simp only [factor]
    change Code.face (factor earlier before) active = .face earlierCode active
    rw [ih]

end NatCubical.Glue.Sections.MixedSubstitution.Code

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}

private theorem verified_native_leaf_terminal {proof : NativeCutProof s}
    (noCuts : proof.proof.explicitCuts = 0) (leaf : proof.proof.tree = .node .leaf [])
    (noIdentity : ¬ hasSameFormationConversion proof.proof) :
    ∀ next, ¬ NativeWithUnitalCuts proof next := by
  intro next move
  rcases move with underlying | unital
  · rcases underlying with structural | context
    · exact terminalWithIdentity_of_leaf specializedBoundaryRoots_decreasesTree noCuts leaf noIdentity next
        (.inl (.inl structural))
    · cases context with
      | atProof step =>
        rcases step.splitUnion with original | fusion
        · exact terminalWithIdentity_of_leaf specializedBoundaryRoots_decreasesTree noCuts leaf noIdentity _
            (withIdentityErasure_iff_compatible.mpr (.inr (.atProof original)))
        · have rank := fusion.preservesTree_decreasesCuts (fun edge => by
            have actual : LiteralNativeCutFusion _ _ := edge
            have fact := actual.rank
            exact ⟨fact.1, Nat.lt_of_succ_le (Nat.le_of_eq fact.2)⟩)
          have smaller := rank.2
          rw [noCuts] at smaller
          exact Nat.not_lt_zero _ smaller
  · cases unital with
    | atProof step =>
      have rank := step.preservesTree_decreasesCuts (fun edge => by
        have actual : LiteralNativeUnitalCut _ _ := edge
        have fact := actual.rank
        exact ⟨fact.1, Nat.lt_of_succ_le (Nat.le_of_eq fact.2)⟩)
      have smaller := rank.2
      rw [noCuts] at smaller
      exact Nat.not_lt_zero _ smaller

/-- Erasing an identity cut first leaves its supplied proof unchanged.
Structural contraction instead records the literal identity pullback.
Both resulting proofs are terminal for the combined native relation,
so the mixed compatible reduction is not confluent on literal proofs,
even though their complete unital readings agree. -/
theorem nativeIdentity_structural_nonconfluence {A : Small c}
    (form : Derivation c A) (value : Section A) (code : MixedSubstitution.Code c s (Map.identityMap c)) :
    let original : NativeCutProof s := ⟨A, value, .supplied form value⟩
    let source := original.underSubstitution s code
    let specialized : NativeCutProof s := ⟨_, value.pull (Map.identityMap c),
      .supplied (.pull form (Map.identityMap c)) (value.pull (Map.identityMap c))⟩
    NativeWithUnitalCuts source original ∧ NativeWithUnitalCuts source specialized ∧
      original.inferredMember.unital = specialized.inferredMember.unital ∧
      (∀ next, ¬ NativeWithUnitalCuts original next) ∧
      (∀ next, ¬ NativeWithUnitalCuts specialized next) ∧
      original ≠ specialized ∧ ¬ ReductionJoin NativeWithUnitalCuts original specialized := by
  intro original source specialized
  have erase : NativeWithUnitalCuts source original :=
    .inr (LiteralNativeUnitalCut.eraseIdentity original code).compatible
  have structural : NativeWithUnitalCuts source specialized :=
    .inl (.inl (.atProof (.contract code (.supplied form value))))
  have observable := (nativeWithUnitalCuts_preserves_unital erase).symm.trans
    (nativeWithUnitalCuts_preserves_unital structural)
  have originalTerminal : ∀ next, ¬ NativeWithUnitalCuts original next :=
    verified_native_leaf_terminal rfl rfl (by intro impossible; exact impossible)
  have specializedTerminal : ∀ next, ¬ NativeWithUnitalCuts specialized next :=
    verified_native_leaf_terminal rfl rfl (by intro impossible; exact impossible)
  have distinct : original ≠ specialized := by
    intro same
    have size := congrArg (fun proof : NativeCutProof s => proof.proof.formation.size) same
    change form.size = form.size + 1 at size
    omega
  refine ⟨erase, structural, observable, originalTerminal, specializedTerminal, distinct, ?_⟩
  rintro ⟨_, first, next⟩
  exact distinct ((first.eq_of_normal originalTerminal).trans (next.eq_of_normal specializedTerminal).symm)

/-- A supplied reading is re-emitted at its exact unital formation
with the original chosen type and section kept. This restricted
retagging suffices for the bare identity-versus-structural peak. -/
noncomputable def quoteUnitalLeaf (read : InferredMember c) (s : Telescope c n) : NativeCutProof s :=
  let normal := read.unital
  ⟨normal.type, normal.member, .supplied normal.formation normal.member⟩

theorem quoteUnitalLeaf_preserves {first next : InferredMember c} (same : first.unital = next.unital) :
    quoteUnitalLeaf first s = quoteUnitalLeaf next s :=
  congrArg (fun read : InferredMember c => NativeCutProof.mk read.type read.member (.supplied read.formation read.member)) same

theorem nativeIdentity_structural_same_unital_quote {A : Small c} (form : Derivation c A) (value : Section A) :
    quoteUnitalLeaf (⟨A, value, form⟩ : InferredMember c) s =
      quoteUnitalLeaf (⟨_, value.pull (Map.identityMap c), .pull form (Map.identityMap c)⟩ : InferredMember c) s :=
  quoteUnitalLeaf_preserves (InferredMember.unital_pull_identity ⟨A, value, form⟩).symm

/-- At supplied leaves, add only the actual formation pullback
redexes, retaining the displayed type and section. No logical
premise is discarded by this retagging. -/
inductive SuppliedUnitalStep : NativeCutProof s → NativeCutProof s → Prop where
  | retag {type : Small c} (value : Section type) {first next : Derivation c type}
      (move : FormationCompiler.UnitalPullStep first next) :
      SuppliedUnitalStep ⟨type, value, .supplied first value⟩ ⟨type, value, .supplied next value⟩

theorem SuppliedUnitalStep.preserves_unital {first next : NativeCutProof s} (move : SuppliedUnitalStep first next) :
    first.inferredMember.unital = next.inferredMember.unital := by
  cases move with
  | retag value step => exact congrArg (InferredMember.mk _ value) step.unital_eq

theorem supplied_reaches_unital_quote {A : Small c} (form : Derivation c A) (value : Section A) :
    ReductionPath SuppliedUnitalStep ⟨A, value, .supplied form value⟩ (quoteUnitalLeaf ⟨A, value, form⟩ s) :=
  (FormationCompiler.UnitalPullStep.reachesUnital form).lift
    (fun form => (⟨A, value, .supplied form value⟩ : NativeCutProof s))
    (fun step => .single (.retag value step))

/-- Supplied leaves have a literal common reduct exactly when their
complete unital observations agree. The actual displayed indices
may have different original spellings. -/
theorem supplied_join_iff_unital {A B : Small c} (first : Derivation c A) (next : Derivation c B)
    (left : Section A) (right : Section B) :
    ReductionJoin (SuppliedUnitalStep (s := s)) ⟨A, left, .supplied first left⟩ ⟨B, right, .supplied next right⟩ ↔
      (⟨A, left, first⟩ : InferredMember c).unital = (⟨B, right, next⟩ : InferredMember c).unital := by
  have preserves {first next : NativeCutProof s} (path : ReductionPath SuppliedUnitalStep first next) :
      first.inferredMember.unital = next.inferredMember.unital := by
    induction path with
    | refl => rfl
    | more edge _ tail => exact edge.preserves_unital.trans tail
  constructor
  · rintro ⟨_, firstPath, nextPath⟩
    exact (preserves firstPath).trans (preserves nextPath).symm
  · intro same
    have quoteEq : quoteUnitalLeaf ⟨A, left, first⟩ s = quoteUnitalLeaf ⟨B, right, next⟩ s := quoteUnitalLeaf_preserves same
    exact ⟨_, supplied_reaches_unital_quote first left, quoteEq.symm ▸ supplied_reaches_unital_quote next right⟩

def suppliedUnitalRoots : PackedRoots := ⟨SuppliedUnitalStep⟩

abbrev NativeWithSuppliedUnitalCuts (first next : NativeCutProof s) : Prop :=
  NativeWithUnitalCuts first next ∨ Compatible suppliedUnitalRoots.align first next

theorem SuppliedUnitalStep.contextual {first next : NativeCutProof s} (move : SuppliedUnitalStep first next) :
    NativeWithSuppliedUnitalCuts first next := by
  cases move with
  | retag value step => exact .inr (.atProof (.root (.retag value step)))

theorem nativeWithSuppliedUnitalCuts_preserves_unital {first next : NativeCutProof s}
    (move : NativeWithSuppliedUnitalCuts first next) : first.inferredMember.unital = next.inferredMember.unital := by
  rcases move with previous | retag
  · exact nativeWithUnitalCuts_preserves_unital previous
  · cases retag with
    | atProof step =>
      have same := step.preserves_unital_formation (fun edge => by
        have actual : SuppliedUnitalStep _ _ := edge
        exact eq_of_heq (InferredMember.mk.inj actual.preserves_unital).2.2)
      exact congrArg (InferredMember.mk _ _) same

theorem nativeWithSuppliedUnitalCuts_rank_lt {first next : NativeCutProof s} (move : NativeWithSuppliedUnitalCuts first next) :
    EndpointSkeletonOrder next.endpointSkeletonRank first.endpointSkeletonRank := by
  rcases move with previous | retag
  · exact nativeWithUnitalCuts_rank_lt previous
  · cases retag with
    | @atProof type member firstProof nextProof step =>
      have initial := compatible_preserves_treeSize_and_cuts (fun edge => by
        have actual : SuppliedUnitalStep _ _ := edge
        cases actual
        exact ⟨rfl, rfl⟩) step
      have converted := compatible_preserves_conversionCount (fun edge => by
        have actual : SuppliedUnitalStep _ _ := edge
        cases actual
        rfl) step
      have smaller := step.decreases_skeleton (fun edge => by
        have actual : SuppliedUnitalStep _ _ := edge
        cases actual with
        | retag _ contraction => exact NativeJudgement.supplied_unital_decreases_skeleton _ contraction)
      have previousRanks : ((sizeOf firstProof.tree, firstProof.explicitCuts), firstProof.conversionCount) =
          ((sizeOf nextProof.tree, nextProof.explicitCuts), nextProof.conversionCount) :=
        Prod.ext (Prod.ext initial.1 initial.2) converted
      change Prod.Lex _ _ (((sizeOf nextProof.tree, nextProof.explicitCuts), nextProof.conversionCount), nextProof.skeleton.number)
        (((sizeOf firstProof.tree, firstProof.explicitCuts), firstProof.conversionCount), firstProof.skeleton.number)
      rw [previousRanks]
      exact .right _ smaller

theorem nativeWithSuppliedUnitalCuts_stronglyNormalizing :
    WellFounded (fun next first : NativeCutProof s => NativeWithSuppliedUnitalCuts first next) :=
  Subrelation.wf (fun step => nativeWithSuppliedUnitalCuts_rank_lt step) (InvImage.wf endpointSkeletonRank
    (Prod.lex (Prod.lex (Prod.lex Nat.lt_wfRel Nat.lt_wfRel) Nat.lt_wfRel) Nat.lt_wfRel).wf)

/-- The repaired native system classifies joins of supplied leaves
by equality of their complete unital observations. -/
theorem nativeWithSuppliedUnitalCuts_leaf_join_iff {A B : Small c} (first : Derivation c A) (next : Derivation c B)
    (left : Section A) (right : Section B) :
    ReductionJoin (NativeWithSuppliedUnitalCuts (s := s)) ⟨A, left, .supplied first left⟩ ⟨B, right, .supplied next right⟩ ↔
      (⟨A, left, first⟩ : InferredMember c).unital = (⟨B, right, next⟩ : InferredMember c).unital := by
  have preserves {before after : NativeCutProof s} (path : ReductionPath NativeWithSuppliedUnitalCuts before after) :
      before.inferredMember.unital = after.inferredMember.unital := by
    induction path with
    | refl => rfl
    | more step _ tail => exact (nativeWithSuppliedUnitalCuts_preserves_unital step).trans tail
  constructor
  · rintro ⟨_, firstPath, nextPath⟩
    exact (preserves firstPath).trans (preserves nextPath).symm
  · intro same
    obtain ⟨common, firstPath, nextPath⟩ := (supplied_join_iff_unital first next left right).mpr same
    exact ⟨common, firstPath.lift id (fun edge => .single edge.contextual),
      nextPath.lift id (fun edge => .single edge.contextual)⟩

/-- The two concrete terminal leaves join once genuine unital
formation contractions are admitted at supplied leaves. -/
theorem nativeIdentity_structural_join_with_leaf_retag {A : Small c} (form : Derivation c A) (value : Section A) :
    ReductionJoin (SuppliedUnitalStep (s := s)) ⟨A, value, .supplied form value⟩
      ⟨_, value.pull (Map.identityMap c), .supplied (.pull form (Map.identityMap c)) (value.pull (Map.identityMap c))⟩ := by
  have same := nativeIdentity_structural_same_unital_quote (s := s) form value
  exact ⟨_, supplied_reaches_unital_quote form value, same.symm ▸
    supplied_reaches_unital_quote (.pull form (Map.identityMap c)) (value.pull (Map.identityMap c))⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open SimpleFunctions (ReductionPath ReductionJoin)

variable {old middle new final : Presheaf.{0}} {n m k l : Nat}
  {source : Telescope old n} {intermediate : Telescope middle m} {destination : Telescope new k}
  {target : Telescope final l}

theorem underSubstitution_same_map (body : NativeCutProof source) (target : Telescope final l)
    {first next : Map final old} (same : first = next)
    (left : MixedSubstitution.Code final source first) (right : MixedSubstitution.Code final source next) :
    body.underSubstitution target left = body.underSubstitution target right := by
  subst next
  have code := left.factor_unique.symm.trans right.factor_unique
  rw [code]

abbrev PureNativeUnitalCut (first next : NativeCutProof target) : Prop :=
  Compatible literalNativeUnitalCutPackedRoots.align first next

theorem pureNativeUnitalCut_stronglyNormalizing :
    WellFounded (fun next first : NativeCutProof target => PureNativeUnitalCut first next) :=
  Subrelation.wf (fun step => Or.inr step) nativeWithUnitalCuts_stronglyNormalizing

/-- Two genuinely different contextual head fusions of three typed
cuts join at the same literal composite code, not just at equal
semantic maps. -/
theorem pureCut_triple_head_peak (body : NativeCutProof source)
    {outer : Map middle old} {inner : Map new middle} {last : Map final new}
    (first : MixedSubstitution.Code middle source outer) (next : MixedSubstitution.Code new intermediate inner)
    (third : MixedSubstitution.Code final destination last) :
    let input := ((body.underSubstitution intermediate first).underSubstitution destination next).underSubstitution target third
    let fuseFirst := (body.underSubstitution destination (first.precompose inner)).underSubstitution target third
    let fuseLast := (body.underSubstitution intermediate first).underSubstitution target (next.precompose last)
    PureNativeUnitalCut input fuseFirst ∧ PureNativeUnitalCut input fuseLast ∧
      ReductionJoin PureNativeUnitalCut fuseFirst fuseLast := by
  intro input fuseFirst fuseLast
  have firstMove := (LiteralNativeUnitalCut.fuse intermediate body first next (target := destination)).compatible
  have left : PureNativeUnitalCut input fuseFirst := firstMove.underSubstitution target third
  have right : PureNativeUnitalCut input fuseLast :=
    (LiteralNativeUnitalCut.fuse destination (body.underSubstitution intermediate first) next third).compatible
  let joinedFirst := body.underSubstitution target ((first.precompose inner).precompose last)
  let joinedLast := body.underSubstitution target (first.precompose (last.thenMap inner))
  have equal : joinedFirst = joinedLast :=
    underSubstitution_same_map body target (Map.equal_of_apply_eq (fun _ => rfl)) _ _
  have finishFirst : PureNativeUnitalCut fuseFirst joinedFirst :=
    (LiteralNativeUnitalCut.fuse destination body (first.precompose inner) third).compatible
  have finishLast : PureNativeUnitalCut fuseLast joinedLast :=
    (LiteralNativeUnitalCut.fuse intermediate body first (next.precompose last)).compatible
  exact ⟨left, right, joinedFirst, .single finishFirst, equal.symm ▸ .single finishLast⟩

/-- Erasing the inner unit and composing through its actual code give
the same literal surviving proof. -/
theorem pureCut_inner_unit_peak (body : NativeCutProof source) {outer : Map final old}
    (unit : MixedSubstitution.Code old source (Map.identityMap old)) (next : MixedSubstitution.Code final source outer) :
    let input := (body.underSubstitution source unit).underSubstitution target next
    let result := body.underSubstitution target next
    PureNativeUnitalCut input result ∧
      LiteralNativeUnitalCut input (body.underSubstitution target (unit.precompose outer)) ∧
      body.underSubstitution target (unit.precompose outer) = result := by
  intro input result
  have remove := (LiteralNativeUnitalCut.eraseIdentity body unit).compatible
  exact ⟨remove.underSubstitution target next, .fuse source body unit next,
    underSubstitution_same_map body target (Map.equal_of_apply_eq (fun _ => rfl)) _ _⟩

/-- The outer unit overlap is also literally joinable, including its
full dependent code. -/
theorem pureCut_outer_unit_peak (body : NativeCutProof source) {outer : Map final old}
    (first : MixedSubstitution.Code final source outer) (unit : MixedSubstitution.Code final target (Map.identityMap final)) :
    let result := body.underSubstitution target first
    let input := result.underSubstitution target unit
    PureNativeUnitalCut input result ∧
      LiteralNativeUnitalCut input (body.underSubstitution target (first.precompose (Map.identityMap final))) ∧
      body.underSubstitution target (first.precompose (Map.identityMap final)) = result := by
  intro result input
  exact ⟨(LiteralNativeUnitalCut.eraseIdentity result unit).compatible, .fuse target body first unit,
    underSubstitution_same_map body target (Map.equal_of_apply_eq (fun _ => rfl)) _ _⟩

/-- A proper pure step below an identity cut commutes with its
erasure even when the changed proof contains dependent binders
or an ordered wall table. -/
theorem pureCut_erase_vs_payload {body advanced : NativeCutProof target}
    (step : PureNativeUnitalCut body advanced) (unit : MixedSubstitution.Code final target (Map.identityMap final)) :
    let source := body.underSubstitution target unit
    let nested := advanced.underSubstitution target unit
    PureNativeUnitalCut source body ∧ PureNativeUnitalCut source nested ∧
      ReductionJoin PureNativeUnitalCut body nested := by
  intro source nested
  exact ⟨(LiteralNativeUnitalCut.eraseIdentity body unit).compatible, step.underSubstitution target unit,
    advanced, .single step, .single (LiteralNativeUnitalCut.eraseIdentity advanced unit).compatible⟩

/-- A proper pure step below both substitutions commutes with
literal fusion. The same composite code is retained on both arms. -/
theorem pureCut_fuse_vs_payload {body advanced : NativeCutProof source}
    (step : PureNativeUnitalCut body advanced)
    {outer : Map middle old} {inner : Map final middle}
    (first : MixedSubstitution.Code middle source outer) (next : MixedSubstitution.Code final intermediate inner) :
    let source := (body.underSubstitution intermediate first).underSubstitution target next
    let fused := body.underSubstitution target (first.precompose inner)
    let nested := (advanced.underSubstitution intermediate first).underSubstitution target next
    PureNativeUnitalCut source fused ∧ PureNativeUnitalCut source nested ∧
      ReductionJoin PureNativeUnitalCut fused nested := by
  intro source fused nested
  exact ⟨(LiteralNativeUnitalCut.fuse intermediate body first next).compatible,
    (step.underSubstitution intermediate first).underSubstitution target next,
    advanced.underSubstitution target (first.precompose inner),
    .single (step.underSubstitution target (first.precompose inner)),
    .single (LiteralNativeUnitalCut.fuse intermediate advanced first next).compatible⟩

/-- Even when neither cut is a unit, contracting both structurally
and fusing first can result in distinct literal terminal leaves. -/
theorem nativeComposite_structural_nonconfluence {A : ScheduledRussellProducts.Small old}
    (form : FormationCompiler.Derivation old A) (value : Section A)
    {outer : Map middle old} {inner : Map final middle}
    (first : MixedSubstitution.Code middle source outer) (next : MixedSubstitution.Code final intermediate inner) :
    let supplied : NativeCutProof source := ⟨A, value, .supplied form value⟩
    let input := (supplied.underSubstitution intermediate first).underSubstitution target next
    let staged : NativeCutProof target := ⟨_, (value.pull outer).pull inner,
      .supplied (.pull (.pull form outer) inner) ((value.pull outer).pull inner)⟩
    let direct : NativeCutProof target := ⟨_, value.pull (inner.thenMap outer),
      .supplied (.pull form (inner.thenMap outer)) (value.pull (inner.thenMap outer))⟩
    ReductionPath NativeWithUnitalCuts input staged ∧ ReductionPath NativeWithUnitalCuts input direct ∧
      staged.inferredMember.unital = direct.inferredMember.unital ∧
      ¬ ReductionJoin NativeWithUnitalCuts staged direct := by
  intro supplied input staged direct
  let pulled := (NativeJudgement.supplied (.pull form outer) (value.pull outer) : NativeJudgement false intermediate _)
  have structural : ReductionPath NativeWithUnitalCuts input staged :=
    .more (.inl (.inl (.atProof (.underCut next (.contract first (.supplied form value))))))
      (.single (.inl (.inl (.atProof (.contract next pulled)))))
  have fusion : ReductionPath NativeWithUnitalCuts input direct :=
    .more (.inr (LiteralNativeUnitalCut.fuse intermediate supplied first next).compatible)
      (.single (.inl (.inl (.atProof (.contract (first.precompose inner) (.supplied form value))))))
  have same : staged.inferredMember.unital = direct.inferredMember.unital :=
    InferredMember.unital_pull_compose ⟨A, value, form⟩ outer inner
  have stageTerminal : ∀ next, ¬ NativeWithUnitalCuts staged next :=
    verified_native_leaf_terminal rfl rfl (by intro impossible; exact impossible)
  have directTerminal : ∀ next, ¬ NativeWithUnitalCuts direct next :=
    verified_native_leaf_terminal rfl rfl (by intro impossible; exact impossible)
  refine ⟨structural, fusion, same, ?_⟩
  rintro ⟨_, stagePath, directPath⟩
  have literal := (stagePath.eq_of_normal stageTerminal).trans (directPath.eq_of_normal directTerminal).symm
  have sizes := congrArg (fun proof : NativeCutProof target => proof.proof.formation.size) literal
  change form.size + 1 + 1 = form.size + 1 at sizes
  omega

/-- Both staged and directly composed supplied leaves from the
mixed peak are joined by the same witnessed formation reductions. -/
theorem nativeComposite_structural_join_with_leaf_retag {A : ScheduledRussellProducts.Small old}
    (form : FormationCompiler.Derivation old A) (member : Section A)
    (outer : Map middle old) (inner : Map final middle) :
    let staged : NativeCutProof target := ⟨_, (member.pull outer).pull inner,
      .supplied (.pull (.pull form outer) inner) ((member.pull outer).pull inner)⟩
    let direct : NativeCutProof target := ⟨_, member.pull (inner.thenMap outer),
      .supplied (.pull form (inner.thenMap outer)) (member.pull (inner.thenMap outer))⟩
    ReductionJoin SuppliedUnitalStep staged direct :=
  (supplied_join_iff_unital _ _ _ _).mpr (InferredMember.unital_pull_compose ⟨A, member, form⟩ outer inner)

/-- A nonempty sequence of actual typed native cut codes, with each
intermediate telescope and the actual composite map in its indices. -/
inductive CutCodeSpine {old : Presheaf.{0}} {n : Nat} (source : Telescope old n) :
    {target : Presheaf.{0}} → {count : Nat} → Telescope target count → Map target old → Type 1 where
  | one {target : Presheaf.{0}} {count : Nat} (goal : Telescope target count) {map : Map target old}
      (code : MixedSubstitution.Code target source map) : CutCodeSpine source goal map
  | append {mid final : Presheaf.{0}} {m k : Nat} {middle : Telescope mid m} (goal : Telescope final k)
      {outer : Map mid old} {inner : Map final mid} (prior : CutCodeSpine source middle outer)
      (next : MixedSubstitution.Code final middle inner) : CutCodeSpine source goal (inner.thenMap outer)

namespace CutCodeSpine

def composite :
    {final : Presheaf.{0}} → {count : Nat} → {goal : Telescope final count} → {map : Map final old} →
      CutCodeSpine source goal map → MixedSubstitution.Code final source map
  | _, _, _, _, .one _ code => code
  | _, _, _, _, .append _ (inner := inner) prior _ => (composite prior).precompose inner

def apply (body : NativeCutProof source) :
    {final : Presheaf.{0}} → {count : Nat} → {goal : Telescope final count} → {map : Map final old} →
      CutCodeSpine source goal map → NativeCutProof goal
  | _, _, _, _, .one goal code => body.underSubstitution goal code
  | _, _, _, _, .append goal prior next => (apply body prior).underSubstitution goal next

theorem reaches_composite {map : Map final old} (spine : CutCodeSpine source target map)
    (body : NativeCutProof source) :
    ReductionPath PureNativeUnitalCut (spine.apply body) (body.underSubstitution target spine.composite) := by
  induction spine with
  | one goal code => exact .refl _
  | append goal prior next ih =>
    exact (ih.lift (fun proof => proof.underSubstitution goal next)
      (fun move => .single (move.underSubstitution goal next))).trans
      (.single ((LiteralNativeUnitalCut.fuse _ body prior.composite next).compatible))

theorem join_same_composite {map : Map final old} (first next : CutCodeSpine source target map)
    (body : NativeCutProof source) :
    ReductionJoin PureNativeUnitalCut (first.apply body) (next.apply body) := by
  have literal : body.underSubstitution target first.composite = body.underSubstitution target next.composite :=
    underSubstitution_same_map body target rfl _ _
  exact ⟨_, first.reaches_composite body, literal.symm ▸ next.reaches_composite body⟩

theorem reaches_body_of_unit (spine : CutCodeSpine source source (Map.identityMap old))
    (body : NativeCutProof source) :
    ReductionPath PureNativeUnitalCut (spine.apply body) body :=
  (spine.reaches_composite body).trans (.single ((LiteralNativeUnitalCut.eraseIdentity body spine.composite).compatible))

end CutCodeSpine

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof
