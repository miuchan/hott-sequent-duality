import CubicalNativePureCutRootPeaks
import CubicalNativeLeafIdentityCoherence

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open SimpleFunctions (ReductionPath ReductionJoin)
open ScheduledRussellProducts (Small)
open NativeJudgement (BareCut PackedRootStep bareCut compatible_from_cut_frame innermostCutRoots cutView cutView_pack cutView_injective)

variable {c : Presheaf.{0}} {s : Telescope c n}

/-- A root from a named family is tested against every compatible
step of the mixed relation, with the actual type and section kept. -/
def CutSpecializationPeaksFor (roots : NativeJudgement.RootRelation) : Prop :=
  ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {value : Section A}
    {first left : NativeJudgement true s value} {right : NativeCutProof s},
    roots.moves first left → NativeWithCutSpecialization ⟨A, value, first⟩ right →
      ReductionJoin NativeWithCutSpecialization ⟨A, value, left⟩ right

structure MixedCutPeakConditions : Prop where
  structural : CutSpecializationPeaksFor innermostCutRoots
  native : CutSpecializationPeaksFor nativeFusionRoots
  literal : CutSpecializationPeaksFor literalNativeUnitalCutPackedRoots.align
  supplied : CutSpecializationPeaksFor suppliedUnitalRoots.align
  identity : CutSpecializationPeaksFor identitySpecializationRoots.align
  boundary : CutSpecializationPeaksFor boundaryHeadSpecializationPackedRoots.align
  composite : CutSpecializationPeaksFor compositeSpecializationRoots.align
  leaf : CutSpecializationPeaksFor leafSpecializationRoots.align

theorem mixedCutPeakConditions_iff_nativeRoots :
    MixedCutPeakConditions ↔ NativeJudgement.CompatibleRootPeaks cutSpecializationPackedRoots := by
  constructor
  · intro peaks c n s A value first left right root competing
    have original := nativeWithCutSpecialization_iff_compatible.mpr competing
    have joined : ReductionJoin NativeWithCutSpecialization ⟨A, value, left⟩ right := by
      rcases root with ((structural | ((((native | literal) | supplied) | identity) | boundary)) | composite) | leaf
      · exact peaks.structural structural original
      · exact peaks.native native original
      · exact peaks.literal literal original
      · exact peaks.supplied supplied original
      · exact peaks.identity identity original
      · exact peaks.boundary boundary original
      · exact peaks.composite composite original
      · exact peaks.leaf leaf original
    exact joined.map id (fun edge => nativeWithCutSpecialization_iff_compatible.mp edge)
  · intro peaks
    have restrict {roots : NativeJudgement.RootRelation} (inside : roots.Subset cutSpecializationPackedRoots) :
        CutSpecializationPeaksFor roots := by
      intro _ _ _ _ _ _ _ _ root competing
      exact (peaks (inside root) (nativeWithCutSpecialization_iff_compatible.mp competing)).map id
        (fun edge => nativeWithCutSpecialization_iff_compatible.mpr edge)
    exact ⟨restrict (fun edge => .inl (.inl (.inl edge))),
      restrict (fun edge => .inl (.inl (.inr (.inl (.inl (.inl (.inl edge))))))),
      restrict (fun edge => .inl (.inl (.inr (.inl (.inl (.inl (.inr edge))))))),
      restrict (fun edge => .inl (.inl (.inr (.inl (.inl (.inr edge)))))),
      restrict (fun edge => .inl (.inl (.inr (.inl (.inr edge))))),
      restrict (fun edge => .inl (.inl (.inr (.inr edge)))),
      restrict (fun edge => .inl (.inr edge)), restrict Or.inr⟩

/-- Exact criterion for global literal confluence of the full mixed
native cut relation. Distinct compatible premises commute by the
general native context theorem. The remaining obligations are
precisely the named root peaks. -/
theorem nativeWithCutSpecialization_confluent_iff :
    (∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {first left right : NativeCutProof s},
      ReductionPath NativeWithCutSpecialization first left → ReductionPath NativeWithCutSpecialization first right →
        ReductionJoin NativeWithCutSpecialization left right) ↔ MixedCutPeakConditions := by
  have terminates {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} :
      WellFounded (fun next first : NativeCutProof s => Compatible cutSpecializationPackedRoots first next) :=
    Subrelation.wf (fun move => nativeWithCutSpecialization_iff_compatible.mpr move) nativeWithCutSpecialization_stronglyNormalizing
  constructor
  · intro confluent
    apply mixedCutPeakConditions_iff_nativeRoots.mpr
    apply (NativeJudgement.compatible_confluent_iff_rootPeaks terminates).mp
    intro _ _ _ _ _ _ left right
    exact (confluent (left.lift id (fun edge => .single (nativeWithCutSpecialization_iff_compatible.mpr edge)))
      (right.lift id (fun edge => .single (nativeWithCutSpecialization_iff_compatible.mpr edge)))).map id
      (fun edge => nativeWithCutSpecialization_iff_compatible.mp edge)
  · intro peaks _ _ _ _ _ _ left right
    have confluence := (NativeJudgement.compatible_confluent_iff_rootPeaks terminates).mpr
      (mixedCutPeakConditions_iff_nativeRoots.mp peaks)
      (left.lift id (fun edge => .single (nativeWithCutSpecialization_iff_compatible.mp edge)))
      (right.lift id (fun edge => .single (nativeWithCutSpecialization_iff_compatible.mp edge)))
    exact confluence.map id
      (fun edge => nativeWithCutSpecialization_iff_compatible.mpr edge)

private theorem structuralRoot_from_frame (cut : BareCut c) {first next : NativeCutProof s}
    (step : PackedRootStep innermostCutRoots first next) (same : cut.pack s = first) :
    ∃ body : NativeJudgement false cut.source cut.body.member,
      cut.body.proof = body.allowCuts ∧ next = cut.body.structuralSpecialization s cut.map := by
  cases first with
  | mk type value proof =>
    obtain ⟨_, rfl, edge⟩ := step
    have actual : NativeJudgement.InnermostCutRoot _ _ := edge
    cases actual with
    | contract code body =>
      let original := bareCut (packedCutFree body) code
      have packed : cut = original := cutView_injective (s := s) same
      subst cut
      refine ⟨body, rfl, ?_⟩
      change NativeCutProof.mk _ _ (body.eliminateAlong s _).allowCuts =
        NativeCutProof.mk _ _ (body.allowCuts.normalizeCuts.eliminateAlong s _).allowCuts
      rw [NativeJudgement.normalizeCuts_allowCuts]
      rfl

private theorem include_structural {first next : NativeCutProof s}
    (move : Compatible innermostCutRoots first next) : NativeWithCutSpecialization first next :=
  nativeWithCutSpecialization_iff_compatible.mpr
    (move.weakenRoots (larger := cutSpecializationPackedRoots) (fun edge => .inl (.inl (.inl edge))))

private theorem include_literal {first next : NativeCutProof s}
    (move : LiteralNativeUnitalCut first next) : NativeWithCutSpecialization first next :=
  nativeWithCutSpecialization_iff_compatible.mpr
    (move.compatible.weakenRoots (larger := cutSpecializationPackedRoots)
      (fun edge => .inl (.inl (.inr (.inl (.inl (.inl (.inr edge))))))))

private theorem structural_path {first next : NativeCutProof s} (path : ReductionPath Step first next) :
    ReductionPath NativeWithCutSpecialization first next := by
  apply path.lift id
  intro _ _ move
  cases move with
  | atProof step => exact .single (include_structural (.atProof step.toCompatible))

private theorem erase_against_structural (body : NativeCutProof s) (unit : MixedSubstitution.Code c s (Map.identityMap c))
    {next : NativeCutProof s} (move : Compatible innermostCutRoots (body.underSubstitution s unit) next) :
    ReductionJoin NativeWithCutSpecialization body next := by
  rcases compatible_from_cut_frame (bareCut body unit) move rfl with atRoot | ⟨changed, inside, rfl⟩
  · obtain ⟨original, proofEq, rfl⟩ := structuralRoot_from_frame (bareCut body unit) atRoot rfl
    change body.proof = original.allowCuts at proofEq
    have sameBody : body = packedCutFree original := congrArg (NativeCutProof.mk body.type body.member) proofEq
    rw [sameBody]
    exact nativeIdentity_structural_join_all original unit
  · exact ⟨changed, .single (include_structural inside), .single (include_literal (.eraseIdentity changed unit))⟩

private theorem fuse_against_structural {old middle : Presheaf.{0}} {source : Telescope old k}
    (body : NativeCutProof source) (intermediate : Telescope middle m)
    {firstMap : Map middle old} {nextMap : Map c middle}
    (firstCode : MixedSubstitution.Code middle source firstMap) (nextCode : MixedSubstitution.Code c intermediate nextMap)
    {next : NativeCutProof s}
    (move : Compatible innermostCutRoots ((body.underSubstitution intermediate firstCode).underSubstitution s nextCode) next) :
    ReductionJoin NativeWithCutSpecialization (body.underSubstitution s (firstCode.precompose nextMap)) next := by
  rcases compatible_from_cut_frame (bareCut (body.underSubstitution intermediate firstCode) nextCode) move rfl with
    outside | ⟨inner, under, rfl⟩
  · obtain ⟨body, proofEq, _⟩ := structuralRoot_from_frame (bareCut (body.underSubstitution intermediate firstCode) nextCode) outside rfl
    have cuts := (congrArg NativeJudgement.explicitCuts proofEq).trans (NativeJudgement.allowCuts_count body)
    change _ + 1 = 0 at cuts
    omega
  · rcases compatible_from_cut_frame (bareCut body firstCode) under rfl with atInner | ⟨changed, inside, rfl⟩
    · obtain ⟨_, _, rfl⟩ := structuralRoot_from_frame (bareCut body firstCode) atInner rfl
      obtain ⟨common, staged, direct⟩ := nativeComposite_structural_join_all body intermediate s firstCode nextCode
      exact ⟨common, (structural_path (body.structuralSpecialization_reaches s (firstCode.precompose nextMap))).trans direct,
        (structural_path ((body.structuralSpecialization intermediate firstMap).structuralSpecialization_reaches s nextCode)).trans staged⟩
    · exact ⟨changed.underSubstitution s (firstCode.precompose nextMap),
        .single (include_structural (inside.underSubstitution s (firstCode.precompose nextMap))),
        .single (include_literal (.fuse intermediate changed firstCode nextCode))⟩

/-- All structural competitors of a literal unit or fusion root
join. The competitor can contract the same cut, the inner cut of
a fusion, or an arbitrary position below them. -/
theorem literalRoot_structuralContext_peak {first left right : NativeCutProof s}
    (literal : LiteralNativeUnitalCut first left) (structural : Compatible innermostCutRoots first right) :
    ReductionJoin NativeWithCutSpecialization left right := by
  cases literal with
  | eraseIdentity body code => exact erase_against_structural left code structural
  | fuse intermediate body first next => exact fuse_against_structural body intermediate first next structural

private theorem cut_specialization_zero {old : Presheaf.{0}} {source : Telescope old k}
    (body : NativeCutProof source) (map : Map c old) : (body.structuralSpecialization s map).proof.explicitCuts = 0 :=
  NativeJudgement.allowCuts_count _

private theorem specializedBoundary_sources_zero {first : NativeCutProof s} {next : NativeJudgement true s first.member}
    (move : specializedBoundaryRoots.moves first.proof next) :
    first.proof.explicitCuts = 0 := by
  rcases move with (principal | specializedPath) | specializedOrdinary
  · have actual : boundaryPrincipalPackedRoots.moves first ⟨first.type, first.member, next⟩ := principal
    obtain ⟨_, read⟩ := boundaryPrincipalPackedRoots_cutFree actual
    exact (congrArg NativeJudgement.explicitCuts read).trans (NativeJudgement.allowCuts_count _)
  · have root : PathSpecializationReplay first ⟨first.type, first.member, next⟩ := specializedPath
    have zero {lower upper : NativeCutProof s} (replay : PathSpecializationReplay lower upper) : lower.proof.explicitCuts = 0 := by
      cases replay
      exact NativeJudgement.allowCuts_count _
    exact zero root
  · have root : OrdinarySpecializationReplay first ⟨first.type, first.member, next⟩ := specializedOrdinary
    have zero {lower upper : NativeCutProof s} (replay : OrdinarySpecializationReplay lower upper) : lower.proof.explicitCuts = 0 := by
      cases replay
      exact NativeJudgement.allowCuts_count _
    exact zero root

private theorem bare_ne_zero (cut : BareCut c) : (cut.pack s).proof.explicitCuts ≠ 0 := by
  change cut.body.proof.explicitCuts + 1 ≠ 0
  omega

private theorem identityView_none {first next : NativeCutProof s} (move : IdentityErasure first next) :
    cutView first = none := by cases move; rfl

private theorem ascribedFusionView_none {first next : NativeCutProof s} (move : LiteralNativeCutFusion first next) :
    cutView first = none := by cases move; rfl

private theorem suppliedSource_zero {first next : NativeCutProof s} (move : SuppliedUnitalStep first next) :
    first.proof.explicitCuts = 0 := by cases move; rfl

private theorem identitySpecializationSource_zero {first next : NativeCutProof s} (move : IdentitySpecializationCoherence first next) :
    first.proof.explicitCuts = 0 := by
  cases move with
  | witnessed proof overhead prior =>
    exact (suppliedRetagPath_invariants prior).2.1.symm.trans (cut_specialization_zero _ _)

private theorem boundarySpecializationSource_zero {first next : NativeCutProof s}
    (move : boundaryHeadSpecializationPackedRoots.moves first next) : first.proof.explicitCuts = 0 := by
  have actual : PrincipalSpecializationReplay boundaryHeadPackedRoots first next := move
  cases actual
  exact cut_specialization_zero _ _

private theorem compositeSpecializationSource_zero {first next : NativeCutProof s} (move : CompositeSpecializationCoherence first next) :
    first.proof.explicitCuts = 0 := by
  cases move with
  | witnessed middle body first next nonleaf prior =>
    exact (suppliedRetagPath_invariants prior).2.1.symm.trans (cut_specialization_zero _ _)

private theorem leafSpecializationSource_zero {first next : NativeCutProof s} (move : LeafSpecializationCoherence first next) :
    first.proof.explicitCuts = 0 := by
  cases move with
  | witnessed proof leaf restores prior =>
    exact (suppliedRetagPath_invariants prior).2.1.symm.trans (cut_specialization_zero _ _)
  | composite body middle first next leaf count prior =>
    exact (suppliedRetagPath_invariants prior).2.1.symm.trans (cut_specialization_zero _ _)

/-- On a bare cut the only roots of the actual mixed system are the
original structural contraction and the literal identity/fusion rules.
The remaining roots are cut-free or have an outer conversion. -/
theorem mixedRoot_from_bareCut (cut : BareCut c) {next : NativeCutProof s}
    (root : PackedRootStep cutSpecializationPackedRoots (cut.pack s) next) :
    PackedRootStep innermostCutRoots (cut.pack s) next ∨ LiteralNativeUnitalCut (cut.pack s) next := by
  obtain ⟨after, rfl, root⟩ := root
  rcases root with ((structural | ((((native | literal) | supplied) | identity) | boundary)) | composite) | leaf
  · exact .inl ⟨after, rfl, structural⟩
  · rcases native with (specialized | identity) | ascribed
    · exact (bare_ne_zero cut (specializedBoundary_sources_zero specialized)).elim
    · have noCut := identityView_none identity
      rw [cutView_pack] at noCut
      cases noCut
    · have noCut := ascribedFusionView_none ascribed
      rw [cutView_pack] at noCut
      cases noCut
  · exact .inr literal
  · exact (bare_ne_zero cut (suppliedSource_zero supplied)).elim
  · exact (bare_ne_zero cut (identitySpecializationSource_zero identity)).elim
  · exact (bare_ne_zero cut (boundarySpecializationSource_zero boundary)).elim
  · exact (bare_ne_zero cut (compositeSpecializationSource_zero composite)).elim
  · exact (bare_ne_zero cut (leafSpecializationSource_zero leaf)).elim

private theorem packedRoot_compatible {roots : NativeJudgement.RootRelation} {first next : NativeCutProof s}
    (move : PackedRootStep roots first next) : Compatible roots first next := by
  obtain ⟨_, rfl, root⟩ := move
  cases first
  exact .atProof (.root root)

private theorem literalRoot_pureContext_peak {first left right : NativeCutProof s}
    (literal : LiteralNativeUnitalCut first left) (competing : PureNativeUnitalCut first right) :
    ReductionJoin NativeWithCutSpecialization left right :=
  (NativeJudgement.pureNativeUnitalCut_rootPeaks literal competing).map id
    (fun move => nativeWithCutSpecialization_iff_compatible.mpr (move.weakenRoots (larger := cutSpecializationPackedRoots)
      (fun edge => .inl (.inl (.inr (.inl (.inl (.inl (.inr edge)))))))))

private theorem erase_against_mixed (body : NativeCutProof s) (unit : MixedSubstitution.Code c s (Map.identityMap c))
    {next : NativeCutProof s} (move : Compatible cutSpecializationPackedRoots (body.underSubstitution s unit) next) :
    ReductionJoin NativeWithCutSpecialization body next := by
  rcases compatible_from_cut_frame (bareCut body unit) move rfl with atRoot | ⟨changed, under, rfl⟩
  · rcases mixedRoot_from_bareCut (bareCut body unit) atRoot with structural | literal
    · exact erase_against_structural body unit (packedRoot_compatible structural)
    · exact literalRoot_pureContext_peak (.eraseIdentity body unit) literal.compatible
  · exact ⟨changed, .single (nativeWithCutSpecialization_iff_compatible.mpr under),
      .single (include_literal (.eraseIdentity changed unit))⟩

private theorem fuse_against_mixed {old middle : Presheaf.{0}} {source : Telescope old k}
    (body : NativeCutProof source) (intermediate : Telescope middle m)
    {firstMap : Map middle old} {nextMap : Map c middle}
    (firstCode : MixedSubstitution.Code middle source firstMap) (nextCode : MixedSubstitution.Code c intermediate nextMap)
    {next : NativeCutProof s}
    (move : Compatible cutSpecializationPackedRoots ((body.underSubstitution intermediate firstCode).underSubstitution s nextCode) next) :
    ReductionJoin NativeWithCutSpecialization (body.underSubstitution s (firstCode.precompose nextMap)) next := by
  rcases compatible_from_cut_frame (bareCut (body.underSubstitution intermediate firstCode) nextCode) move rfl with
    atRoot | ⟨inner, under, rfl⟩
  · rcases mixedRoot_from_bareCut (bareCut (body.underSubstitution intermediate firstCode) nextCode) atRoot with structural | literal
    · exact fuse_against_structural body intermediate firstCode nextCode (packedRoot_compatible structural)
    · exact literalRoot_pureContext_peak (.fuse intermediate body firstCode nextCode) literal.compatible
  · rcases compatible_from_cut_frame (bareCut body firstCode) under rfl with atInner | ⟨changed, inside, rfl⟩
    · rcases mixedRoot_from_bareCut (bareCut body firstCode) atInner with structural | literal
      · exact fuse_against_structural body intermediate firstCode nextCode
          ((packedRoot_compatible structural).underSubstitution s nextCode)
      · exact literalRoot_pureContext_peak (.fuse intermediate body firstCode nextCode) (literal.compatible.underSubstitution s nextCode)
    · exact ⟨changed.underSubstitution s (firstCode.precompose nextMap),
        .single (nativeWithCutSpecialization_iff_compatible.mpr (inside.underSubstitution s (firstCode.precompose nextMap))),
        .single (include_literal (.fuse intermediate changed firstCode nextCode))⟩

/-- Literal native unit erasure and cut fusion join every competitor
of the full mixed system when the literal step occurs at the root.
Head and adjacent-cut competitors are classified by the actual bare
cut view; deeper competitors commute with the literal cut move. -/
theorem literalCutRootPeaks_fullMixed : CutSpecializationPeaksFor literalNativeUnitalCutPackedRoots.align := by
  intro c n s A value first left right root competing
  have typed := nativeWithCutSpecialization_iff_compatible.mp competing
  have literal : LiteralNativeUnitalCut ⟨A, value, first⟩ ⟨A, value, left⟩ := root
  generalize sameFirst : (⟨A, value, first⟩ : NativeCutProof s) = initial at literal typed
  generalize sameLeft : (⟨A, value, left⟩ : NativeCutProof s) = result at literal ⊢
  cases literal with
  | eraseIdentity body code => exact erase_against_mixed result code typed
  | fuse intermediate body first next => exact fuse_against_mixed body intermediate first next typed

/-- The structural-root obligations are exactly the compatibility
of structural specialization of a cut-free body with one competing
mixed move in that body. The competitor may introduce fresh cuts. -/
def StructuralBodyPeaks : Prop :=
  ∀ {old new : Presheaf.{0}} {k n : Nat} {source : Telescope old k} {target : Telescope new n}
    {A : Small old} {value : Section A} (body : NativeJudgement false source value)
    {change : Map new old} (code : MixedSubstitution.Code new source change) {next : NativeCutProof source},
    NativeWithCutSpecialization (packedCutFree body) next →
      ReductionJoin NativeWithCutSpecialization ((packedCutFree body).structuralSpecialization target change)
        (next.underSubstitution target code)

private theorem structuralSpecialization_exact {old : Presheaf.{0}} {source : Telescope old k}
    {A : Small old} {value : Section A} (body : NativeJudgement false source value) (change : Map c old) :
    (packedCutFree body).structuralSpecialization s change = ⟨_, _, (body.eliminateAlong s change).allowCuts⟩ := by
  change NativeCutProof.mk _ _ (body.allowCuts.normalizeCuts.eliminateAlong s change).allowCuts = _
  rw [NativeJudgement.normalizeCuts_allowCuts]

theorem structuralRootPeaks_iff_bodyPeaks : CutSpecializationPeaksFor innermostCutRoots ↔ StructuralBodyPeaks := by
  constructor
  · intro peaks old new k n source target A value body change code next competing
    have wrapped := (nativeWithCutSpecialization_iff_compatible.mp competing).underSubstitution target code
    have join := peaks (NativeJudgement.InnermostCutRoot.contract code body)
      (nativeWithCutSpecialization_iff_compatible.mpr wrapped)
    exact (structuralSpecialization_exact body change).symm ▸ join
  · intro peaks c n s A value first left right root competing
    have actual : NativeJudgement.InnermostCutRoot first left := root
    cases actual with
    | contract code body =>
      have other := nativeWithCutSpecialization_iff_compatible.mp competing
      let cut := bareCut (packedCutFree body) code
      have original : Compatible innermostCutRoots (cut.pack s) ⟨_, _, (body.eliminateAlong s cut.map).allowCuts⟩ :=
        .atProof (.root (NativeJudgement.InnermostCutRoot.contract code body))
      rcases compatible_from_cut_frame cut other rfl with atRoot | ⟨next, under, rfl⟩
      · rcases mixedRoot_from_bareCut cut atRoot with otherStructural | literal
        · obtain ⟨_, _, rfl⟩ := structuralRoot_from_frame cut otherStructural rfl
          have originalPath : ReductionPath NativeWithCutSpecialization
              ((packedCutFree body).structuralSpecialization s cut.map) (cut.body.structuralSpecialization s cut.map) := .refl _
          exact ⟨_, structuralSpecialization_exact body cut.map ▸ originalPath, .refl _⟩
        · exact (literalRoot_structuralContext_peak literal original).symm
      · have join := peaks (target := s) body code (nativeWithCutSpecialization_iff_compatible.mpr under)
        exact structuralSpecialization_exact body _ ▸ join

/-- For the full mixed system the literal root obligation is already
discharged. The structural obligation can use the exact body criterion. -/
theorem nativeWithCutSpecialization_confluent_of_remainingPeaks
    (bodies : StructuralBodyPeaks) (native : CutSpecializationPeaksFor nativeFusionRoots)
    (supplied : CutSpecializationPeaksFor suppliedUnitalRoots.align)
    (identity : CutSpecializationPeaksFor identitySpecializationRoots.align)
    (boundary : CutSpecializationPeaksFor boundaryHeadSpecializationPackedRoots.align)
    (composite : CutSpecializationPeaksFor compositeSpecializationRoots.align)
    (leaf : CutSpecializationPeaksFor leafSpecializationRoots.align)
    {first left right : NativeCutProof s} (fromLeft : ReductionPath NativeWithCutSpecialization first left)
    (fromRight : ReductionPath NativeWithCutSpecialization first right) : ReductionJoin NativeWithCutSpecialization left right :=
  nativeWithCutSpecialization_confluent_iff.mpr
    ⟨structuralRootPeaks_iff_bodyPeaks.mpr bodies, native, literalCutRootPeaks_fullMixed,
      supplied, identity, boundary, composite, leaf⟩ fromLeft fromRight

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof
