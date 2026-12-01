import CubicalNativeContextualCutFusion
import CubicalNativeMixedCompletion

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)
open NativeCutProof (NativeWithCutFusion NativeWithCutSpecialization CompiledReadingConversion
  SymmetricConversion CompletedMixedStep CompletedMixedProof ofReading completedMixed)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}
  {host : Host}

/-- Annotation contractions may carry their exact native conversion
even when the two literal decorated outputs differ. -/
def witnessedMixedAnnotationRules (host : Host) : RootRelation :=
  ⟨fun before after => AnnotationRoot before after ∧
    ∃ actual : CutBoundary.PrincipalComputation host before after,
      CompiledReadingConversion actual.before actual.after fusionReplayComputations⟩

private def checkedMixedReplayBasis (host : Host) : RootRelation :=
  ⟨fun before after => (replayableWrittenFusion host).moves before after ∨
    (witnessedMixedAnnotationRules host).moves before after⟩

private def checkedMixedReplayCore (host : Host) : RootRelation :=
  ⟨fun before after => (checkedMixedReplayBasis host).moves before after ∨
    IdentityFusionRoot host before after ∨ (scriptFusionFrameRepairRules host).moves before after⟩

/-- The original principal rules, checked administrative rules, and
the witnessed end-point and fusion repairs. The host and its selected
conversions are kept when replaying the literal native cuts. -/
def checkedPrincipalMixedRules (host : Host) : RootRelation :=
  withReplayableCutShortcuts (checkedMixedReplayCore host) host

private theorem fusionRoot_in_checkedScript {first next : CutSource s decls}
    (move : (replayableWrittenFusion host).moves first next) :
    (checkedScriptComputations host).moves first next := by
  have liftCore : (coreWithEndpointAndFrameRepairs host).moves first next →
      (checkedScriptComputations host).moves first next :=
    fun step => .inl (.inl (.inl (.inl step)))
  rcases move with (original | endpoint | annotation) | fusion
  · rcases original with (principal | identity) | alias
    · exact liftCore (.inl (.inl (.inl principal)))
    · exact .inl (.inl (.inl (.inr identity)))
    · exact .inl (.inr alias)
  · exact liftCore (.inl (.inr endpoint))
  · obtain ⟨shape, read, before, after⟩ := annotation
    exact .inr ⟨shape, ⟨⟨read, read, before, after, rfl⟩⟩⟩
  · exact liftCore (.inl (.inl (.inr fusion)))

private theorem basis_in_checkedScript {first next : CutSource s decls}
    (move : (checkedMixedReplayBasis host).moves first next) :
    (checkedScriptComputations host).moves first next := by
  rcases move with old | ⟨shape, actual, _⟩
  · exact fusionRoot_in_checkedScript old
  · exact .inr ⟨shape, ⟨actual⟩⟩

private theorem core_in_checkedScript {first next : CutSource s decls}
    (move : (checkedMixedReplayCore host).moves first next) :
    (checkedScriptComputations host).moves first next := by
  rcases move with basis | bridge | repair
  · exact basis_in_checkedScript basis
  · exact .inl (.inl (.inr bridge))
  · exact .inl (.inl (.inl (.inl (.inr repair))))

private def checkedPeak {beta endpoint : CutSource s decls}
    {changed : CutSource s.dimension decls.dimensionExtension}
    (peak : CheckedBetaCutPeak (checkedMixedReplayCore host) host beta endpoint changed) :
    CheckedBetaCutPeak (checkedScriptComputations host) host beta endpoint changed :=
  ⟨peak.fork, peak.oriented, core_in_checkedScript peak.change, peak.checked, peak.lost⟩

theorem checkedPrincipalMixedRoots_subset (host : Host) :
    ∀ {site : Presheaf.{0}} {k : Nat} {scope : Telescope site k} {variables : VariableDeclarations scope}
      {first next : CutSource scope variables},
      (checkedPrincipalMixedRules host).moves first next → (checkedScriptWithCutRepair host).moves first next := by
  intro _ _ _ _ _ _ move
  rcases move with ordinary | ⟨source, actual, scripts⟩
  · exact .inl (core_in_checkedScript ordinary)
  · refine .inr ⟨source, ?_, scripts⟩
    cases actual with
    | toEndpoint peak oriented => exact .toEndpoint (checkedPeak peak) oriented
    | toCut peak oriented => exact .toCut (checkedPeak peak) oriented

theorem checkedPrincipalMixed_rank_lt {first next : ScriptClass s decls}
    (step : QuotientScriptStep (checkedPrincipalMixedRules host) first next) :
    ComputationOrder (quotientComputationRank next) (quotientComputationRank first) :=
  checkedScriptWithCutRepair_rank_decreases (step.weakenRoots (checkedPrincipalMixedRoots_subset host))

theorem checkedPrincipalMixed_sound (host : Host) : RootSound (checkedPrincipalMixedRules host) host :=
  fun step => checkedScriptWithCutRepair_sound host (checkedPrincipalMixedRoots_subset host step)

private theorem basis_replays (host : Host) :
    RootsReplayNatively host (checkedMixedReplayBasis host) fusionReplayComputations (checkedMixedReplayBasis host) := by
  intro c n s decls first next move
  refine ⟨.root move, ?_⟩
  intro read checked
  rcases move with admitted | ⟨_, actual, replay⟩
  · exact (replayableWrittenFusion_replays host admitted).recheck checked
  · exact ⟨actual.after, actual.targetAt, sameReading actual.sourceAt checked ▸ replay⟩

private theorem basis_sound (host : Host) : RootSound (checkedMixedReplayBasis host) host :=
  fun step => checkedScriptComputations_sound host (basis_in_checkedScript step)

private theorem identityFusion_expands {first next : CutSource s decls} (move : IdentityFusionRoot host first next) :
    SourceConversion (withScriptChanges (checkedMixedReplayBasis host)) first next := by
  cases move with
  | bridge erase fuse =>
    have identity : (checkedMixedReplayBasis host).moves _ _ := .inl (.inl (.inl (.inl (.inr erase))))
    have contraction : (checkedMixedReplayBasis host).moves _ _ := .inl (.inr fuse)
    exact (expand_by_root identity).reverse.trans (expand_by_root contraction)

private theorem frameFusion_expands {first next : CutSource s decls}
    (move : (scriptFusionFrameRepairRules host).moves first next) :
    SourceConversion (withScriptChanges (checkedMixedReplayBasis host)) first next := by
  obtain ⟨original, repair, scripts⟩ := move
  have common : SourceConversion (withScriptChanges (checkedMixedReplayBasis host)) original first :=
    .single (.inl (.root (.inr scripts)))
  apply common.reverse.trans
  cases repair with
  | type fuse bridge =>
    rename_i annotation _ _
    have child := (identityFusion_expands bridge).map (CutSource.ascribeBuilt annotation)
      (ContextStep.ascribeBuilt annotation)
    exact child.reverse.trans (expand_by_root (.inl (.inr fuse)))
  | code fuse bridge =>
    rename_i annotation _ _
    have child := (identityFusion_expands bridge).map (CutSource.ascribeBuiltCode annotation)
      (ContextStep.ascribeBuiltCode annotation)
    exact child.reverse.trans (expand_by_root (.inl (.inr fuse)))

private theorem mixed_replay_expands {first next : ScriptClass s decls}
    (path : ScriptClassConversion (checkedPrincipalMixedRules host) first next) :
    ScriptClassConversion (checkedMixedReplayBasis host) first next := by
  have includes : IncludesEndpointRepair (checkedMixedReplayCore host) host :=
    fun edge => .inl (.inl (replayableWrittenFusion_includesEndpoints host edge))
  have core : ScriptClassConversion (checkedMixedReplayCore host) first next :=
    path.of_root_expansions (old := checkedPrincipalMixedRules host) (nextRule := checkedMixedReplayCore host) (fun move =>
      move.elim expand_by_root (fun shortcut => endpointCutShortcut_expand shortcut includes))
  exact core.of_root_expansions (old := checkedMixedReplayCore host) (nextRule := checkedMixedReplayBasis host)
    (fun move => move.elim expand_by_root (fun repairs => repairs.elim identityFusion_expands frameFusion_expands))

private theorem mixed_includes_nativeFusion {first next : NativeCutProof s} (move : NativeWithCutFusion first next) :
    NativeWithCutSpecialization first next :=
  .inl (.inl (.inl (.inl (.inl (.inl move)))))

theorem nativeFusionConversion_completedMixedJoin {first next : NativeCutProof s}
    (path : SymmetricConversion NativeWithCutFusion first next) :
    ReductionJoin CompletedMixedStep (completedMixed first) (completedMixed next) := by
  apply NativeCutProof.completedMixed_join_iff_original.mpr
  exact path.lift id (fun edge => .single (edge.imp mixed_includes_nativeFusion mixed_includes_nativeFusion))

/-- Signed conversions in every actual source term position preserve
the selected inferred member and replay to joining literal native
emissions in the full mixed completion. -/
theorem checkedPrincipalMixed_replay {first next : ScriptClass s decls}
    (path : ScriptClassConversion (checkedPrincipalMixedRules host) first next)
    {reading : SurfaceReading s} (checked : readScriptClass host first = some reading) :
    ∃ result, readScriptClass host next = some result ∧ reading.inferredMember = result.inferredMember ∧
      ReductionJoin CompletedMixedStep (completedMixed (ofReading reading)) (completedMixed (ofReading result)) := by
  obtain ⟨result, rechecked, native⟩ := (mixed_replay_expands path).replay_nativeWith (basis_replays host)
    (basis_sound host) checked
  exact ⟨result, rechecked, native.preserves_inferred, nativeFusionConversion_completedMixedJoin native⟩

theorem checkedPrincipalMixed_replays_signedStep {first next : ScriptClass s decls}
    (step : QuotientScriptStep (checkedPrincipalMixedRules host) first next ∨
      QuotientScriptStep (checkedPrincipalMixedRules host) next first)
    {reading : SurfaceReading s} (checked : readScriptClass host first = some reading) :
    ∃ result, readScriptClass host next = some result ∧
      ReductionJoin CompletedMixedStep (completedMixed (ofReading reading)) (completedMixed (ofReading result)) := by
  obtain ⟨result, after, _, joined⟩ := checkedPrincipalMixed_replay (.single step) checked
  exact ⟨result, after, joined⟩

/-- The same comparison relates every pair of exact traces, with
the actual number and positions of cuts in the two source terms. -/
theorem checkedPrincipalMixed_replay_exactTraces {first next : CutSource s decls}
    (path : ScriptClassConversion (checkedPrincipalMixedRules host) (scriptClass first) (scriptClass next))
    {reading : SurfaceReading s} (checked : Derives host first reading) :
    ∃ result, Derives host next result ∧ reading.inferredMember = result.inferredMember ∧
      ∀ (left : ExactNativeTrace reading first.explicitCuts) (right : ExactNativeTrace result next.explicitCuts),
        ReductionJoin CompletedMixedStep (completedMixed left.atProof) (completedMixed right.atProof) := by
  obtain ⟨result, rechecked, native⟩ := (mixed_replay_expands path).replay_nativeWith (basis_replays host)
    (basis_sound host) checked.accepts
  refine ⟨result, eliminate_reflects host next result rechecked, native.preserves_inferred, fun left right => ?_⟩
  exact nativeFusionConversion_completedMixedJoin
    ((NativeCutProof.symmetricNativeFusion_of_structural left.reaches_compiled).trans
      (native.trans (NativeCutProof.symmetricNativeFusion_of_structural right.reaches_compiled).reverse))

theorem checkedPrincipalMixed_includes_principal {first next : CutSource s decls} (root : PrincipalRoot host first next) :
    (checkedPrincipalMixedRules host).moves first next :=
  .inl (.inl (.inl (.inl (.inl (.inl (.inl root))))))

theorem checkedPrincipalMixed_includes_fusion {first next : CutSource s decls} (root : CutFusionRoot host first next) :
    (checkedPrincipalMixedRules host).moves first next :=
  .inl (.inl (.inl (.inr root)))

private theorem witness_identicalAnnotation {first next : CutSource s decls}
    (annotation : AnnotationRoot first next) (actual : CutBoundary.PrincipalComputation host first next)
    (same : actual.before = actual.after) : (witnessedMixedAnnotationRules host).moves first next := by
  refine ⟨annotation, actual, ?_⟩
  rw [same]
  exact .refl _

theorem witnessedMixedAnnotation_builtType {first next : Expr .formation n s.dimensionCount}
    {body : CutSource s decls}
    (move : (certifiedAnnotationRules host).moves (.ascribeBuilt first body) (.ascribeBuilt next body)) :
    (witnessedMixedAnnotationRules host).moves (.ascribeBuilt first body) (.ascribeBuilt next body) := by
  obtain ⟨annotation, ⟨actual⟩⟩ := move
  exact witness_identicalAnnotation annotation actual
    (builtTypeAnnotation_sameCompilation actual.sourceAt actual.targetAt actual.reads)

theorem witnessedMixedAnnotation_pathFamily {first next : Expr .formation n (s.dimensionCount + 1)}
    {lower upper : CutSource s decls} {line : CutSource s.dimension decls.dimensionExtension}
    (move : (certifiedAnnotationRules host).moves (.pathAt first lower upper line) (.pathAt next lower upper line)) :
    (witnessedMixedAnnotationRules host).moves (.pathAt first lower upper line) (.pathAt next lower upper line) := by
  obtain ⟨annotation, ⟨actual⟩⟩ := move
  exact witness_identicalAnnotation annotation actual
    (pathFamilyAnnotation_sameCompilation actual.sourceAt actual.targetAt actual.reads)

theorem witnessedMixedAnnotation_kanFamily {arity : Nat}
    {first next : Expr .formation n (s.dimensionCount + 1)} {cap : CutSource s decls}
    {guards : Fin arity → WrittenFace s} {walls : ∀ i, WallSource (decls := decls) guards i}
    (move : (certifiedAnnotationRules host).moves (.compose first cap guards walls) (.compose next cap guards walls)) :
    (witnessedMixedAnnotationRules host).moves (.compose first cap guards walls) (.compose next cap guards walls) := by
  obtain ⟨annotation, ⟨actual⟩⟩ := move
  exact witness_identicalAnnotation annotation actual
    (kanFamilyAnnotation_sameCompilation actual.sourceAt actual.targetAt actual.reads)

/-- For an arbitrary host, the remaining annotation hypothesis talks
about actual native conversions of its original checked emissions. -/
def CertifiedAnnotationsReplayInMixed (host : Host) : Prop :=
  ∀ {site : Presheaf.{0}} {k : Nat} {scope : Telescope site k} {variables : VariableDeclarations scope}
    {first next : CutSource scope variables},
    (certifiedAnnotationRules host).moves first next → (witnessedMixedAnnotationRules host).moves first next

private theorem checkedScript_in_core (stable : CertifiedAnnotationsReplayInMixed host)
    {first next : CutSource s decls} (move : (checkedScriptComputations host).moves first next) :
    (checkedMixedReplayCore host).moves first next := by
  rcases move with (((core | identity) | bridge) | alias) | annotation
  · rcases core with ((principal | fusion) | endpoint) | frame
    · exact .inl (.inl (.inl (.inl (.inl (.inl principal)))))
    · exact .inl (.inl (.inr fusion))
    · exact .inl (.inl (.inl (.inr (.inl endpoint))))
    · exact .inr (.inr frame)
  · exact .inl (.inl (.inl (.inl (.inl (.inr identity)))))
  · exact .inr (.inl bridge)
  · exact .inl (.inl (.inl (.inl (.inr alias))))
  · exact .inl (.inr (stable annotation))

private def mixedReplayPeak (stable : CertifiedAnnotationsReplayInMixed host)
    {beta endpoint : CutSource s decls} {changed : CutSource s.dimension decls.dimensionExtension}
    (peak : CheckedBetaCutPeak (checkedScriptComputations host) host beta endpoint changed) :
    CheckedBetaCutPeak (checkedMixedReplayCore host) host beta endpoint changed :=
  ⟨peak.fork, peak.oriented, checkedScript_in_core stable peak.change, peak.checked, peak.lost⟩

theorem checkedPrincipalMixed_includes_full_of_annotations (stable : CertifiedAnnotationsReplayInMixed host) :
    ∀ {site : Presheaf.{0}} {k : Nat} {scope : Telescope site k} {variables : VariableDeclarations scope}
      {first next : CutSource scope variables},
      (checkedScriptWithCutRepair host).moves first next → (checkedPrincipalMixedRules host).moves first next := by
  intro _ _ _ _ _ _ move
  rcases move with original | ⟨source, actual, scripts⟩
  · exact .inl (checkedScript_in_core stable original)
  · refine .inr ⟨source, ?_, scripts⟩
    cases actual with
    | toEndpoint peak oriented => exact .toEndpoint (mixedReplayPeak stable peak) oriented
    | toCut peak oriented => exact .toCut (mixedReplayPeak stable peak) oriented

/-- With the actual annotation replays supplied, the entire existing
checked written computation and repair relation is covered, including
arbitrarily nested reductions and backward conversions. -/
theorem fullCheckedScript_replays_completedMixed (stable : CertifiedAnnotationsReplayInMixed host)
    {first next : ScriptClass s decls} (path : ScriptClassConversion (checkedScriptWithCutRepair host) first next)
    {reading : SurfaceReading s} (checked : readScriptClass host first = some reading) :
    ∃ result, readScriptClass host next = some result ∧ reading.inferredMember = result.inferredMember ∧
      ReductionJoin CompletedMixedStep (completedMixed (ofReading reading)) (completedMixed (ofReading result)) := by
  have widen {a b : ScriptClass s decls} (step : QuotientScriptStep (checkedScriptWithCutRepair host) a b) :
      QuotientScriptStep (checkedPrincipalMixedRules host) a b :=
    step.weakenRoots (checkedPrincipalMixed_includes_full_of_annotations stable)
  have lifted : ScriptClassConversion (checkedPrincipalMixedRules host) first next :=
    path.lift id (fun edge => .single (edge.imp widen widen))
  exact checkedPrincipalMixed_replay lifted checked

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
