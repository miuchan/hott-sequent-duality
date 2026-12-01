import CubicalLexicalDirectScriptPrincipalPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

theorem scriptComputation_includesIdentityAscription (host : Host) :
    IncludesIdentityAscription (scriptComputationRules host) host :=
  fun move => .inl (.inl (.inl (.inr move)))

theorem scriptComputation_includesIdentityFusion (host : Host) :
    IncludesIdentityFusion (scriptComputationRules host) host :=
  fun move => .inl (.inl (.inr move))

theorem scriptComputation_includesCutFusion (host : Host) {source target : CutSource scope decls}
    (move : CutFusionRoot host source target) : (scriptComputationRules host).moves source target :=
  .inl (.inl (.inl (.inl (.inl (.inr move)))))

theorem scriptComputation_includesAlias (host : Host) {source target : CutSource scope decls}
    (move : AscriptionAliasRoot host writtenFormationRank source target) :
    (scriptComputationRules host).moves source target :=
  .inl (.inr move)

private theorem observedExpected {goal : ExpectedType context} (selected : SurfaceAt scope goal.form) :
    inferredExpected (SurfaceReading.ofDecorated selected.term).inferredMember = goal :=
  congrArg inferredExpected (SurfaceAt.literalReading selected)

/-- A checked change to a built ascription keeps its literal
expected formation, even when the written codes differ. -/
theorem checkedAscription_retainsExpected
    {old new : Expr .formation count scope.dimensionCount} {body : CutSource scope decls}
    {goal : ExpectedType context} {metadata : Option (ExpectedType.StandardPathHead goal)}
    (oldAt : Forms host scope decls old ⟨goal, metadata⟩) {result : SurfaceReading scope}
    (accepted : Derives host (.ascribeBuilt old body) result)
    (changed : ContextualEquality host (.ascribeBuilt old body) (.ascribeBuilt new body)) :
    ∃ nextMetadata, Forms host scope decls new ⟨goal, nextMetadata⟩ := by
  obtain ⟨_, selected, operand, chosen⟩ := Derives.ascribed_operand oldAt accepted
  obtain ⟨_, moved, same⟩ := changed.transport (Derives.ascribeBuilt oldAt operand chosen)
  cases moved with
  | @ascribeBuilt _ _ _ _ _ _ formed _ nextSelected nextAt _ _ =>
    have expectedSame : goal = formed.expected :=
      (observedExpected selected).symm.trans ((congrArg inferredExpected same).trans (observedExpected nextSelected))
    cases formed with
    | mk nextGoal nextMetadata =>
      cases expectedSame
      exact ⟨nextMetadata, nextAt⟩

theorem IdentityAscriptionRoot.replayAnnotation
    {old new : Expr .formation count scope.dimensionCount} {body : CutSource scope decls}
    (erase : IdentityAscriptionRoot host (.ascribeBuilt old body) body)
    (changed : ContextualEquality host (.ascribeBuilt old body) (.ascribeBuilt new body)) :
    IdentityAscriptionRoot host (.ascribeBuilt new body) body := by
  cases erase with
  | erase oldAt operand identity =>
    obtain ⟨checked⟩ := (IdentityAscriptionRoot.erase oldAt operand identity).exact
    obtain ⟨_, nextAt⟩ := checkedAscription_retainsExpected oldAt checked.sourceAt changed
    exact .erase nextAt operand identity

theorem IdentityAscriptionRoot.scriptComputation_annotation_join {source first next : CutSource scope decls}
    (annotationSound : RootSound annotationRules host)
    (erase : IdentityAscriptionRoot host source first) (change : AnnotationRoot source next) :
    ReductionJoin (ContextStep (scriptComputationRules host)) first next := by
  cases erase with
  | erase formed accepted identity =>
    cases change with
    | ascribeBuilt _ moved =>
      have exactErase := IdentityAscriptionRoot.erase formed accepted identity
      exact ⟨_, .refl _, .single (.root (scriptComputation_includesIdentityAscription host
        (exactErase.replayAnnotation (annotationSound (.ascribeBuilt _ moved)))))⟩

private theorem ascriptionRoot_cases {written : Expr .formation count scope.dimensionCount}
    {body target : CutSource scope decls}
    (move : (scriptComputationRules host).moves (.ascribeBuilt written body) target) :
    (scriptEndpointRepairRules host).moves (.ascribeBuilt written body) target ∨
      CutFusionRoot host (.ascribeBuilt written body) target ∨
      IdentityAscriptionRoot host (.ascribeBuilt written body) target ∨
      AscriptionAliasRoot host writtenFormationRank (.ascribeBuilt written body) target ∨
      AnnotationRoot (.ascribeBuilt written body) target := by
  rcases move with (((((principal | fusion) | repair) | erase) | bridge) | alias) | annotation
  · cases principal
  · exact .inr (.inl fusion)
  · exact .inl repair
  · exact .inr (.inr (.inl erase))
  · cases bridge with
    | bridge erase fusion =>
      cases erase
      cases fusion
  · exact .inr (.inr (.inr (.inl alias)))
  · exact .inr (.inr (.inr (.inr annotation)))

/-- An identity deletion commutes with a proper body step, another
identity, a checked alias, a typed fusion, or a same-root written
annotation change. Only a competing endpoint repair is passed on. -/
theorem IdentityAscriptionRoot.scriptComputation_peak_cases {source first next : CutSource scope decls}
    (annotationSound : RootSound annotationRules host)
    (erase : IdentityAscriptionRoot host source first) (competing : ContextStep (scriptComputationRules host) source next) :
    ReductionJoin (ContextStep (scriptComputationRules host)) first next ∨
      (scriptEndpointRepairRules host).moves source next := by
  cases erase with
  | erase formed accepted identity =>
    have exactErase := IdentityAscriptionRoot.erase formed accepted identity
    cases competing with
    | ascribeBuilt _ inner =>
      exact .inl (exactErase.child_join (scriptComputation_sound host annotationSound)
        (scriptComputation_includesIdentityAscription host) (.single inner))
    | root alternative =>
      rcases ascriptionRoot_cases alternative with repair | fusion | erased | renamed | changed
      · exact .inr repair
      · exact .inl (exactErase.fusion_join fusion (scriptComputation_includesIdentityFusion host))
      · have same := exactErase.targets_equal erased
        exact .inl (same ▸ ReductionJoin.refl _ _)
      · exact .inl (exactErase.alias_join renamed (scriptComputation_includesIdentityAscription host))
      · exact .inl (exactErase.scriptComputation_annotation_join annotationSound changed)

private theorem aliasJoin_into_scriptComputation {first next : CutSource scope decls}
    (joined : ReductionJoin (ContextStep (withAscriptionAliases (scriptComputationRules host) host writtenFormationRank))
      first next) : ReductionJoin (ContextStep (scriptComputationRules host)) first next := by
  apply joined.map id
  apply ContextStep.weakenRoots
  intro _ _ _ _ _ _ move
  exact move.elim id (scriptComputation_includesAlias host)

theorem AscriptionAliasRoot.scriptComputation_fusion_join {source first next : CutSource scope decls}
    (alias : AscriptionAliasRoot host writtenFormationRank source first) (fusion : CutFusionRoot host source next) :
    ReductionJoin (ContextStep (scriptComputationRules host)) first next := by
  cases alias with
  | changeType oldAt newAt bodyAt chosen smaller =>
    cases fusion with
    | type premises initialAt =>
      have same := Option.some.inj (oldAt.accepts.symm.trans initialAt.accepts)
      have expected := congrArg Lexical.TypeReading.expected same
      cases expected
      obtain ⟨accepted⟩ := (CutFusionRoot.type premises initialAt).exact
      obtain ⟨_, _, targetOperand, targetChosen⟩ := Derives.ascribed_operand oldAt accepted.targetAt
      exact ⟨_, .single (.root (scriptComputation_includesCutFusion host (.type premises newAt))),
        .single (.root (scriptComputation_includesAlias host
          (.changeType oldAt newAt targetOperand targetChosen smaller)))⟩

theorem AscriptionAliasRoot.scriptComputation_annotation_join {source first next : CutSource scope decls}
    (annotationSound : RootSound annotationRules host)
    (alias : AscriptionAliasRoot host writtenFormationRank source first) (annotation : AnnotationRoot source next) :
    ScriptJoin (scriptComputationRules host) first next := by
  cases alias with
  | changeType oldAt newAt bodyAt chosen smaller =>
    cases annotation with
    | ascribeBuilt _ change =>
      obtain ⟨_, nextAt⟩ := checkedAscription_retainsExpected oldAt (.ascribeBuilt oldAt bodyAt chosen)
        (annotationSound (.ascribeBuilt _ change))
      exact checkedAscriptions_scriptJoin (scriptComputation_includesAlias host) newAt nextAt bodyAt chosen (.refl _)

/-- A checked alias is stable under all ascription competitors
apart from an endpoint repair at its original source. -/
theorem AscriptionAliasRoot.scriptComputation_peak_cases {source first next : CutSource scope decls}
    (annotationSound : RootSound annotationRules host)
    (alias : AscriptionAliasRoot host writtenFormationRank source first)
    (competing : ContextStep (scriptComputationRules host) source next) :
    ScriptJoin (scriptComputationRules host) first next ∨ (scriptEndpointRepairRules host).moves source next := by
  cases alias with
  | changeType oldAt newAt operand chosen smaller =>
    have exactAlias := AscriptionAliasRoot.changeType oldAt newAt operand chosen smaller
    cases competing with
    | ascribeBuilt _ inner =>
      have lifted := inner.weakenRoots (nextRule := withAscriptionAliases (scriptComputationRules host) host writtenFormationRank)
        (fun step => Or.inl step)
      exact .inl (.ofJoin (aliasJoin_into_scriptComputation
        (ascriptionAlias_body_join (scriptComputationRules host) (scriptComputation_sound host annotationSound)
          oldAt newAt operand chosen smaller (.single lifted))))
    | root alternative =>
      rcases ascriptionRoot_cases alternative with repair | fusion | erased | renamed | changed
      · exact .inr repair
      · exact .inl (.ofJoin (exactAlias.scriptComputation_fusion_join fusion))
      · exact .inl (.ofJoin (erased.alias_join exactAlias (scriptComputation_includesIdentityAscription host)).symm)
      · exact .inl (.ofJoin (aliasJoin_into_scriptComputation
          (exactAlias.sameRoot_join (scriptComputationRules host) writtenFormationRank_inj renamed)))
      · exact .inl (exactAlias.scriptComputation_annotation_join annotationSound changed)

/-- A written annotation changes only the selected field of its
shell. Proper computation in an operand is independent of that
field, including in an actual dependent Kan row. -/
theorem AnnotationRoot.scriptComputation_inner_join_or_root {source first next : CutSource scope decls}
    (annotation : AnnotationRoot source first) (competing : ContextStep (scriptComputationRules host) source next) :
    ReductionJoin (ContextStep (scriptComputationRules host)) first next ∨
      (scriptComputationRules host).moves source next := by
  cases annotation with
  | ascribe term changed =>
    cases competing with
    | root moved => exact .inr moved
  | ascribeCode term changed =>
    cases competing with
    | root moved => exact .inr moved
  | ascribeBuilt body changed =>
    cases competing with
    | root moved => exact .inr moved
    | ascribeBuilt _ inner =>
      exact .inl ⟨_, .single (.ascribeBuilt _ inner), .single (.root (.inr (.ascribeBuilt _ changed)))⟩
  | ascribeBuiltCode body changed =>
    cases competing with
    | root moved => exact .inr moved
    | ascribeBuiltCode _ inner =>
      exact .inl ⟨_, .single (.ascribeBuiltCode _ inner), .single (.root (.inr (.ascribeBuiltCode _ changed)))⟩
  | pathAt lower upper body changed =>
    cases competing with
    | root moved => exact .inr moved
    | pathLower _ _ _ inner =>
      exact .inl ⟨_, .single (.pathLower _ upper body inner),
        .single (.root (.inr (.pathAt _ upper body changed)))⟩
    | pathUpper _ _ _ inner =>
      exact .inl ⟨_, .single (.pathUpper _ lower body inner),
        .single (.root (.inr (.pathAt lower _ body changed)))⟩
    | pathBody _ _ _ inner =>
      exact .inl ⟨_, .single (.pathBody _ lower upper inner),
        .single (.root (.inr (.pathAt lower upper _ changed)))⟩
  | compose cap guards walls changed =>
    cases competing with
    | root moved => exact .inr moved
    | composeCap _ _ _ inner =>
      exact .inl ⟨_, .single (.composeCap _ guards walls inner),
        .single (.root (.inr (.compose _ guards walls changed)))⟩
    | composeWall _ _ _ position inner unchanged =>
      exact .inl ⟨_, .single (.composeWall _ cap guards position inner unchanged),
        .single (.root (.inr (.compose cap guards _ changed)))⟩

theorem AnnotationRoot.scriptComputation_sameRoot_join {source first next : CutSource scope decls}
    (left : AnnotationRoot source first) (right : AnnotationRoot source next) :
    ReductionJoin (ContextStep (scriptComputationRules host)) first next := by
  apply (annotation_confluent (.single (.root left)) (.single (.root right))).map id
  apply ContextStep.weakenRoots
  intro _ _ _ _ _ _ step
  exact .inr step

theorem ScriptJoin.symm {rule : RootRelation} {first next : CutSource scope decls}
    (join : ScriptJoin rule first next) : ScriptJoin rule next first := by
  obtain ⟨left, right, fromLeft, fromRight, same⟩ := join
  exact ⟨right, left, fromRight, fromLeft, same.symm⟩

private theorem AnnotationRoot.not_principal {source target : CutSource scope decls}
    (change : AnnotationRoot source target) : ¬ PrincipalRoot host source target := by
  intro principal
  cases change <;> cases principal

/-- Competing roots at a written annotation either join, or are
certified cut fusion or checked endpoint repair. -/
theorem AnnotationRoot.scriptComputation_root_join_cases {source first next : CutSource scope decls}
    (annotationSound : RootSound annotationRules host)
    (change : AnnotationRoot source first) (competing : (scriptComputationRules host).moves source next) :
    ScriptJoin (scriptComputationRules host) first next ∨
      CutFusionRoot host source next ∨ (scriptEndpointRepairRules host).moves source next := by
  rcases competing with (((((principal | fusion) | repair) | erase) | bridge) | alias) | annotation
  · rcases principal.scriptComputation_competing_root_cases (.inr change) with impossible | kan
    · exact (change.not_principal impossible).elim
    · exact .inl (principal.scriptComputation_kanFamily_join annotationSound kan).symm
  · exact .inr (.inl fusion)
  · exact .inr (.inr repair)
  · exact .inl (.ofJoin ((erase.scriptComputation_annotation_join annotationSound change).symm))
  · cases bridge with
    | bridge erase fusion =>
      cases erase
      cases fusion
      cases change
  · exact .inl (alias.scriptComputation_annotation_join annotationSound change).symm
  · exact .inl (.ofJoin (change.scriptComputation_sameRoot_join annotation))

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
