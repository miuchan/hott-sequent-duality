import CubicalLexicalDirectAliasNormalization

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (PrincipalComputation)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

private theorem normalizeNames_equality (host : Host) (term : CutSource scope decls) :
    ContextualEquality host term (normalizeNames host term) :=
  (normalizeNames_reaches host term).toEquality (checkedNameAliasRules_sound host)

private theorem normalized_computation {first next : CutSource scope decls}
    (checked : PrincipalComputation host first next) :
    Nonempty (PrincipalComputation host (normalizeNames host first) (normalizeNames host next)) := by
  obtain ⟨_, firstAt, firstRead⟩ := (normalizeNames_equality host first).transport checked.sourceAt
  obtain ⟨_, nextAt, nextRead⟩ := (normalizeNames_equality host next).transport checked.targetAt
  exact ⟨⟨_, _, firstAt, nextAt, firstRead.symm.trans (checked.reads.trans nextRead)⟩⟩

theorem CutFusionRoot.normalizeNames {first next : CutSource scope decls}
    (move : CutFusionRoot host first next) :
    CutFusionRoot host (normalizeNames host first) (normalizeNames host next) := by
  cases move with
  | type premises formed =>
    obtain ⟨replayed⟩ := premises.replayBody (checkedNameAliasRules_sound host) (normalizeNames_reaches host _)
    exact .type replayed formed
  | code premises formed =>
    obtain ⟨replayed⟩ := premises.replayBody (checkedNameAliasRules_sound host) (normalizeNames_reaches host _)
    exact .code replayed formed

private theorem IdentityAscriptionRoot.normalizeNames {first next : CutSource scope decls}
    (move : IdentityAscriptionRoot host first next) :
    IdentityAscriptionRoot host (normalizeNames host first) (normalizeNames host next) := by
  cases move with
  | erase formed body query =>
    exact (IdentityAscriptionRoot.erase formed body query).replayBody (normalizeNames_equality host _)

private theorem IdentityFusionRoot.normalizeNames {first next : CutSource scope decls}
    (move : IdentityFusionRoot host first next) :
    IdentityFusionRoot host (normalizeNames host first) (normalizeNames host next) := by
  cases move with
  | bridge erase fuse => exact .bridge erase.normalizeNames fuse.normalizeNames

theorem FusionFrameRepairRoot.normalizeNames {first next : CutSource scope decls}
    (move : FusionFrameRepairRoot host first next) :
    FusionFrameRepairRoot host (normalizeNames host first) (normalizeNames host next) := by
  cases move with
  | type fusion bridge => exact .type fusion.normalizeNames bridge.normalizeNames
  | code fusion bridge => exact .code fusion.normalizeNames bridge.normalizeNames

private theorem scriptFrame_normalizeNames {first next : CutSource scope decls}
    (move : (scriptFusionFrameRepairRules host).moves first next) :
    (scriptFusionFrameRepairRules host).moves (normalizeNames host first) (normalizeNames host next) := by
  obtain ⟨_, actual, recoding⟩ := move
  exact ⟨_, actual.normalizeNames, recoding.normalizeNames⟩

private theorem normalized_shortcut_join {source first next : CutSource scope decls}
    (alias : ContextStep (checkedNameAliasRules host) source next)
    (root : (checkedWithNameAliasRules host).moves (normalizeNames host source) (normalizeNames host first)) :
    ScriptJoin (checkedWithNameAliasRules host) first next := by
  have rechecked : (checkedWithNameAliasRules host).moves (normalizeNames host next) (normalizeNames host first) :=
    alias.normalizeNames_eq ▸ root
  have pathToNormal (term : CutSource scope decls) :
      ContextSteps (checkedWithNameAliasRules host) term (normalizeNames host term) :=
    (normalizeNames_reaches host term).lift id (fun step => .single (step.weakenRoots Or.inr))
  exact ⟨_, _, pathToNormal first, (pathToNormal next).trans (.single (.root rechecked)), .refl _⟩

/-- Normalize the names of the common staged body in both original
fusion certificates. The actual frame repair then replays between
the normalized representatives. -/
theorem scriptFusionFrame_checkedAlias_join {source first next : CutSource scope decls}
    (move : (scriptFusionFrameRepairRules host).moves source first)
    (alias : ContextStep (checkedNameAliasRules host) source next) :
    ScriptJoin (checkedWithNameAliasRules host) first next :=
  normalized_shortcut_join alias (.inl (.inl (.inl (.inl (.inl (.inl (.inr (scriptFrame_normalizeNames move))))))))

private theorem normalized_declaredPath_root
    {family : Expr .formation count (scope.dimensionCount + 1)}
    {lower upper : CutSource scope decls} {body : CutSource scope.dimension decls.dimensionExtension}
    {position : BoundSides.Dimension scope.dimensionCount} {next : CutSource scope decls}
    (move : PrincipalRoot host (.pathApply (.pathAt family lower upper body) position) next) :
    PrincipalRoot host (.pathApply (.pathAt family (normalizeNames host lower) (normalizeNames host upper)
      (normalizeNames host body)) position) (normalizeNames host next) := by
  cases move with
  | declaredPath familyAt lowerAt upperAt bodyAt checked position =>
    exact (declaredPath_beta_operands (checkedNameAliasRules_sound host) familyAt lowerAt upperAt bodyAt checked
      position (normalizeNames_reaches host _) (normalizeNames_reaches host _) (normalizeNames_reaches host _)).1
  | endpoint familyAt lowerAt upperAt bodyAt checked position side endpoint endpointAt =>
    have replayed := (declaredPath_endpoint_operands (checkedNameAliasRules_sound host) familyAt lowerAt upperAt
      bodyAt checked position side endpoint endpointAt (normalizeNames_reaches host _) (normalizeNames_reaches host _)
      (normalizeNames_reaches host _)).1
    cases side <;> exact replayed

noncomputable def CheckedEndpointFork.normalizeNames {beta endpoint : CutSource scope decls}
    (fork : CheckedEndpointFork host beta endpoint) :
    CheckedEndpointFork host (CutSource.normalizeNames host beta) (CutSource.normalizeNames host endpoint) where
  family := fork.family
  lower := CutSource.normalizeNames host fork.lower
  upper := CutSource.normalizeNames host fork.upper
  line := CutSource.normalizeNames host fork.line
  position := fork.position
  betaStep := normalized_declaredPath_root fork.betaStep
  endpointStep := normalized_declaredPath_root fork.endpointStep
  betaShape := congrArg (CutSource.normalizeNames host) fork.betaShape
  endpointShape := by
    obtain ⟨type, operand, same⟩ := fork.endpointShape
    exact ⟨type, CutSource.normalizeNames host operand, congrArg (CutSource.normalizeNames host) same⟩

theorem EndpointRepairRoot.normalizeNames {first next : CutSource scope decls}
    (move : EndpointRepairRoot host first next) :
    EndpointRepairRoot host (normalizeNames host first) (normalizeNames host next) := by
  cases move with
  | toEndpoint fork order => exact .toEndpoint fork.normalizeNames (by simpa only [normalizeNames_weight] using order)
  | toBeta fork order => exact .toBeta fork.normalizeNames (by simpa only [normalizeNames_weight] using order)

private theorem OuterAscriptionStep_normalizeNames {first next : CutSource scope decls}
    (move : CheckedOuterAscriptionStep host first next) :
    CheckedOuterAscriptionStep host (normalizeNames host first) (normalizeNames host next) := by
  cases move with
  | alias inner =>
    cases inner with
    | changeType oldType newType operand chosen smaller =>
      exact .alias ((AscriptionAliasRoot.changeType oldType newType operand chosen smaller).replayBody
        (normalizeNames_equality host _))
  | annotation change checked =>
    obtain ⟨replayed⟩ := normalized_computation checked
    exact .annotation change replayed

theorem endpointRepairAfterAscription_normalizeNames {first next : CutSource scope decls}
    (move : (endpointRepairAfterAscriptionRules host).moves first next) :
    (endpointRepairAfterAscriptionRules host).moves (normalizeNames host first) (normalizeNames host next) := by
  obtain ⟨before, after, repaired, changes, spelling⟩ := move
  obtain ⟨actual, original, recoded⟩ := repaired
  exact ⟨normalizeNames host before, normalizeNames host after,
    ⟨normalizeNames host actual, original.normalizeNames, recoded.normalizeNames⟩,
    changes.lift (normalizeNames host) (fun edge => .single (OuterAscriptionStep_normalizeNames edge)),
    spelling.normalizeNames⟩

theorem endpointRepairAfterAscription_checkedAlias_join {source first next : CutSource scope decls}
    (move : (endpointRepairAfterAscriptionRules host).moves source first)
    (alias : ContextStep (checkedNameAliasRules host) source next) :
    ScriptJoin (checkedWithNameAliasRules host) first next :=
  normalized_shortcut_join alias
    (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr (endpointRepairAfterAscription_normalizeNames move)))))))))

private theorem normalized_lost_ascription {first : Expr .formation count scope.dimensionCount}
    {body changed : CutSource scope decls}
    (move : (checkedScriptComputations host).moves (.ascribeBuilt first body) changed)
    (lost : ∀ code operand, changed ≠ .ascribeBuilt code operand) :
    (checkedScriptComputations host).moves
      (.ascribeBuilt first (normalizeNames host body)) (normalizeNames host changed) := by
  rcases move with (((((((principal | fusion) | endpoint) | frame) | erase) | bridge) | alias) | annotation)
  · cases principal
  · cases fusion with
    | type => exact (lost _ _ rfl).elim
  · exact .inl (.inl (.inl (.inl (.inl (.inr (endpointRepairAfterAscription_normalizeNames endpoint))))))
  · obtain ⟨earlier, frame, recoding⟩ := frame
    cases frame with
    | type fusion _ =>
      cases fusion
      exact (lost _ _ rfl).elim
    | code fusion _ =>
      obtain ⟨_, shape, _⟩ := recoding.symm.ascriptionShape
      cases shape
  · exact .inl (.inl (.inl (.inr erase.normalizeNames)))
  · cases bridge with
    | bridge erase fusion =>
      cases erase
      cases fusion
  · cases alias
    exact (lost _ _ rfl).elim
  · cases annotation.1
    exact (lost _ _ rfl).elim

private theorem normalized_lost_shell {written : CutSource scope decls}
    (lost : ∀ code operand, written ≠ .ascribeBuilt code operand) :
    ∀ code operand, normalizeNames host written ≠ .ascribeBuilt code operand := by
  intro code operand wrong
  cases written <;> first | exact lost _ _ rfl | cases wrong

private noncomputable def normalized_cut_peak {beta endpoint : CutSource scope decls}
    {changed : CutSource scope.dimension decls.dimensionExtension}
    (peak : CheckedBetaCutPeak (checkedScriptComputations host) host beta endpoint changed) :
    CheckedBetaCutPeak (checkedScriptComputations host) host (normalizeNames host beta)
      (normalizeNames host endpoint) (normalizeNames host changed) where
  fork := peak.fork.normalizeNames
  oriented := by simpa only [normalizeNames_weight] using peak.oriented
  change := normalized_lost_ascription peak.change peak.lost
  checked := .trans (.symm (normalizeNames_equality host _))
    (.trans peak.checked (normalizeNames_equality host _))
  lost := normalized_lost_shell peak.lost

theorem EndpointCutShortcut.normalizeNames {first next : CutSource scope decls}
    (move : EndpointCutShortcut (checkedScriptComputations host) host first next) :
    EndpointCutShortcut (checkedScriptComputations host) host
      (CutSource.normalizeNames host first) (CutSource.normalizeNames host next) := by
  cases move with
  | toEndpoint peak order =>
    have sameCut : (normalized_cut_peak peak).cutResult = CutSource.normalizeNames host peak.cutResult := rfl
    exact sameCut ▸ .toEndpoint (normalized_cut_peak peak) (by
      simpa only [sameCut, normalizeNames_weight] using order)
  | toCut peak order =>
    have sameCut : (normalized_cut_peak peak).cutResult = CutSource.normalizeNames host peak.cutResult := rfl
    exact sameCut ▸ .toCut (normalized_cut_peak peak) (by
      simpa only [sameCut, normalizeNames_weight] using order)

theorem endpointCutShortcut_checkedAlias_join {source first next : CutSource scope decls}
    (move : (endpointCutShortcutRules (checkedScriptComputations host) host).moves source first)
    (alias : ContextStep (checkedNameAliasRules host) source next) :
    ScriptJoin (checkedWithNameAliasRules host) first next := by
  obtain ⟨_, actual, scripts⟩ := move
  exact normalized_shortcut_join alias (.inl (.inr ⟨_, actual.normalizeNames, scripts.normalizeNames⟩))

theorem checkedMixedAliasAdministration_all (host : Host) : CheckedMixedAliasAdministration host := by
  apply checkedMixedAliasAdministration_of_shortcuts host
  intro _ _ _ _ _ _ _ pending alias
  cases pending with
  | endpoint move => exact endpointRepairAfterAscription_checkedAlias_join move alias
  | frame move => exact scriptFusionFrame_checkedAlias_join move alias
  | shortcut move => exact endpointCutShortcut_checkedAlias_join move alias

/-- Adjoining name aliases now needs only the inherited administrative
comparisons, opposite endpoints and bounded full-wall conversions. -/
theorem checkedAliases_confluent_of_inherited_peaks (host : Host)
    (administration : CheckedAdministrativeBoundaryJoins host)
    (opposite : CheckedOppositeEndpointJoinsFor (checkedWithNameAliasRules host) host)
    (overlaps : CheckedFullKanOverlapsFor (checkedWithNameAliasRules host) host)
    {source first next : ScriptClass scope decls}
    (left : ReductionPath (QuotientScriptStep (checkedWithNameAliasRules host)) source first)
    (right : ReductionPath (QuotientScriptStep (checkedWithNameAliasRules host)) source next) :
    ReductionJoin (QuotientScriptStep (checkedWithNameAliasRules host)) first next :=
  checkedWithNameAliasRules_confluent host administration (checkedMixedAliasAdministration_all host)
    opposite overlaps left right

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
