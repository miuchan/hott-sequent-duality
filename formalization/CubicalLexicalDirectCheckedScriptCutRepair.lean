import CubicalLexicalDirectCheckedScriptPaths
import CubicalLexicalDirectEndpointErasureRepair

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

/-- Admit the lost-shell shortcut only at a peak whose competing
inner move already belongs to the checked calculus. -/
def checkedScriptWithCutRepair (host : Host) : RootRelation :=
  ⟨fun first next => (checkedScriptComputations host).moves first next ∨
    (endpointCutShortcutRules (checkedScriptComputations host) host).moves first next⟩

theorem checkedScript_includes_endpointRepair (host : Host) :
    IncludesEndpointRepair (checkedScriptComputations host) host :=
  fun move => .inl (.inl (.inl (.inl (.inl (.inr
    (endpointRepairAfterAscription_includesRepair ⟨_, move, .refl _⟩))))))

theorem checkedScriptWithCutRepair_sound (host : Host) : RootSound (checkedScriptWithCutRepair host) host := by
  intro _ _ _ _ _ _ move
  exact move.elim (checkedScriptComputations_sound host) (endpointCutShortcut_sound (checkedScriptComputations host) host)

theorem checkedScriptWithCutRepair_replay (host : Host) : RootScriptReplay (checkedScriptWithCutRepair host) := by
  rintro _ _ _ _ _ _ _ (base | shortcut) same
  · obtain ⟨_, moved, scripts⟩ := checkedScriptComputations_replay host base same
    exact ⟨_, .inl moved, scripts⟩
  · obtain ⟨_, moved, scripts⟩ := endpointCutShortcut_replay (checkedScriptComputations host) host shortcut same
    exact ⟨_, .inr moved, scripts⟩

private def cutRepairWeightCore (host : Host) : RootRelation :=
  ⟨fun first next => (coreWithEndpointAndFrameRepairs host).moves first next ∨
    (endpointCutShortcutRules (checkedScriptComputations host) host).moves first next⟩

private theorem cutRepairWeightCore_decreases (host : Host) : RootLexDecreasing (cutRepairWeightCore host) := by
  intro _ _ _ _ _ _ step
  exact step.elim (coreWithEndpointAndFrameRepairs_decreases host)
    (endpointCutShortcut_decreases (checkedScriptComputations host) host)

private theorem checkedScriptWithCutRepair_into_weightRules {first next : CutSource scope decls}
    (move : (checkedScriptWithCutRepair host).moves first next) :
    (scriptComputationWithCore host (cutRepairWeightCore host)).moves first next := by
  rcases move with (((((prior | erase) | bridge) | alias) | annotation) | shortcut)
  · exact .inl (.inl (.inl (.inl (.inl prior))))
  · exact .inl (.inl (.inl (.inr erase)))
  · exact .inl (.inl (.inr bridge))
  · exact .inl (.inr alias)
  · exact .inr annotation.1
  · exact .inl (.inl (.inl (.inl (.inr shortcut))))

theorem checkedScriptWithCutRepair_stronglyNormalizing (host : Host) :
    WellFounded (fun next first : ScriptClass scope decls =>
      QuotientScriptStep (checkedScriptWithCutRepair host) first next) :=
  Subrelation.wf (fun step => QuotientScriptStep.weakenRoots checkedScriptWithCutRepair_into_weightRules step)
    (scriptComputationWithCore_stronglyNormalizing host (cutRepairWeightCore_decreases host))

theorem checkedScriptWithCutRepair_rank_decreases {first next : ScriptClass scope decls}
    (step : QuotientScriptStep (checkedScriptWithCutRepair host) first next) :
    ComputationOrder (quotientComputationRank next) (quotientComputationRank first) :=
  (QuotientScriptStep.weakenRoots checkedScriptWithCutRepair_into_weightRules step).computationWithCoreRank_lt
    (cutRepairWeightCore_decreases host)

theorem checkedScriptWithCutRepair_weight_nonincrease (host : Host) :
    CompatibleWeightNonincrease (checkedScriptWithCutRepair host) := by
  intro _ _ _ _ first next step
  have moved : QuotientScriptStep (scriptComputationWithCore host (cutRepairWeightCore host))
      (scriptClass first) (scriptClass next) :=
    ⟨first, next, step.weakenRoots checkedScriptWithCutRepair_into_weightRules, rfl, rfl⟩
  exact moved.computationWithCoreWeight_le (cutRepairWeightCore_decreases host)

/-- The repaired beta-side overlap joins even on a recoded script
representative of its checked old source and cut reduct. -/
theorem checkedScript_cutResidual_join {source endpoint cutResult representative : CutSource scope decls}
    (old : EndpointRepairRoot host source endpoint)
    (residual : EndpointCutResidual (checkedScriptComputations host) source cutResult)
    (scripts : ScriptEquivalent representative cutResult) :
    ScriptJoin (checkedScriptWithCutRepair host) endpoint representative :=
  old.cutResidual_scriptJoin residual (checkedScriptComputations_sound host) scripts
    (checkedScriptWithCutRepair_replay host) (fun shortcut => .inr shortcut)

theorem checkedScriptWithCutRepair_conversion_iff (host : Host) (first next : ScriptClass scope decls) :
    ScriptClassConversion (checkedScriptWithCutRepair host) first next ↔
      ScriptClassConversion (checkedScriptComputations host) first next := by
  apply scriptClassConversion_iff_of_root_expansions (old := checkedScriptComputations host)
    (extended := checkedScriptWithCutRepair host) (fun move => Or.inl move)
  intro _ _ _ _ _ _ move
  rcases move with base | shortcut
  · exact .single (.inl (.root (.inl base)))
  · exact endpointCutShortcut_expand shortcut (checkedScript_includes_endpointRepair host)

theorem checkedScriptWithCutRepair_reaches_normal_preserving
    {first : CutSource scope decls} {reading : SurfaceReading scope} (accepted : Derives host first reading) :
    ∃ terminal after, ContextSteps (checkedScriptWithCutRepair host) first terminal ∧
      Derives host terminal after ∧ reading.inferredMember = after.inferredMember ∧
      ∀ candidate, ¬ QuotientScriptStep (checkedScriptWithCutRepair host) (scriptClass terminal) candidate :=
  soundScript_reaches_normal_preserving (checkedScriptWithCutRepair_sound host)
    (checkedScriptWithCutRepair_replay host) (checkedScriptWithCutRepair_stronglyNormalizing host) accepted

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
