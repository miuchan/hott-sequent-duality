import CubicalLexicalDirectEndpointAscriptionClosure
import CubicalLexicalDirectFusionFrameOverlap

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

def coreWithEndpointAndFrameRepairs (host : Host) : RootRelation :=
  ⟨fun first next => (scriptCoreWithAscriptionRepair host).moves first next ∨
    (scriptFusionFrameRepairRules host).moves first next⟩

/-- Both repairs act in the same directed script calculus. -/
def scriptComputationWithEndpointAndFrameRepairs (host : Host) : RootRelation :=
  scriptComputationWithCore host (coreWithEndpointAndFrameRepairs host)

theorem coreWithEndpointAndFrameRepairs_decreases (host : Host) :
    RootLexDecreasing (coreWithEndpointAndFrameRepairs host) := by
  intro _ _ _ _ _ _ step
  exact step.elim (scriptCoreWithAscriptionRepair_decreases host) (fun repair => .inl (scriptFusionFrameRepair_decreases host repair))

theorem scriptComputationWithEndpointAndFrameRepairs_stronglyNormalizing (host : Host) :
    WellFounded (fun next first : ScriptClass scope decls =>
      QuotientScriptStep (scriptComputationWithEndpointAndFrameRepairs host) first next) :=
  scriptComputationWithCore_stronglyNormalizing host (coreWithEndpointAndFrameRepairs_decreases host)

theorem scriptComputationWithEndpointAndFrameRepairs_sound (host : Host)
    (annotationSound : RootSound annotationRules host) : RootSound (scriptComputationWithEndpointAndFrameRepairs host) host := by
  have core : RootSound (coreWithEndpointAndFrameRepairs host) host := by
    intro _ _ _ _ _ _ step
    exact step.elim (scriptCoreWithAscriptionRepair_sound host) (scriptFusionFrameRepair_sound host)
  intro _ _ _ _ _ _ step
  exact scriptComputationWithCore_sound host core annotationSound step

theorem scriptComputationWithEndpointAndFrameRepairs_replay (host : Host) :
    RootScriptReplay (scriptComputationWithEndpointAndFrameRepairs host) := by
  have core : RootScriptReplay (coreWithEndpointAndFrameRepairs host) := by
    intro _ _ _ _ _ _ _ step same
    rcases step with prior | repair
    · obtain ⟨_, actual, equivalent⟩ := scriptCoreWithAscriptionRepair_replay host prior same
      exact ⟨_, .inl actual, equivalent⟩
    · obtain ⟨_, actual, equivalent⟩ := scriptFusionFrameRepair_scriptReplay host repair same
      exact ⟨_, .inr actual, equivalent⟩
  intro _ _ _ _ _ _ _ step same
  exact scriptComputationWithCore_replay host core step same

theorem scriptComputationWithEndpointAndFrameRepairs_includes {first next : CutSource scope decls}
    (move : (scriptComputationWithAscriptionRepair host).moves first next) :
    (scriptComputationWithEndpointAndFrameRepairs host).moves first next := by
  rcases move with ((((prior | erase) | bridge) | alias) | annotation)
  · exact .inl (.inl (.inl (.inl (.inl prior))))
  · exact .inl (.inl (.inl (.inr erase)))
  · exact .inl (.inl (.inr bridge))
  · exact .inl (.inr alias)
  · exact .inr annotation

theorem endpoint_ascription_join_in_combined_repairs {source against repaired : CutSource scope decls}
    (root : (endpointRepairAfterAscriptionRules host).moves source repaired)
    (change : CheckedOuterAscriptionStep host source against) :
    ReductionJoin (ContextStep (scriptComputationWithEndpointAndFrameRepairs host)) repaired against :=
  (endpointRepairAfterAscription_peak root change).map id
    (ContextStep.weakenRoots scriptComputationWithEndpointAndFrameRepairs_includes)

theorem fusion_frame_join_in_combined_repairs {before after : CutSource scope decls}
    (repair : FusionFrameRepairRoot host before after) :
    ReductionJoin (ContextStep (scriptComputationWithEndpointAndFrameRepairs host)) after before :=
  repair.join (fun actual => .inl (.inl (.inl (.inl (.inr ⟨before, actual, .refl _⟩)))))

private theorem FusionFrameRepairRoot.expand {first next : CutSource scope decls}
    (repair : FusionFrameRepairRoot host first next) :
    SourceConversion (withScriptChanges (scriptComputationWithAscriptionRepair host)) first next := by
  have twoBranches {source left right : CutSource scope decls}
      (fusion : CutFusionRoot host source right)
      (child : ContextStep (scriptComputationWithAscriptionRepair host) source left) :
      SourceConversion (withScriptChanges (scriptComputationWithAscriptionRepair host)) left right := by
    have towardsLeft := child.weakenRoots (nextRule := withScriptChanges (scriptComputationWithAscriptionRepair host))
      (fun move => Or.inl move)
    have towardsRight : (scriptComputationWithAscriptionRepair host).moves source right :=
      .inl (.inl (.inl (.inl (.inl (.inr fusion)))))
    exact .more (.inr towardsLeft) (.single (.inl (.root (.inl towardsRight))))
  cases repair with
  | type fusion bridge =>
    exact twoBranches fusion (.ascribeBuilt _ (.root (.inl (.inl (.inr bridge)))))
  | code fusion bridge =>
    exact twoBranches fusion (.ascribeBuiltCode _ (.root (.inl (.inl (.inr bridge)))))

private theorem endpointAndFrame_root_expands {first next : CutSource scope decls}
    (move : (scriptComputationWithEndpointAndFrameRepairs host).moves first next) :
    SourceConversion (withScriptChanges (scriptComputationWithAscriptionRepair host)) first next := by
  have retain (old : (scriptComputationWithAscriptionRepair host).moves first next) :
      SourceConversion (withScriptChanges (scriptComputationWithAscriptionRepair host)) first next :=
    .single (.inl (.root (.inl old)))
  rcases move with (((((prior | frame) | erase) | bridge) | alias) | annotation)
  · exact retain (.inl (.inl (.inl (.inl prior))))
  · obtain ⟨_, frame, scripts⟩ := frame
    exact .more (.inr (.root (.inr scripts))) frame.expand
  · exact retain (.inl (.inl (.inl (.inr erase))))
  · exact retain (.inl (.inl (.inr bridge)))
  · exact retain (.inl (.inr alias))
  · exact retain (.inr annotation)

/-- The combined calculus has exactly the original conversion on
script classes. A frame repair expands through its actual common
source, and an endpoint repair expands through its checked changes. -/
theorem scriptComputationWithEndpointAndFrameRepairs_conversion_iff (host : Host)
    (first next : ScriptClass scope decls) :
    ScriptClassConversion (scriptComputationWithEndpointAndFrameRepairs host) first next ↔
      ScriptClassConversion (scriptComputationRules host) first next :=
  (scriptClassConversion_iff_of_root_expansions scriptComputationWithEndpointAndFrameRepairs_includes
    endpointAndFrame_root_expands first next).trans
    (scriptComputationWithAscriptionRepair_conversion_iff host first next)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
