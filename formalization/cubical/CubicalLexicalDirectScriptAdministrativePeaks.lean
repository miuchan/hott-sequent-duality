import CubicalLexicalDirectScriptAscriptionPeaks
import CubicalLexicalDirectFusionPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

def CodeAnnotationChangesReading (host : Host) (source target : CutSource scope decls) : Prop :=
  match source, target with
  | .ascribeBuiltCode old _, .ascribeBuiltCode new _ => infer host scope decls old ≠ infer host scope decls new
  | _, _ => False

theorem CutFusionRoot.scriptComputation_annotation_join_cases {source first next : CutSource scope decls}
    (annotationSound : RootSound annotationRules host)
    (fusion : CutFusionRoot host source first) (annotation : AnnotationRoot source next) :
    ReductionJoin (ContextStep (scriptComputationRules host)) first next ∨ CodeAnnotationChangesReading host source next := by
  classical
  cases annotation with
  | ascribe _ _ => cases fusion
  | ascribeCode _ _ => cases fusion
  | pathAt _ _ _ _ => cases fusion
  | compose => cases fusion
  | ascribeBuilt body step =>
    exact .inl (fusion.typeAnnotation_join step (annotationSound (.ascribeBuilt body step))
      (fun move => scriptComputation_includesCutFusion host move) (fun move => .inr move))
  | ascribeBuiltCode body step =>
    rename_i before after
    by_cases same : infer host scope decls before = infer host scope decls after
    · exact .inl (fusion.codeAnnotation_join step same
        (fun move => scriptComputation_includesCutFusion host move) (fun move => .inr move))
    · exact .inr same

private theorem CutFusionRoot.scriptComputation_at_competing_root {source first next : CutSource scope decls}
    (annotationSound : RootSound annotationRules host)
    (fusion : CutFusionRoot host source first) (competing : (scriptComputationRules host).moves source next) :
    ReductionJoin (ContextStep (scriptComputationRules host)) first next ∨
      (scriptEndpointRepairRules host).moves source next ∨ CodeAnnotationChangesReading host source next := by
  rcases competing with (((((principal | sameFusion) | repair) | erase) | bridge) | alias) | annotation
  · cases fusion <;> cases principal
  · have same := fusion.targets_equal sameFusion
    exact .inl (same ▸ ReductionJoin.refl _ _)
  · exact .inr (.inl repair)
  · exact .inl ((erase.fusion_join fusion (scriptComputation_includesIdentityFusion host)).symm)
  · cases bridge with
    | bridge erase competingFusion =>
      cases erase
      cases competingFusion
      cases fusion
  · exact .inl (alias.scriptComputation_fusion_join fusion).symm
  · exact (fusion.scriptComputation_annotation_join_cases annotationSound annotation).imp id Or.inr

def AscribedCutFrameChange (rule : RootRelation) (source target : CutSource scope decls) : Prop :=
  match source with
  | .ascribeBuilt written staged =>
    ∃ changed, CutFusionFrameRoot rule staged changed ∧ target = .ascribeBuilt written changed
  | .ascribeBuiltCode written staged =>
    ∃ changed, CutFusionFrameRoot rule staged changed ∧ target = .ascribeBuiltCode written changed
  | _ => False

def InnerCutFrameChange (rule : RootRelation) (source target : CutSource scope decls) : Prop :=
  match source with
  | .cut outside body => ∃ changed, rule.moves body changed ∧ target = .cut outside changed
  | _ => False

theorem CutFusionRoot.scriptComputation_peak_cases {source first next : CutSource scope decls}
    (annotationSound : RootSound annotationRules host)
    (fusion : CutFusionRoot host source first) (competing : ContextStep (scriptComputationRules host) source next) :
    ReductionJoin (ContextStep (scriptComputationRules host)) first next ∨
      (scriptEndpointRepairRules host).moves source next ∨
      CodeAnnotationChangesReading host source next ∨ AscribedCutFrameChange (scriptComputationRules host) source next := by
  rcases fusion.inner_join_or_boundary competing (scriptComputation_sound host annotationSound)
    (fun move => scriptComputation_includesCutFusion host move) with joined | outer | changed
  · exact .inl joined
  · rcases fusion.scriptComputation_at_competing_root annotationSound outer with joined | repair | reading
    · exact .inl joined
    · exact .inr (.inl repair)
    · exact .inr (.inr (.inl reading))
  · exact .inr (.inr (.inr (by cases source <;> exact changed)))

theorem IdentityFusionRoot.scriptComputation_peak_cases {source first next : CutSource scope decls}
    (annotationSound : RootSound annotationRules host)
    (bridge : IdentityFusionRoot host source first) (competing : ContextStep (scriptComputationRules host) source next) :
    ReductionJoin (ContextStep (scriptComputationRules host)) first next ∨
      InnerCutFrameChange (scriptComputationRules host) source next := by
  rcases bridge.inner_join_or_boundary competing (scriptComputation_sound host annotationSound)
    (scriptComputation_includesIdentityFusion host) with joined | boundary
  · exact .inl joined
  cases bridge with
  | bridge erase fusion =>
    cases erase with
    | erase formed body identity =>
      cases fusion with
      | type premises fusionAt =>
        rcases boundary.scriptCases with outer | ⟨changed, inner, eq⟩
        · exact .inl ((IdentityFusionRoot.bridge (IdentityAscriptionRoot.erase formed body identity)
              (CutFusionRoot.type premises fusionAt)).sameRoot_join outer
            (fun move => scriptComputation_includesAlias host move))
        · exact .inr ⟨changed, inner.elim (scriptComputation_includesIdentityFusion host) (fun repair => .inl (.inl (.inl (.inl (.inr repair))))), eq⟩

/-- The boundary cases left after checking administrative reductions
against their actual nested steps and same-root alternatives. -/
inductive ScriptAdministrativeRemainder (host : Host) (source first next : CutSource scope decls) : Prop
  | firstEndpoint : (scriptEndpointRepairRules host).moves source first → ScriptAdministrativeRemainder host source first next
  | nextEndpoint : (scriptEndpointRepairRules host).moves source next → ScriptAdministrativeRemainder host source first next
  | ascribedFrame : CutFusionRoot host source first →
      AscribedCutFrameChange (scriptComputationRules host) source next → ScriptAdministrativeRemainder host source first next
  | identityFrame : IdentityFusionRoot host source first →
      InnerCutFrameChange (scriptComputationRules host) source next → ScriptAdministrativeRemainder host source first next
  | codeAfterFusion : CutFusionRoot host source first → CodeAnnotationChangesReading host source next →
      ScriptAdministrativeRemainder host source first next
  | codeBeforeFusion : CutFusionRoot host source next → CodeAnnotationChangesReading host source first →
      ScriptAdministrativeRemainder host source first next

theorem scriptAdministrative_peak_cases {source first next : CutSource scope decls}
    (annotationSound : RootSound annotationRules host)
    (rooted : (scriptComputationRules host).moves source first)
    (notPrincipal : ¬ PrincipalRoot host source first)
    (competing : ContextStep (scriptComputationRules host) source next) :
    ScriptJoin (scriptComputationRules host) first next ∨ ScriptAdministrativeRemainder host source first next := by
  rcases rooted with (((((principal | fusion) | repair) | erase) | bridge) | alias) | annotation
  · exact (notPrincipal principal).elim
  · rcases fusion.scriptComputation_peak_cases annotationSound competing with joined | endpoint | changed | frame
    · exact .inl (.ofJoin joined)
    · exact .inr (.nextEndpoint endpoint)
    · exact .inr (.codeAfterFusion fusion changed)
    · exact .inr (.ascribedFrame fusion frame)
  · exact .inr (.firstEndpoint repair)
  · exact (erase.scriptComputation_peak_cases annotationSound competing).imp ScriptJoin.ofJoin
      ScriptAdministrativeRemainder.nextEndpoint
  · exact (bridge.scriptComputation_peak_cases annotationSound competing).imp ScriptJoin.ofJoin
      (ScriptAdministrativeRemainder.identityFrame bridge)
  · exact (alias.scriptComputation_peak_cases annotationSound competing).imp id ScriptAdministrativeRemainder.nextEndpoint
  · rcases annotation.scriptComputation_inner_join_or_root competing with joined | root
    · exact .inl (.ofJoin joined)
    · rcases annotation.scriptComputation_root_join_cases annotationSound root with joined | fusion | repair
      · exact .inl joined
      · rcases fusion.scriptComputation_annotation_join_cases annotationSound annotation with joined | changed
        · exact .inl (.ofJoin joined.symm)
        · exact .inr (.codeBeforeFusion fusion changed)
      · exact .inr (.nextEndpoint repair)

def ScriptAdministrativeBoundaryJoins (host : Host) : Prop :=
  ∀ {localContext : Presheaf.{0}} {n : Nat} {localScope : Telescope localContext n}
    {localDecls : VariableDeclarations localScope} {source first next : CutSource localScope localDecls},
    (scriptComputationRules host).moves source first →
    ContextStep (scriptComputationRules host) source next →
    ScriptAdministrativeRemainder host source first next →
    ScriptJoin (scriptComputationRules host) first next

theorem scriptAdministrativeRootPeaks_of_boundary_joins (host : Host)
    (annotationSound : RootSound annotationRules host) (boundary : ScriptAdministrativeBoundaryJoins host) :
    ScriptAdministrativeRootPeaks host := by
  intro _ _ _ _ source first next rooted notPrincipal other
  rcases scriptAdministrative_peak_cases annotationSound rooted notPrincipal other with joined | residual
  · exact joined
  · exact boundary rooted other residual

theorem scriptComputation_conversion_iff_join_of_boundaries (host : Host)
    (annotationSound : RootSound annotationRules host)
    (administrative : ScriptAdministrativeBoundaryJoins host) (opposite : ScriptOppositeEndpointPeaks host)
    (overlaps : CheckedKanRootOverlaps host) (first next : ScriptClass scope decls) :
    ReductionPath (fun a b => QuotientScriptStep (scriptComputationRules host) a b ∨
      QuotientScriptStep (scriptComputationRules host) b a) first next ↔
    ReductionJoin (QuotientScriptStep (scriptComputationRules host)) first next :=
  scriptComputation_conversion_iff_join_of_residual_peaks host annotationSound
    (scriptAdministrativeRootPeaks_of_boundary_joins host annotationSound administrative)
    opposite overlaps first next

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
