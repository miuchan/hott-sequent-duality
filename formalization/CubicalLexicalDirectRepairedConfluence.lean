import CubicalLexicalDirectCheckedBoundaryRepairs
import CubicalLexicalDirectEndpointOperandRepair

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)
open CutBoundary (FullWall)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

local notation "original" => scriptComputationRules host
local notation "repaired" => scriptComputationWithEndpointAndFrameRepairs host

theorem repairedScript_includes_original {first next : CutSource scope decls}
    (move : (original).moves first next) : (repaired).moves first next :=
  scriptComputationWithEndpointAndFrameRepairs_includes (scriptComputationWithAscriptionRepair_includes_original move)

theorem ScriptJoin.into_repairedScript {first next : CutSource scope decls}
    (joined : ScriptJoin original first next) : ScriptJoin repaired first next := by
  obtain ⟨left, right, fromFirst, fromNext, scripts⟩ := joined
  exact ⟨left, right, fromFirst.lift id (fun step => .single (step.weakenRoots repairedScript_includes_original)),
    fromNext.lift id (fun step => .single (step.weakenRoots repairedScript_includes_original)), scripts⟩

theorem repairedScript_weight_nonincrease (host : Host) :
    CompatibleWeightNonincrease (scriptComputationWithEndpointAndFrameRepairs host) := by
  intro _ _ _ _ first next step
  exact QuotientScriptStep.computationWithCoreWeight_le (coreWithEndpointAndFrameRepairs_decreases host)
    (first := scriptClass first) (next := scriptClass next) ⟨first, next, step, rfl, rfl⟩

def RepairSourceShape : {localContext : Presheaf.{0}} → {n : Nat} →
    {localScope : Telescope localContext n} → {localDecls : VariableDeclarations localScope} →
      CutSource localScope localDecls → Prop
  | _, _, _, _, .cut _ _ | _, _, _, _, .ascribeBuilt _ _ | _, _, _, _, .ascribeBuiltCode _ _ => True
  | _, _, _, _, _ => False

private theorem ScriptEquivalent.repairSourceShape_iff {first next : CutSource scope decls}
    (scripts : ScriptEquivalent first next) : RepairSourceShape first ↔ RepairSourceShape next := by
  induction scripts with
  | symm _ ih => exact ih.symm
  | trans _ _ first next => exact first.trans next
  | _ => rfl

private theorem repairSourceShape_after_ascriptions {first next : CutSource scope decls}
    (path : ReductionPath (CheckedOuterAscriptionStep host) first next)
    (shape : RepairSourceShape first) : RepairSourceShape next := by
  induction path with
  | refl => exact shape
  | more step _ ih =>
    apply ih
    cases step with
    | alias changed =>
      cases changed
      exact True.intro
    | annotation => exact True.intro

theorem endpointAscription_has_repair_source {first next : CutSource scope decls}
    (repair : (endpointRepairAfterAscriptionRules host).moves first next) : RepairSourceShape first := by
  obtain ⟨_, _, initial, changes, scripts⟩ := repair
  obtain ⟨checkedSource, move, initialScripts⟩ := initial
  have initialShape : RepairSourceShape checkedSource := by
    cases move with
    | toEndpoint fork _ => rw [fork.betaShape]; exact True.intro
    | toBeta fork _ =>
      obtain ⟨_, _, shape⟩ := fork.endpointShape
      rw [shape]
      exact True.intro
  exact scripts.repairSourceShape_iff.mp
    (repairSourceShape_after_ascriptions changes (initialScripts.repairSourceShape_iff.mp initialShape))

theorem fusionFrame_has_repair_source {first next : CutSource scope decls}
    (repair : (scriptFusionFrameRepairRules host).moves first next) : RepairSourceShape first := by
  obtain ⟨_, actual, scripts⟩ := repair
  apply scripts.repairSourceShape_iff.mp
  cases actual <;> exact True.intro

private theorem repairedScript_root_cases {first next : CutSource scope decls}
    (move : (repaired).moves first next) :
    (original).moves first next ∨ RepairSourceShape first := by
  rcases move with ((((((prior | endpoint) | frame) | erase) | bridge) | alias) | annotation)
  · exact .inl (.inl (.inl (.inl (.inl (.inl prior)))))
  · exact .inr (endpointAscription_has_repair_source endpoint)
  · exact .inr (fusionFrame_has_repair_source frame)
  · exact .inl (.inl (.inl (.inl (.inr erase))))
  · exact .inl (.inl (.inl (.inr bridge)))
  · exact .inl (.inl (.inr alias))
  · exact .inl (.inr annotation)

theorem repairedScript_introRoot_is_annotation (host : Host) :
    IntroRootIsAnnotation (scriptComputationWithEndpointAndFrameRepairs host) := by
  intro _ _ _ _ first next move introduction
  rcases repairedScript_root_cases move with prior | repair
  · exact scriptComputation_introRoot_is_annotation prior introduction
  · cases first <;> simp_all [RepairSourceShape, PrincipalIntroSource]

theorem PrincipalRoot.repairedScript_competing_root_cases {source first next : CutSource scope decls}
    (principal : PrincipalRoot host source first) (competing : (repaired).moves source next) :
    PrincipalRoot host source next ∨ VisibleKanFamilyChange source next := by
  rcases repairedScript_root_cases competing with prior | shape
  · exact principal.scriptComputation_competing_root_cases prior
  · cases principal <;> simp [RepairSourceShape] at shape

/-- The two precise overlaps whose directed joins are supplied by
the newly admitted repairs. The data are the actual competing roots
and checked ascription or frame at their common source. -/
inductive DirectCertifiedRepairPeak (host : Host) : CutSource scope decls → CutSource scope decls → CutSource scope decls → Prop
  | endpoint {source first next : CutSource scope decls} :
      (endpointRepairAfterAscriptionRules host).moves source first →
      CheckedOuterAscriptionStep host source next →
      DirectCertifiedRepairPeak host source first next
  | frameType {source first next : CutSource scope decls} (written : Expr .formation count scope.dimensionCount) :
      CutFusionRoot host (.ascribeBuilt written source) first →
      IdentityFusionRoot host source next →
      DirectCertifiedRepairPeak host (.ascribeBuilt written source) first (.ascribeBuilt written next)
  | frameCode {source first next : CutSource scope decls} (written : Expr .code count scope.dimensionCount) :
      CutFusionRoot host (.ascribeBuiltCode written source) first →
      IdentityFusionRoot host source next →
      DirectCertifiedRepairPeak host (.ascribeBuiltCode written source) first (.ascribeBuiltCode written next)

theorem DirectCertifiedRepairPeak.join {source first next : CutSource scope decls}
    (peak : DirectCertifiedRepairPeak host source first next) : ScriptJoin repaired first next := by
  cases peak with
  | endpoint repair change => exact .ofJoin (endpoint_ascription_join_in_combined_repairs repair change)
  | frameType _ fusion bridge => exact .ofJoin (fusion_frame_join_in_combined_repairs (.type fusion bridge))
  | frameCode _ fusion bridge => exact .ofJoin (fusion_frame_join_in_combined_repairs (.code fusion bridge))

def CoveredByCertifiedRepair (host : Host) (source first next : CutSource scope decls) : Prop :=
  DirectCertifiedRepairPeak host source first next ∨ DirectCertifiedRepairPeak host source next first

def RepairedEndpointBoundary (host : Host) (source first next : CutSource scope decls) : Prop :=
  ∃ checked actualNext, EndpointRepairRoot host checked first ∧ ScriptEquivalent checked source ∧
    ScriptEquivalent next actualNext ∧
    ((scriptComputationWithEndpointAndFrameRepairs host).moves checked actualNext ∨
      EndpointCutResidual (scriptComputationWithEndpointAndFrameRepairs host) checked actualNext)

theorem originalEndpoint_in_repaired_join_cases {source first next : CutSource scope decls}
    (annotationSound : RootSound annotationRules host)
    (repair : (scriptEndpointRepairRules host).moves source first) (competing : ContextStep repaired source next) :
    ScriptJoin repaired first next ∨ RepairedEndpointBoundary host source first next :=
  scriptEndpointRepair_join_or_boundary repair competing (scriptComputationWithEndpointAndFrameRepairs_replay host)
    (scriptComputationWithEndpointAndFrameRepairs_sound host annotationSound)
    (fun move => repairedScript_includes_original (.inl (.inl (.inl (.inl (.inr move))))))

inductive RemainingRepairedAdministration (host : Host) (source first next : CutSource scope decls) : Prop
  | endpointAtFirst : RepairedEndpointBoundary host source first next →
      RemainingRepairedAdministration host source first next
  | endpointAtNext : RepairedEndpointBoundary host source next first →
      RemainingRepairedAdministration host source first next
  | originalBoundary : (scriptComputationRules host).moves source first → ContextStep (scriptComputationRules host) source next →
      ScriptAdministrativeRemainder host source first next → RemainingRepairedAdministration host source first next
  | extendedRoot : ¬ (scriptComputationRules host).moves source first → RemainingRepairedAdministration host source first next
  | extendedCompatible : ¬ ContextStep (scriptComputationRules host) source next → RemainingRepairedAdministration host source first next

/-- Reuse every original administrative join and discharge the two
certified repair patterns in either direction. The returned premises
describe uncovered old boundaries and genuinely enlarged moves. -/
theorem repairedAdministration_peak_cases {source first next : CutSource scope decls}
    (annotationSound : RootSound annotationRules host)
    (actualRoot : (repaired).moves source first) (actualOther : ContextStep repaired source next)
    (notPrincipal : ¬ PrincipalRoot host source first) :
    ScriptJoin repaired first next ∨
      (¬ CoveredByCertifiedRepair host source first next ∧ RemainingRepairedAdministration host source first next) := by
  classical
  by_cases covered : CoveredByCertifiedRepair host source first next
  · exact .inl (covered.elim DirectCertifiedRepairPeak.join (fun flipped => flipped.join.symm))
  by_cases endpointFirst : (scriptEndpointRepairRules host).moves source first
  · exact (originalEndpoint_in_repaired_join_cases annotationSound endpointFirst actualOther).imp id
      (fun pending => ⟨covered, .endpointAtFirst pending⟩)
  by_cases endpointNext : (scriptEndpointRepairRules host).moves source next
  · exact (originalEndpoint_in_repaired_join_cases annotationSound endpointNext (.root actualRoot)).imp ScriptJoin.symm
      (fun pending => ⟨covered, .endpointAtNext pending⟩)
  by_cases rooted : (original).moves source first
  · by_cases other : ContextStep original source next
    · rcases scriptAdministrative_peak_cases annotationSound rooted notPrincipal other with joined | boundary
      · exact .inl joined.into_repairedScript
      · exact .inr ⟨covered, .originalBoundary rooted other boundary⟩
    · exact .inr ⟨covered, .extendedCompatible other⟩
  · exact .inr ⟨covered, .extendedRoot rooted⟩

def RepairedAdministrativeBoundaryJoins (host : Host) : Prop :=
  ∀ {localContext : Presheaf.{0}} {n : Nat} {localScope : Telescope localContext n}
    {localDecls : VariableDeclarations localScope} {source first next : CutSource localScope localDecls},
    (scriptComputationWithEndpointAndFrameRepairs host).moves source first →
    ContextStep (scriptComputationWithEndpointAndFrameRepairs host) source next →
    ¬ CoveredByCertifiedRepair host source first next →
    RemainingRepairedAdministration host source first next →
    ScriptJoin (scriptComputationWithEndpointAndFrameRepairs host) first next

def RepairedOppositeEndpointJoins (host : Host) : Prop :=
  ∀ {localContext : Presheaf.{0}} {n : Nat} {localScope : Telescope localContext n}
    {localDecls : VariableDeclarations localScope} {source first next : CutSource localScope localDecls},
    PrincipalRoot host source first → PrincipalRoot host source next →
    OppositeDeclaredEndpointPair source first next →
    ScriptJoin (scriptComputationWithEndpointAndFrameRepairs host) first next

private theorem PrincipalRoot.repairedScript_nonKan_join {source first next : CutSource scope decls}
    (annotationSound : RootSound annotationRules host) (opposite : RepairedOppositeEndpointJoins host)
    (principal : PrincipalRoot host source first)
    (competing : ContextStep repaired source next) (notFullKan : ¬ FullKanPrincipalPair host source first next) :
    ScriptJoin repaired first next := by
  have inclusion : IncludesPrincipal repaired host :=
    fun move => repairedScript_includes_original (scriptComputation_includesPrincipal host move)
  rcases principal.inner_join_cases_for_annotation_rules
      (scriptComputationWithEndpointAndFrameRepairs_sound host annotationSound) inclusion
      (repairedScript_introRoot_is_annotation host) competing with atRoot | inner | family
  · rcases principal.repairedScript_competing_root_cases atRoot with another | kanFamily
    · rcases principal.scriptComputation_root_join_cases another with joined | fullKan | endpoints
      · exact joined.into_repairedScript
      · exact (notFullKan fullKan).elim
      · exact opposite principal another endpoints
    · exact (principal.scriptComputation_kanFamily_join annotationSound kanFamily).into_repairedScript
  · exact .ofJoin inner
  · exact (principal.scriptComputation_pathFamily_join annotationSound family).into_repairedScript

/-- The repaired reduction uses the complete principal/compatible
analysis and the two certified repair joins. A full Kan pair needs
only bounded written overlaps and the induction hypothesis at the
smaller wall scopes. -/
theorem repairedScript_rootPeaks (host : Host) (annotationSound : RootSound annotationRules host)
    (administration : RepairedAdministrativeBoundaryJoins host) (opposite : RepairedOppositeEndpointJoins host)
    (overlaps : CheckedKanRootOverlaps host) : ScriptRootContextPeaks (scriptComputationWithEndpointAndFrameRepairs host) := by
  classical
  have bounded (bound : Nat) : ScriptRootPeaksBelowFor (scriptComputationWithEndpointAndFrameRepairs host) bound := by
    induction bound with
    | zero =>
      intro _ _ _ _ term first next impossible _ _
      exact (Nat.not_lt_zero _ impossible).elim
    | succ bound smaller =>
      intro _ _ _ _ source first next within rooted compatible
      by_cases lower : source.reductionWeight < bound
      · exact smaller lower rooted compatible
      have weight : source.reductionWeight = bound := by omega
      by_cases isKan : FullKanPrincipalPair host source first next
      · cases source with
        | compose family cap guards walls =>
          obtain ⟨leftRule, rightRule⟩ := isKan
          refine kanFull_principal_scriptJoin_using_wall_joins
            (scriptComputationWithEndpointAndFrameRepairs_sound host annotationSound)
            (fun alias => repairedScript_includes_original (scriptComputation_includesAlias host alias))
            ?_ leftRule rightRule
          intro i j fullI fullJ
          apply (overlaps leftRule rightRule i j fullI fullJ).canonicalMixed_to_script.join_using
            repairedScript_includes_original (scriptComputationWithEndpointAndFrameRepairs_replay host)
            (scriptComputationWithEndpointAndFrameRepairs_stronglyNormalizing host)
          rw [weight]
          exact scriptLocalPeaksBelowFor_of_smaller_roots (scriptComputationWithEndpointAndFrameRepairs_replay host)
            (repairedScript_weight_nonincrease host) smaller
        | _ => simp [FullKanPrincipalPair] at isKan
      by_cases principal : PrincipalRoot host source first
      · exact principal.repairedScript_nonKan_join annotationSound opposite compatible isKan
      · rcases repairedAdministration_peak_cases annotationSound rooted compatible principal with joined | ⟨uncovered, remaining⟩
        · exact joined
        · exact administration rooted compatible uncovered remaining
  intro _ _ _ _ source first next rooted compatible
  exact bounded (source.reductionWeight + 1) (Nat.lt_succ_self _) rooted compatible

theorem repairedScript_confluent (host : Host) (annotationSound : RootSound annotationRules host)
    (administration : RepairedAdministrativeBoundaryJoins host) (opposite : RepairedOppositeEndpointJoins host)
    (overlaps : CheckedKanRootOverlaps host) {source first next : ScriptClass scope decls}
    (left : ReductionPath (QuotientScriptStep (scriptComputationWithEndpointAndFrameRepairs host)) source first)
    (right : ReductionPath (QuotientScriptStep (scriptComputationWithEndpointAndFrameRepairs host)) source next) :
    ReductionJoin (QuotientScriptStep (scriptComputationWithEndpointAndFrameRepairs host)) first next :=
  ReductionPath.newman (scriptComputationWithEndpointAndFrameRepairs_stronglyNormalizing host)
    (quotientScriptLocalPeaks_of_rootPeaks (scriptComputationWithEndpointAndFrameRepairs_replay host)
      (repairedScript_rootPeaks host annotationSound administration opposite overlaps)) left right

theorem scriptConversion_iff_join_of_confluence {rule : RootRelation}
    (confluent : ∀ {source first next : ScriptClass scope decls},
      ReductionPath (QuotientScriptStep rule) source first → ReductionPath (QuotientScriptStep rule) source next →
      ReductionJoin (QuotientScriptStep rule) first next)
    (first next : ScriptClass scope decls) :
    ScriptClassConversion rule first next ↔ ReductionJoin (QuotientScriptStep rule) first next := by
  constructor
  · intro path
    induction path with
    | refl term => exact ⟨term, .refl _, .refl _⟩
    | more edge _ ih =>
      obtain ⟨common, fromMiddle, fromNext⟩ := ih
      rcases edge with forward | backward
      · exact ⟨common, .more forward fromMiddle, fromNext⟩
      · obtain ⟨found, fromFirst, fromCommon⟩ := confluent (.single backward) fromMiddle
        exact ⟨found, fromFirst, fromNext.trans fromCommon⟩
  · rintro ⟨common, forward, backward⟩
    have toCommon : ScriptClassConversion rule first common := forward.lift id (fun edge => .single (.inl edge))
    have reverse {start finish : ScriptClass scope decls} (path : ReductionPath (QuotientScriptStep rule) start finish) :
        ScriptClassConversion rule finish start := by
      induction path with
      | refl => exact .refl _
      | more edge _ ih => exact ih.trans (.single (.inr edge))
    exact toCommon.trans (reverse backward)

/-- The original symmetric conversion has a common directed reduct
in the repaired calculus, subject to the explicitly retained peaks
and bounded written overlaps. -/
theorem original_conversion_iff_repaired_join (host : Host) (annotationSound : RootSound annotationRules host)
    (administration : RepairedAdministrativeBoundaryJoins host) (opposite : RepairedOppositeEndpointJoins host)
    (overlaps : CheckedKanRootOverlaps host) (first next : ScriptClass scope decls) :
    ScriptClassConversion (scriptComputationRules host) first next ↔
      ReductionJoin (QuotientScriptStep (scriptComputationWithEndpointAndFrameRepairs host)) first next :=
  (scriptComputationWithEndpointAndFrameRepairs_conversion_iff host first next).symm.trans
    (scriptConversion_iff_join_of_confluence (repairedScript_confluent host annotationSound administration opposite overlaps)
      first next)

def RepairedScriptNormal (host : Host) (term : ScriptClass scope decls) : Prop :=
  ∀ next, ¬ QuotientScriptStep (scriptComputationWithEndpointAndFrameRepairs host) term next

theorem repairedScript_reaches_normal (host : Host) (term : ScriptClass scope decls) :
    ∃ normal, ReductionPath (QuotientScriptStep (scriptComputationWithEndpointAndFrameRepairs host)) term normal ∧
      RepairedScriptNormal host normal := by
  classical
  apply (scriptComputationWithEndpointAndFrameRepairs_stronglyNormalizing host).induction term
  intro current smaller
  by_cases existsStep : ∃ next, QuotientScriptStep (scriptComputationWithEndpointAndFrameRepairs host) current next
  · obtain ⟨next, edge⟩ := existsStep
    obtain ⟨normal, path, terminal⟩ := smaller next edge
    exact ⟨normal, .more edge path, terminal⟩
  · exact ⟨current, .refl _, fun next edge => existsStep ⟨next, edge⟩⟩

/-- Under the residual hypotheses, any reached normal results give
the same exact conversion test. This comparison does not need a
choice of scheduling strategy. -/
theorem original_conversion_iff_repaired_normal_eq (host : Host)
    (annotationSound : RootSound annotationRules host)
    (administration : RepairedAdministrativeBoundaryJoins host) (opposite : RepairedOppositeEndpointJoins host)
    (overlaps : CheckedKanRootOverlaps host) {first next normalFirst normalNext : ScriptClass scope decls}
    (fromFirst : ReductionPath (QuotientScriptStep (scriptComputationWithEndpointAndFrameRepairs host)) first normalFirst)
    (fromNext : ReductionPath (QuotientScriptStep (scriptComputationWithEndpointAndFrameRepairs host)) next normalNext)
    (firstTerminal : RepairedScriptNormal host normalFirst) (nextTerminal : RepairedScriptNormal host normalNext) :
    ScriptClassConversion (scriptComputationRules host) first next ↔ normalFirst = normalNext := by
  have confluence {source a b : ScriptClass scope decls}
      (left : ReductionPath (QuotientScriptStep (scriptComputationWithEndpointAndFrameRepairs host)) source a)
      (right : ReductionPath (QuotientScriptStep (scriptComputationWithEndpointAndFrameRepairs host)) source b) :
      ReductionJoin (QuotientScriptStep (scriptComputationWithEndpointAndFrameRepairs host)) a b :=
    repairedScript_confluent host annotationSound administration opposite overlaps left right
  have exactConversion := original_conversion_iff_repaired_join host annotationSound administration opposite overlaps first next
  constructor
  · intro equality
    obtain ⟨common, firstJoin, nextJoin⟩ := exactConversion.mp equality
    obtain ⟨_, fromNormal, fromCommon⟩ := confluence fromFirst firstJoin
    have chosen := ReductionPath.eq_of_normal firstTerminal fromNormal
    have nextToFirst : ReductionPath (QuotientScriptStep (scriptComputationWithEndpointAndFrameRepairs host))
        next normalFirst := nextJoin.trans (chosen.symm ▸ fromCommon)
    obtain ⟨_, fromRight, fromLeft⟩ := confluence fromNext nextToFirst
    exact (ReductionPath.eq_of_normal firstTerminal fromLeft).trans
      (ReductionPath.eq_of_normal nextTerminal fromRight).symm
  · intro equal
    exact exactConversion.mpr ⟨normalFirst, fromFirst, equal.symm ▸ fromNext⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
