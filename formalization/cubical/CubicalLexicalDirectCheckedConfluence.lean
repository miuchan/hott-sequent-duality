import CubicalLexicalDirectCheckedFamilyPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (FullWall)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

local notation "checkedRules" => checkedScriptWithCutRepair host

private theorem checkedCut_includes_cutFusion {source next : CutSource scope decls}
    (move : CutFusionRoot host source next) : (checkedRules).moves source next :=
  .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr move)))))))

private theorem checkedCut_includes_identity (host : Host) :
    IncludesIdentityAscription (checkedScriptWithCutRepair host) host :=
  fun move => .inl (.inl (.inl (.inl (.inr move))))

private theorem checkedCut_includes_alias {source next : CutSource scope decls}
    (move : AscriptionAliasRoot host writtenFormationRank source next) : (checkedRules).moves source next :=
  .inl (.inl (.inr move))

private theorem checkedCut_includes_endpointAscription {source next : CutSource scope decls}
    (move : (endpointRepairAfterAscriptionRules host).moves source next) : (checkedRules).moves source next :=
  .inl (.inl (.inl (.inl (.inl (.inl (.inr move))))))

private theorem checkedCut_includes_frame {source next : CutSource scope decls}
    (move : FusionFrameRepairRoot host source next) : (checkedRules).moves source next :=
  .inl (.inl (.inl (.inl (.inl (.inr ⟨source, move, .refl _⟩)))))

private theorem shortcut_excludes_intro {source next : CutSource scope decls}
    (move : (endpointCutShortcutRules (checkedScriptComputations host) host).moves source next) :
    ¬ PrincipalIntroSource source := by
  intro shell
  obtain ⟨_, repair, recoded⟩ := move
  have prior := recoded.principalIntro_iff.mpr shell
  cases repair with
  | toEndpoint peak _ => exact prior
  | toCut peak _ =>
    obtain ⟨_, _, exactSource⟩ := peak.fork.endpointShape
    rw [exactSource] at prior
    exact prior

private theorem shortcut_excludes_principal_head {source next : CutSource scope decls}
    (move : (endpointCutShortcutRules (checkedScriptComputations host) host).moves source next) :
    ¬ PrincipalRedexHead source := by
  intro head
  obtain ⟨_, repair, recoded⟩ := move
  have prior := recoded.principalRedexHead_iff.mpr head
  cases repair with
  | toEndpoint peak _ => exact prior
  | toCut peak _ =>
    obtain ⟨_, _, exactSource⟩ := peak.fork.endpointShape
    rw [exactSource] at prior
    exact prior

theorem checkedCut_introRoot_is_annotation (host : Host) :
    IntroRootIsAnnotation (checkedScriptWithCutRepair host) := by
  rintro _ _ _ _ _ _ (base | shortcut) shell
  · exact repairedScript_introRoot_is_annotation host (checkedScriptComputations_into_repaired base) shell
  · exact (shortcut_excludes_intro shortcut shell).elim

/-- At a principal source, a competing checked root is principal or
an actual certified Kan family change. -/
theorem PrincipalRoot.checkedCut_competing_root_cases {source first next : CutSource scope decls}
    (principal : PrincipalRoot host source first)
    (competing : (checkedRules).moves source next) :
    PrincipalRoot host source next ∨
      (VisibleKanFamilyChange source next ∧ (certifiedAnnotationRules host).moves source next) := by
  rcases competing with base | shortcut
  · rcases base with ordinary | annotation
    · have noRepairSource : ¬ RepairSourceShape source := by
        cases principal <;> exact id
      rcases ordinary with ((((((another | fusion) | endpoint) | frame) | erase) | bridge) | alias)
      · exact .inl another
      · cases fusion <;> exact (noRepairSource True.intro).elim
      · exact (noRepairSource (endpointAscription_has_repair_source endpoint)).elim
      · exact (noRepairSource (fusionFrame_has_repair_source frame)).elim
      · cases erase
        exact (noRepairSource True.intro).elim
      · cases bridge with
        | bridge erase fusion =>
          cases erase
          cases fusion
          exact (noRepairSource True.intro).elim
      · cases alias
        exact (noRepairSource True.intro).elim
    · have joined := principal.repairedScript_competing_root_cases (checkedScriptComputations_into_repaired (.inr annotation))
      exact joined.imp id (fun visible => ⟨visible, annotation⟩)
  · have head : PrincipalRedexHead source := by cases principal <;> exact True.intro
    exact (shortcut_excludes_principal_head shortcut head).elim

private theorem canonical_root_to_checked {first next : CutSource scope decls}
    (step : (canonicalSourceRules host).moves first next) :
    (checkedRules).moves first next ∨ ScriptEquivalent first next := by
  rcases step with (((((principal | fusion) | repair) | erase) | alias) | reset)
  · exact .inl (checkedScriptWithCutRepair_includesPrincipal host principal)
  · exact .inl (checkedCut_includes_cutFusion fusion)
  · exact .inl (.inl (checkedScript_includes_endpointRepair host repair))
  · exact .inl (checkedCut_includes_identity host erase)
  · exact .inl (checkedCut_includes_alias alias)
  · exact .inr reset.scriptEquivalent

private theorem canonical_path_to_checked {first next : CutSource scope decls}
    (path : ContextSteps (canonicalSourceRules host) first next) :
    ReductionPath (QuotientScriptStep checkedRules) (scriptClass first) (scriptClass next) := by
  have steps : ReductionPath (QuotientScriptStep (canonicalSourceRules host)) (scriptClass first) (scriptClass next) :=
    path.lift scriptClass (fun moved => .single ⟨_, _, moved, rfl, rfl⟩)
  exact QuotientScriptStep.mapPathDroppingScripts canonical_root_to_checked steps

theorem PrincipalRoot.checkedCut_root_join_cases {source first next : CutSource scope decls}
    (left : PrincipalRoot host source first) (right : PrincipalRoot host source next) :
    ScriptJoin checkedRules first next ∨
      FullKanPrincipalPair host source first next ∨ OppositeDeclaredEndpointPair source first next := by
  rcases left.canonicalSource_sameRoot_cases right with joined | pending
  · obtain ⟨common, firstPath, nextPath⟩ := joined
    exact .inl ((ScriptJoin.iff_quotientJoin (checkedScriptWithCutRepair_replay host) first next).mpr
      ⟨scriptClass common, canonical_path_to_checked firstPath, canonical_path_to_checked nextPath⟩)
  cases source with
  | compose family cap guards walls => exact .inr (.inl ⟨left, right⟩)
  | pathApply term position =>
    cases term with
    | pathAt family lower upper body => exact .inr (.inr pending)
    | _ => simp [PrincipalRootComparisonPending] at pending
  | _ => simp [PrincipalRootComparisonPending] at pending

private theorem PrincipalRoot.checkedCut_visiblePath_join {source first next : CutSource scope decls}
    (principal : PrincipalRoot host source first) (visible : VisiblePathFamilyRootChange checkedRules source next) :
    ScriptJoin checkedRules first next := by
  cases source with
  | pathApply term position =>
    cases term with
    | pathAt family lower upper body =>
      obtain ⟨_, written, root, rfl⟩ := visible
      exact .ofJoin (principal.checkedScript_pathFamily_join position written (checkedScriptWithCutRepair_sound host root))
    | _ => simp [VisiblePathFamilyRootChange] at visible
  | _ => simp [VisiblePathFamilyRootChange] at visible

private theorem PrincipalRoot.checkedCut_visibleKan_join {source first next : CutSource scope decls}
    (principal : PrincipalRoot host source first) (visible : VisibleKanFamilyChange source next)
    (annotation : (certifiedAnnotationRules host).moves source next) : ScriptJoin checkedRules first next := by
  cases source with
  | compose family cap guards walls =>
    obtain ⟨_, _, rfl⟩ := visible
    exact .ofJoin (principal.checkedScript_kanFamily_join annotation)
  | _ => simp [VisibleKanFamilyChange] at visible

def CheckedOppositeEndpointJoinsFor (rule : RootRelation) (host : Host) : Prop :=
  ∀ {localContext : Presheaf.{0}} {n : Nat} {localScope : Telescope localContext n}
    {localDecls : VariableDeclarations localScope} {source first next : CutSource localScope localDecls},
    PrincipalRoot host source first → PrincipalRoot host source next →
    OppositeDeclaredEndpointPair source first next → ScriptJoin rule first next

abbrev CheckedOppositeEndpointJoins (host : Host) : Prop :=
  CheckedOppositeEndpointJoinsFor (checkedScriptWithCutRepair host) host

theorem PrincipalRoot.checkedCut_nonKan_join_or_endpoints {source first next : CutSource scope decls}
    (principal : PrincipalRoot host source first) (competing : ContextStep checkedRules source next)
    (notFullKan : ¬ FullKanPrincipalPair host source first next) :
    ScriptJoin checkedRules first next ∨
      (PrincipalRoot host source next ∧ OppositeDeclaredEndpointPair source first next) := by
  rcases principal.inner_join_cases_with_annotation_root (checkedScriptWithCutRepair_sound host)
    (checkedScriptWithCutRepair_includesPrincipal host) (checkedCut_introRoot_is_annotation host)
    competing with atRoot | proper | pathFamily
  · rcases principal.checkedCut_competing_root_cases atRoot with other | ⟨kan, certified⟩
    · rcases principal.checkedCut_root_join_cases other with joined | full | endpoints
      · exact .inl joined
      · exact (notFullKan full).elim
      · exact .inr ⟨other, endpoints⟩
    · exact .inl (principal.checkedCut_visibleKan_join kan certified)
  · exact .inl (.ofJoin proper)
  · exact .inl (principal.checkedCut_visiblePath_join pathFamily)

theorem PrincipalRoot.checkedCut_nonKan_join {source first next : CutSource scope decls}
    (opposite : CheckedOppositeEndpointJoins host)
    (principal : PrincipalRoot host source first) (competing : ContextStep checkedRules source next)
    (notFullKan : ¬ FullKanPrincipalPair host source first next) :
    ScriptJoin checkedRules first next :=
  (principal.checkedCut_nonKan_join_or_endpoints competing notFullKan).elim id
    (fun pair => opposite principal pair.1 pair.2)

/-- The typed calculus retains the previous certified repair joins
and joins identity erasure with a certified annotation or body step. -/
inductive CheckedAdministrativeJoin (host : Host) : CutSource scope decls → CutSource scope decls → CutSource scope decls → Prop
  | previousRepair {source first next : CutSource scope decls} :
      DirectCertifiedRepairPeak host source first next → CheckedAdministrativeJoin host source first next
  | certifiedErase {source first next : CutSource scope decls} :
      IdentityAscriptionRoot host source first → (certifiedAnnotationRules host).moves source next →
      CheckedAdministrativeJoin host source first next
  | eraseChild {term next : CutSource scope decls} (written : Expr .formation count scope.dimensionCount) :
      IdentityAscriptionRoot host (.ascribeBuilt written term) term →
      ContextStep (checkedScriptWithCutRepair host) term next →
      CheckedAdministrativeJoin host (.ascribeBuilt written term) term (.ascribeBuilt written next)

theorem CheckedAdministrativeJoin.join {source first next : CutSource scope decls}
    (covered : CheckedAdministrativeJoin host source first next) :
    ScriptJoin checkedRules first next := by
  cases covered with
  | previousRepair complete =>
    cases complete with
    | endpoint repair change =>
      exact .ofJoin ⟨_, .refl _, .single (.root (checkedCut_includes_endpointAscription (endpointRepairAfterAscription_append repair change)))⟩
    | frameType _ fusion bridge => exact .ofJoin ((FusionFrameRepairRoot.type fusion bridge).join checkedCut_includes_frame)
    | frameCode _ fusion bridge => exact .ofJoin ((FusionFrameRepairRoot.code fusion bridge).join checkedCut_includes_frame)
  | certifiedErase erase annotation => exact .ofJoin (erase.checkedScript_annotation_join annotation)
  | eraseChild _ erase child =>
    exact .ofJoin (erase.child_join (checkedScriptWithCutRepair_sound host) (checkedCut_includes_identity host) (.single child))

def CoveredCheckedAdministrativePeak (host : Host) (source first next : CutSource scope decls) : Prop :=
  CheckedAdministrativeJoin host source first next ∨ CheckedAdministrativeJoin host source next first

def CheckedEndpointBoundary (host : Host) (source first next : CutSource scope decls) : Prop :=
  ∃ original actualNext, EndpointRepairRoot host original first ∧ ScriptEquivalent original source ∧
    ScriptEquivalent next actualNext ∧
    ((checkedScriptWithCutRepair host).moves original actualNext ∨
      EndpointCutResidual (checkedScriptWithCutRepair host) original actualNext) ∧
    ¬ EndpointCutResidual (checkedScriptComputations host) original actualNext

theorem checkedCut_endpoint_peak_cases {source first next : CutSource scope decls}
    (repair : (scriptEndpointRepairRules host).moves source first) (competing : ContextStep checkedRules source next) :
    ScriptJoin checkedRules first next ∨ CheckedEndpointBoundary host source first next := by
  classical
  rcases scriptEndpointRepair_join_or_boundary repair competing (checkedScriptWithCutRepair_replay host)
      (checkedScriptWithCutRepair_sound host)
      (fun move => checkedCut_includes_endpointAscription (endpointRepairAfterAscription_includesRepair move))
    with joined | ⟨old, actualNext, atOld, oldScripts, targetScripts, remaining⟩
  · exact .inl joined
  · by_cases base : EndpointCutResidual (checkedScriptComputations host) old actualNext
    · exact .inl (checkedScript_cutResidual_join atOld base targetScripts)
    · exact .inr ⟨old, actualNext, atOld, oldScripts, targetScripts, remaining, base⟩

inductive RemainingCheckedAdministration (host : Host) (source first next : CutSource scope decls) : Prop
  | leftEndpoint : CheckedEndpointBoundary host source first next → RemainingCheckedAdministration host source first next
  | rightEndpoint : CheckedEndpointBoundary host source next first → RemainingCheckedAdministration host source first next
  | other : ¬ (scriptEndpointRepairRules host).moves source first →
      ¬ (scriptEndpointRepairRules host).moves source next → RemainingCheckedAdministration host source first next

theorem checkedCut_administrative_peak_cases {source first next : CutSource scope decls}
    (rooted : (checkedRules).moves source first) (competing : ContextStep checkedRules source next) :
    ScriptJoin checkedRules first next ∨
      (¬ CoveredCheckedAdministrativePeak host source first next ∧ RemainingCheckedAdministration host source first next) := by
  classical
  by_cases covered : CoveredCheckedAdministrativePeak host source first next
  · exact .inl (covered.elim CheckedAdministrativeJoin.join (fun opposite => opposite.join.symm))
  by_cases left : (scriptEndpointRepairRules host).moves source first
  · exact (checkedCut_endpoint_peak_cases left competing).imp id (fun pending => ⟨covered, .leftEndpoint pending⟩)
  by_cases right : (scriptEndpointRepairRules host).moves source next
  · exact (checkedCut_endpoint_peak_cases right (.root rooted)).imp ScriptJoin.symm
      (fun pending => ⟨covered, .rightEndpoint pending⟩)
  · exact .inr ⟨covered, .other left right⟩

def CheckedAdministrativeBoundaryJoins (host : Host) : Prop :=
  ∀ {localContext : Presheaf.{0}} {n : Nat} {localScope : Telescope localContext n}
    {localDecls : VariableDeclarations localScope} {source first next : CutSource localScope localDecls},
    (checkedScriptWithCutRepair host).moves source first →
    ContextStep (checkedScriptWithCutRepair host) source next →
    ¬ PrincipalRoot host source first →
    ¬ CoveredCheckedAdministrativePeak host source first next →
    RemainingCheckedAdministration host source first next →
    ScriptJoin (checkedScriptWithCutRepair host) first next

/-- Wall overlaps are supplied in the checked quotient, in the same
actual full-face wall scope and below the weight of the enclosing box. -/
def CheckedFullKanOverlapsFor (rule : RootRelation) (host : Host) : Prop :=
  ∀ {localContext : Presheaf.{0}} {n arity : Nat} {localScope : Telescope localContext n}
    {localDecls : VariableDeclarations localScope} {family : Expr .formation n (localScope.dimensionCount + 1)}
    {cap : CutSource localScope localDecls} {guards : Fin arity → WrittenFace localScope}
    {walls : ∀ i, WallSource (decls := localDecls) guards i} {first next : CutSource localScope localDecls},
    PrincipalRoot host (.compose family cap guards walls) first →
    PrincipalRoot host (.compose family cap guards walls) next →
    ∀ i j, (fullI : FullWall (guards i)) → (fullJ : FullWall (guards j)) →
      ScriptConversionBelowFor rule
        (.compose family cap guards walls : CutSource localScope localDecls).reductionWeight
        (scriptClass (walls i)) (scriptClass ((fullWall_guards_eq fullJ fullI) ▸ walls j))

abbrev CheckedFullKanOverlaps (host : Host) : Prop :=
  CheckedFullKanOverlapsFor (checkedScriptWithCutRepair host) host

/-- A replayable extension can use its own smaller full-wall
conversions. The new mixed root cases are discharged in that same
extension before the inherited critical-pair analysis. -/
theorem checkedCut_rootPeaks_for (host : Host) (rule : RootRelation)
    (includes : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {d : VariableDeclarations s}
      {source target : CutSource s d}, (checkedScriptWithCutRepair host).moves source target → rule.moves source target)
    (split : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {d : VariableDeclarations s}
      {source first next : CutSource s d}, rule.moves source first → ContextStep rule source next →
      ((checkedScriptWithCutRepair host).moves source first ∧ ContextStep (checkedScriptWithCutRepair host) source next) ∨
        ScriptJoin rule first next)
    (sound : RootSound rule host) (replay : RootScriptReplay rule)
    (terminates : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {d : VariableDeclarations s},
      WellFounded (fun next first : ScriptClass s d => QuotientScriptStep rule first next))
    (nonincrease : CompatibleWeightNonincrease rule)
    (administration : CheckedAdministrativeBoundaryJoins host)
    (opposite : CheckedOppositeEndpointJoinsFor rule host) (overlaps : CheckedFullKanOverlapsFor rule host) :
    ScriptRootContextPeaks rule := by
  classical
  have extend {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {d : VariableDeclarations s}
      {first next : CutSource s d} (joined : ScriptJoin (checkedScriptWithCutRepair host) first next) :
      ScriptJoin rule first next := by
    obtain ⟨left, right, fromFirst, fromNext, same⟩ := joined
    exact ⟨left, right, fromFirst.lift id (fun move => .single (move.weakenRoots includes)),
      fromNext.lift id (fun move => .single (move.weakenRoots includes)), same⟩
  have bounded (bound : Nat) : ScriptRootPeaksBelowFor rule bound := by
    induction bound with
    | zero =>
      intro _ _ _ _ source first next impossible _ _
      exact (Nat.not_lt_zero _ impossible).elim
    | succ bound smaller =>
      intro _ _ _ _ source first next within rooted compatible
      by_cases lower : source.reductionWeight < bound
      · exact smaller lower rooted compatible
      have weight : source.reductionWeight = bound := by omega
      rcases (split rooted compatible).symm with joined | ⟨rooted, compatible⟩
      · exact joined
      by_cases isKan : FullKanPrincipalPair host source first next
      · cases source with
        | compose family cap guards walls =>
          obtain ⟨leftRule, rightRule⟩ := isKan
          refine kanFull_principal_scriptJoin_using_wall_joins sound
            (fun alias => includes (checkedCut_includes_alias alias)) ?_ leftRule rightRule
          intro i j fullI fullJ
          apply ScriptConversionBelowFor.join replay terminates _ (overlaps leftRule rightRule i j fullI fullJ)
          rw [weight]
          exact scriptLocalPeaksBelowFor_of_smaller_roots replay nonincrease smaller
        | _ => simp [FullKanPrincipalPair] at isKan
      by_cases principal : PrincipalRoot host source first
      · rcases principal.checkedCut_nonKan_join_or_endpoints compatible isKan with joined | pair
        · exact extend joined
        · exact opposite principal pair.1 pair.2
      · rcases checkedCut_administrative_peak_cases rooted compatible with joined | ⟨uncovered, remaining⟩
        · exact extend joined
        · exact extend (administration rooted compatible principal uncovered remaining)
  intro _ _ _ _ source first next rooted compatible
  exact bounded (source.reductionWeight + 1) (Nat.lt_succ_self _) rooted compatible

theorem checkedCut_rootPeaks (host : Host)
    (administration : CheckedAdministrativeBoundaryJoins host) (opposite : CheckedOppositeEndpointJoins host)
    (overlaps : CheckedFullKanOverlaps host) : ScriptRootContextPeaks (checkedScriptWithCutRepair host) :=
  checkedCut_rootPeaks_for host _ (fun move => move) (fun root step => .inl ⟨root, step⟩)
    (checkedScriptWithCutRepair_sound host) (checkedScriptWithCutRepair_replay host)
    (checkedScriptWithCutRepair_stronglyNormalizing host) (checkedScriptWithCutRepair_weight_nonincrease host)
    administration opposite overlaps

theorem checkedCut_confluent (host : Host) (administration : CheckedAdministrativeBoundaryJoins host)
    (opposite : CheckedOppositeEndpointJoins host) (overlaps : CheckedFullKanOverlaps host)
    {source first next : ScriptClass scope decls}
    (left : ReductionPath (QuotientScriptStep (checkedScriptWithCutRepair host)) source first)
    (right : ReductionPath (QuotientScriptStep (checkedScriptWithCutRepair host)) source next) :
    ReductionJoin (QuotientScriptStep (checkedScriptWithCutRepair host)) first next :=
  ReductionPath.newman (checkedScriptWithCutRepair_stronglyNormalizing host)
    (quotientScriptLocalPeaks_of_rootPeaks (checkedScriptWithCutRepair_replay host)
      (checkedCut_rootPeaks host administration opposite overlaps)) left right

/-- Symmetric conversion before adjoining the cut shortcut is
characterized by directed joinability after it, under the actual
remaining checked overlaps. -/
theorem checkedScript_conversion_iff_cutRepair_join (host : Host)
    (administration : CheckedAdministrativeBoundaryJoins host)
    (opposite : CheckedOppositeEndpointJoins host) (overlaps : CheckedFullKanOverlaps host)
    (first next : ScriptClass scope decls) :
    ScriptClassConversion (checkedScriptComputations host) first next ↔
      ReductionJoin (QuotientScriptStep (checkedScriptWithCutRepair host)) first next :=
  (checkedScriptWithCutRepair_conversion_iff host first next).symm.trans
    (scriptConversion_iff_join_of_confluence (checkedCut_confluent host administration opposite overlaps)
      first next)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
