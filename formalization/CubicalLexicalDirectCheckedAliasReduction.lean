import CubicalLexicalDirectCheckedReadingAliases

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

private def rootName {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
    {decls : VariableDeclarations scope} : CutSource scope decls → Option Nat
  | .name label => some label
  | _ => none

private theorem ScriptEquivalent.rootName_eq {first next : CutSource scope decls}
    (same : ScriptEquivalent first next) : rootName first = rootName next := by
  induction same with
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | _ => rfl

private theorem rootName_exact {term : CutSource scope decls} {label : Nat}
    (found : rootName term = some label) : term = .name label := by
  cases term <;> simp_all [rootName]

theorem checkedNameAliasRules_replay (host : Host) : RootScriptReplay (checkedNameAliasRules host) := by
  rintro _ _ _ _ _ _ recoded step same
  cases step with
  | alias smaller firstAt nextAt agree =>
    have spelling : recoded = .name _ := rootName_exact same.rootName_eq.symm
    subst recoded
    exact ⟨_, .alias smaller firstAt nextAt agree, .refl _⟩

theorem checkedWithNameAliasRules_replay (host : Host) : RootScriptReplay (checkedWithNameAliasRules host) := by
  rintro _ _ _ _ _ _ _ (checked | alias) same
  · obtain ⟨_, step, spelling⟩ := checkedScriptWithCutRepair_replay host checked same
    exact ⟨_, .inl step, spelling⟩
  · obtain ⟨_, step, spelling⟩ := checkedNameAliasRules_replay host alias same
    exact ⟨_, .inr step, spelling⟩

def nameCost : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {decls : VariableDeclarations scope} → CutSource scope decls → Nat
  | _, _, _, _, .name label => label
  | _, _, _, _, .ascribe _ _ | _, _, _, _, .ascribeCode _ _ | _, _, _, _, .variable _ => 0
  | _, _, _, _, .ascribeBuilt _ child | _, _, _, _, .ascribeBuiltCode _ child
  | _, _, _, _, .first child | _, _, _, _, .second child | _, _, _, _, .pathApply child _
  | _, _, _, _, .unglue child | _, _, _, _, .cut _ child | _, _, _, _, .lambda _ child
  | _, _, _, _, .pathAbstract child => nameCost child
  | _, _, _, _, .apply left right | _, _, _, _, .pair _ _ left right | _, _, _, _, .glue _ left right =>
    nameCost left + nameCost right
  | _, _, _, _, .pathAt _ lower upper body => nameCost lower + nameCost upper + nameCost body
  | _, _, _, _, .compose _ cap _ walls => nameCost cap + wallWeight (fun i => nameCost (walls i))

private theorem ScriptEquivalent.nameCost_eq {first next : CutSource scope decls}
    (same : ScriptEquivalent first next) : nameCost first = nameCost next := by
  induction same with
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | compose _ _ _ _ cap walls =>
    simp only [nameCost, cap, funext walls]
  | _ => simp_all only [nameCost] <;> rfl

private def nameCostOnClass : ScriptClass scope decls → Nat :=
  Quotient.lift nameCost (fun _ _ script => script.nameCost_eq)

private theorem alias_preserves_rank_components {first next : CutSource scope decls}
    (move : ContextStep (checkedNameAliasRules host) first next) :
    next.preorderWord = first.preorderWord ∧
    ascriptionCost writtenFormationRank next = ascriptionCost writtenFormationRank first ∧
    next.annotationWeight = first.annotationWeight ∧ nameCost next < nameCost first := by
  induction move with
  | root step =>
    cases step with
    | alias smaller _ _ _ => exact ⟨rfl, rfl, rfl, smaller⟩
  | @composeWall _ _ _ _ localDecls _ _ guards before after index _ others ih =>
    have unchanged {β} (measure : ∀ i, WallSource (decls := localDecls) guards i → β)
        (chosen : measure index (after index) = measure index (before index)) :
        (fun i => measure i (after i)) = fun i => measure i (before i) := by
      funext i
      by_cases selected : i = index
      · subst i
        exact chosen
      · rw [others i selected]
    have words := unchanged (fun _ term => term.preorderWord) ih.1
    have costs := unchanged (fun _ term => ascriptionCost writtenFormationRank term) ih.2.1
    have annotations := unchanged (fun _ term => term.annotationWeight) ih.2.2.1
    have smaller := wallWeight_lt_at index ih.2.2.2 (fun i different => congrArg nameCost (others i different))
    simp only [preorderWord, ascriptionCost, annotationWeight, nameCost, words, costs, annotations,
      true_and, Nat.add_lt_add_iff_left]
    exact smaller
  | _ =>
    simp_all only [preorderWord, ascriptionCost, annotationWeight, nameCost, true_and, and_self] <;> omega

theorem ContextStep.checkedNameAlias_cost_lt {first next : CutSource scope decls}
    (move : ContextStep (checkedNameAliasRules host) first next) :
    nameCost next < nameCost first :=
  (alias_preserves_rank_components move).2.2.2

private theorem alias_computationRank_eq {first next : CutSource scope decls}
    (move : ContextStep (checkedNameAliasRules host) first next) :
    computationRank next = computationRank first := by
  obtain ⟨words, costs, annotations, _⟩ := alias_preserves_rank_components move
  have weight := congrArg List.length words
  rw [preorderWord_length, preorderWord_length] at weight
  exact Prod.ext (Prod.ext (Prod.ext weight (congrArg preorderValue words)) costs) annotations

theorem ContextStep.checkedNameAlias_lexRank_eq {first next : CutSource scope decls}
    (move : ContextStep (checkedNameAliasRules host) first next) :
    next.lexRank = first.lexRank :=
  congrArg (fun rank : ComputationRank => rank.1.1) (alias_computationRank_eq move)

theorem checkedWithNameAliasRules_weight_nonincrease (host : Host) :
    CompatibleWeightNonincrease (checkedWithNameAliasRules host) := by
  intro _ _ _ _ first next move
  have components : ContextStep (checkedScriptWithCutRepair host) first next ∨
      ContextStep (checkedNameAliasRules host) first next := ContextStep.splitRootUnion move
  rcases components with checked | alias
  · exact checkedScriptWithCutRepair_weight_nonincrease host checked
  · have sizes := congrArg List.length (alias_preserves_rank_components alias).1
    rw [preorderWord_length, preorderWord_length] at sizes
    exact Nat.le_of_eq sizes

theorem QuotientScriptStep.checkedNameAliasWeight_le
    {first next : ScriptClass scope decls} (step : QuotientScriptStep (checkedWithNameAliasRules host) first next) :
    scriptClassWeight next ≤ scriptClassWeight first := by
  obtain ⟨written, reached, move, rfl, rfl⟩ := step
  exact checkedWithNameAliasRules_weight_nonincrease host move

/-- Every compatible checked computation still decreases the old
quotient rank. Every compatible alias step leaves that rank fixed
and strictly decreases the sum of primitive name labels. -/
theorem checkedWithNameAliasRules_stronglyNormalizing (host : Host) :
    WellFounded (fun next first : ScriptClass scope decls =>
      QuotientScriptStep (checkedWithNameAliasRules host) first next) := by
  refine Subrelation.wf ?_ (InvImage.wf (fun state => (quotientComputationRank state, nameCostOnClass state))
    (Prod.lex ⟨ComputationOrder, computationOrder_wellFounded⟩ Nat.lt_wfRel).wf)
  rintro _ _ ⟨first, next, move, rfl, rfl⟩
  have components : ContextStep (checkedScriptWithCutRepair host) first next ∨
      ContextStep (checkedNameAliasRules host) first next := ContextStep.splitRootUnion move
  rcases components with checked | alias
  · exact .left _ _ (checkedScriptWithCutRepair_rank_decreases ⟨first, next, checked, rfl, rfl⟩)
  · change Prod.Lex ComputationOrder Nat.lt (computationRank next, nameCost next) (computationRank first, nameCost first)
    rw [alias_computationRank_eq alias]
    exact .right _ (alias_preserves_rank_components alias).2.2.2

theorem checkedWithNameAliasRules_reaches_normal_preserving {first : CutSource scope decls}
    {reading : SurfaceReading scope} (accepted : Derives host first reading) :
    ∃ terminal after, ContextSteps (checkedWithNameAliasRules host) first terminal ∧
      Derives host terminal after ∧ reading.inferredMember = after.inferredMember ∧
      ∀ next, ¬ QuotientScriptStep (checkedWithNameAliasRules host) (scriptClass terminal) next :=
  soundScript_reaches_normal_preserving (checkedWithNameAliasRules_sound host) (checkedWithNameAliasRules_replay host)
    (checkedWithNameAliasRules_stronglyNormalizing host) accepted

theorem checkedNameAliasRules_rootPeaks (host : Host) : ScriptRootContextPeaks (checkedNameAliasRules host) := by
  intro _ _ _ _ _ _ _ rooted competing
  cases rooted with
  | @alias _ leftLabel _ _ _ _ _ leftSource leftTarget leftRead =>
    cases competing with
    | root other =>
      cases other with
      | @alias _ rightLabel _ _ _ _ _ rightSource rightTarget rightRead =>
        have equal := leftRead.symm.trans
          ((congrArg SurfaceReading.inferredMember (sameReading leftSource rightSource)).trans rightRead)
        rcases Nat.lt_trichotomy leftLabel rightLabel with leftLower | same | rightLower
        · exact ⟨_, _, .refl _, .single (.root (.alias leftLower rightTarget leftTarget equal.symm)), .refl _⟩
        · subst rightLabel
          exact ⟨_, _, .refl _, .refl _, .refl _⟩
        · exact ⟨_, _, .single (.root (.alias rightLower leftTarget rightTarget equal)), .refl _, .refl _⟩

/-- The contextual alias rules are confluent by themselves, including
under binders, cuts and all ordered Kan walls. -/
theorem checkedNameAliasRules_confluent (host : Host)
    {source first next : ScriptClass scope decls}
    (left : ReductionPath (QuotientScriptStep (checkedNameAliasRules host)) source first)
    (right : ReductionPath (QuotientScriptStep (checkedNameAliasRules host)) source next) :
    ReductionJoin (QuotientScriptStep (checkedNameAliasRules host)) first next := by
  have terminates : WellFounded (fun next first : ScriptClass scope decls =>
      QuotientScriptStep (checkedNameAliasRules host) first next) :=
    Subrelation.wf (fun move => QuotientScriptStep.weakenRoots (fun edge => Or.inr edge) move)
      (checkedWithNameAliasRules_stronglyNormalizing host)
  exact ReductionPath.newman terminates
    (quotientScriptLocalPeaks_of_rootPeaks (checkedNameAliasRules_replay host) (checkedNameAliasRules_rootPeaks host)) left right

private theorem aliasStep_excludes_oldStep {source target : CutSource scope decls}
    (alias : ContextStep (checkedNameAliasRules host) source target)
    (checked : ContextStep (checkedScriptWithCutRepair host) source target) : False := by
  have ranks := alias_computationRank_eq alias
  have descends := checkedScriptWithCutRepair_rank_decreases ⟨source, target, checked, rfl, rfl⟩
  change ComputationOrder (computationRank target) (computationRank source) at descends
  rw [ranks] at descends
  have irreflexive (rank : ComputationRank) : ¬ ComputationOrder rank rank := by
    induction rank using computationOrder_wellFounded.induction with
    | h rank smaller =>
      intro loop
      exact smaller rank loop loop
  exact irreflexive _ descends

private theorem aliasExtension_introRoot_is_annotation (host : Host) :
    IntroRootIsAnnotation (checkedWithNameAliasRules host) := by
  rintro _ _ _ _ _ _ (checked | alias) introShape
  · exact checkedCut_introRoot_is_annotation host checked introShape
  · cases alias
    exact introShape.elim

private theorem aliasStep_excludes_pathFamily {source next : CutSource scope decls}
    (alias : ContextStep (checkedNameAliasRules host) source next)
    (visible : VisiblePathFamilyRootChange (checkedWithNameAliasRules host) source next) : False := by
  cases source with
  | pathApply term position =>
    cases term with
    | pathAt family low high body =>
      obtain ⟨_, _, root, rfl⟩ := visible
      rcases root with checked | rename
      · exact aliasStep_excludes_oldStep alias (.pathApply position (.root checked))
      · cases rename
    | _ => simp [VisiblePathFamilyRootChange] at visible
  | _ => simp [VisiblePathFamilyRootChange] at visible

/-- A name alias in any term position commutes with a principal
computation. The proof rechecks the real operand and lifts the
residual through the original cut or selected Kan wall. -/
theorem PrincipalRoot.checkedNameAlias_join {source first next : CutSource scope decls}
    (principal : PrincipalRoot host source first)
    (alias : ContextStep (checkedNameAliasRules host) source next) :
    ReductionJoin (ContextStep (checkedWithNameAliasRules host)) first next := by
  have introduced : IncludesPrincipal (checkedWithNameAliasRules host) host :=
    fun move => .inl (checkedScriptWithCutRepair_includesPrincipal host move)
  have moved : ContextStep (checkedWithNameAliasRules host) source next := alias.weakenRoots Or.inr
  rcases principal.inner_join_cases_with_annotation_root (checkedWithNameAliasRules_sound host)
    introduced (aliasExtension_introRoot_is_annotation host) moved with sameRoot | joined | visible
  · rcases sameRoot with checked | name
    · exact (aliasStep_excludes_oldStep alias (.root checked)).elim
    · cases name
      cases principal
  · exact joined
  · exact (aliasStep_excludes_pathFamily alias visible).elim

/-- Only non-principal inherited roots can have uncovered mixed
comparisons with a name contraction. -/
def CheckedMixedAliasAdministration (host : Host) : Prop :=
  ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {d : VariableDeclarations s}
    {source first next : CutSource s d},
    (checkedScriptWithCutRepair host).moves source first → ¬ PrincipalRoot host source first →
    ContextStep (checkedNameAliasRules host) source next → ScriptJoin (checkedWithNameAliasRules host) first next

private theorem aliasExtension_root_cases (host : Host) (mixed : CheckedMixedAliasAdministration host)
    {source first next : CutSource scope decls} (rooted : (checkedWithNameAliasRules host).moves source first)
    (competing : ContextStep (checkedWithNameAliasRules host) source next) :
    ((checkedScriptWithCutRepair host).moves source first ∧ ContextStep (checkedScriptWithCutRepair host) source next) ∨
      ScriptJoin (checkedWithNameAliasRules host) first next := by
  classical
  have components : ContextStep (checkedScriptWithCutRepair host) source next ∨
      ContextStep (checkedNameAliasRules host) source next := ContextStep.splitRootUnion competing
  rcases rooted with old | alias <;> rcases components with oldOther | aliasOther
  · exact .inl ⟨old, oldOther⟩
  · refine .inr ?_
    by_cases principal : PrincipalRoot host source first
    · exact .ofJoin (principal.checkedNameAlias_join aliasOther)
    · exact mixed old principal aliasOther
  · cases alias
    exact (checked_name_terminal host _ _ oldOther).elim
  · obtain ⟨left, right, fromFirst, fromNext, same⟩ := checkedNameAliasRules_rootPeaks host alias aliasOther
    exact .inr ⟨left, right, fromFirst.lift id (fun move => .single (move.weakenRoots Or.inr)),
      fromNext.lift id (fun move => .single (move.weakenRoots Or.inr)), same⟩

theorem checkedWithNameAliasRules_rootPeaks (host : Host)
    (administration : CheckedAdministrativeBoundaryJoins host) (mixed : CheckedMixedAliasAdministration host)
    (opposite : CheckedOppositeEndpointJoinsFor (checkedWithNameAliasRules host) host)
    (overlaps : CheckedFullKanOverlapsFor (checkedWithNameAliasRules host) host) :
    ScriptRootContextPeaks (checkedWithNameAliasRules host) :=
  checkedCut_rootPeaks_for host _ Or.inl (aliasExtension_root_cases host mixed)
    (checkedWithNameAliasRules_sound host) (checkedWithNameAliasRules_replay host)
    (checkedWithNameAliasRules_stronglyNormalizing host) (checkedWithNameAliasRules_weight_nonincrease host)
    administration opposite overlaps

/-- Smaller full-wall conversions are read in the alias-extended
calculus, so certified name aliases are available in this induction. -/
theorem checkedWithNameAliasRules_confluent (host : Host)
    (administration : CheckedAdministrativeBoundaryJoins host) (mixed : CheckedMixedAliasAdministration host)
    (opposite : CheckedOppositeEndpointJoinsFor (checkedWithNameAliasRules host) host)
    (overlaps : CheckedFullKanOverlapsFor (checkedWithNameAliasRules host) host)
    {source first next : ScriptClass scope decls}
    (left : ReductionPath (QuotientScriptStep (checkedWithNameAliasRules host)) source first)
    (right : ReductionPath (QuotientScriptStep (checkedWithNameAliasRules host)) source next) :
    ReductionJoin (QuotientScriptStep (checkedWithNameAliasRules host)) first next :=
  ReductionPath.newman (checkedWithNameAliasRules_stronglyNormalizing host)
    (quotientScriptLocalPeaks_of_rootPeaks (checkedWithNameAliasRules_replay host)
      (checkedWithNameAliasRules_rootPeaks host administration mixed opposite overlaps)) left right

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
