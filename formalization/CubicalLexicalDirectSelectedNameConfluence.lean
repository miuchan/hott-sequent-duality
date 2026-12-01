import CubicalLexicalDirectSelectedAscriptionConfluence
import CubicalLexicalDirectCheckedAliasReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

private def nameAtRoot (term : CutSource scope decls) : Option Nat :=
  match term with
  | .name label => some label
  | _ => none

private theorem script_nameAtRoot {first next : CutSource scope decls} (scripts : ScriptEquivalent first next) :
    nameAtRoot first = nameAtRoot next := by
  induction scripts with
  | symm _ same => exact same.symm
  | trans _ _ left right => exact left.trans right
  | _ => rfl

private theorem aliasPaths_keep_names {first next : CutSource scope decls}
    (path : ContextSteps (checkedNameAliasRules host) first next) :
    (∃ label, first = .name label) → ∃ label, next = .name label := by
  induction path with
  | refl => exact id
  | more step _ ih =>
    rintro ⟨name, rfl⟩
    apply ih
    cases step with
    | root move =>
      cases move
      exact ⟨_, rfl⟩

private theorem checkedNames_literal_rootJoin {first left right : CutSource scope decls}
    (origin : CheckedNameAliasRoot host first left) (competing : CheckedNameAliasRoot host first right) :
    ReductionJoin (ContextStep (checkedNameAliasRules host)) left right := by
  obtain ⟨_, _, fromLeft, fromRight, scripts⟩ := checkedNameAliasRules_rootPeaks host origin (.root competing)
  have leftName : ∃ label, left = .name label := by cases origin; exact ⟨_, rfl⟩
  have rightName : ∃ label, right = .name label := by cases competing; exact ⟨_, rfl⟩
  obtain ⟨a, sameLeft⟩ := aliasPaths_keep_names fromLeft leftName
  obtain ⟨b, sameRight⟩ := aliasPaths_keep_names fromRight rightName
  rw [sameLeft] at fromLeft scripts
  rw [sameRight] at fromRight scripts
  have same : a = b := Option.some.inj (script_nameAtRoot scripts)
  subst b
  exact ⟨_, fromLeft, fromRight⟩

private theorem nameAlias_cost_eq {first next : CutSource scope decls}
    (step : ContextStep (checkedNameAliasRules host) first next) :
    next.quoteShapeCost = first.quoteShapeCost := by
  induction step with
  | root move => cases move; rfl
  | @composeWall _ _ _ _ _ _ _ _ before after row _ others ih =>
    have same : (fun i => (after i).quoteShapeCost) = fun i => (before i).quoteShapeCost := by
      funext i
      by_cases selected : i = row
      · subst i
        exact ih
      · rw [others i selected]
    simp only [quoteShapeCost, same]
  | _ => simp_all only [quoteShapeCost]

private theorem checkedAlias_literal_terminating (host : Host) :
    WellFounded (fun next first : CutSource scope decls => ContextStep (checkedNameAliasRules host) first next) := by
  refine Subrelation.wf ?_ (InvImage.wf scriptClass (checkedWithNameAliasRules_stronglyNormalizing host))
  intro next first step
  exact ⟨first, next, step.weakenRoots (nextRule := checkedWithNameAliasRules host) Or.inr, rfl, rfl⟩

private theorem principal_cannot_name {first next : CutSource scope decls}
    (move : PrincipalRoot host first next) : nameAtRoot first = none := by
  cases move <;> rfl

private theorem administration_cannot_name {first next : CutSource scope decls}
    (move : (ascriptionComputationRules host).moves first next) : nameAtRoot first = none := by
  rcases move with (ordinary | code) | expose
  · cases ordinary; rfl
  · cases code; rfl
  · cases expose; rfl

private def ascriptionAtRoot (term : CutSource scope decls) : Prop :=
  match term with
  | .ascribeBuilt _ _ | .ascribeBuiltCode _ _ => True
  | _ => False

private theorem administration_can_ascribe {first next : CutSource scope decls}
    (move : (ascriptionComputationRules host).moves first next) : ascriptionAtRoot first := by
  rcases move with (ordinary | code) | expose
  · cases ordinary; exact True.intro
  · cases code; exact True.intro
  · cases expose; exact True.intro

private theorem principal_cannot_ascribe {first next : CutSource scope decls}
    (move : PrincipalRoot host first next) : ¬ ascriptionAtRoot first := by
  cases move <;> exact id

namespace PrincipalSelectionProfile

variable (profile : PrincipalSelectionProfile host)

def selectedAscriptionNameRules : RootRelation :=
  ⟨fun first next => profile.selectedAscriptionRules.moves first next ∨ CheckedNameAliasRoot host first next⟩

theorem selectedAscriptionName_sound : RootSound profile.selectedAscriptionNameRules host :=
  fun edge => edge.elim profile.selectedAscription_sound (checkedNameAliasRules_sound host)

private def selectedAndIdentity : RootRelation :=
  ⟨fun first next => profile.selectedMoves first next ∨ (identityAscriptionRules host).moves first next⟩

private theorem selected_ascription_rank {first next : CutSource scope decls}
    (step : ContextStep profile.selectedAscriptionRules first next) :
    Prod.Lex Nat.lt Nat.lt (next.reductionWeight, next.quoteShapeCost) (first.reductionWeight, first.quoteShapeCost) :=
  withCodeExposure_rank_lt (base := profile.selectedAndIdentity)
    (fun move => move.elim profile.selected_decreases (identityAscriptionRules_decreases host)) step

/-- At a fixed structural and exposure rank, the well-founded
checked term-name relation supplies the final decrease. -/
theorem selectedAscriptionName_stronglyNormalizing :
    WellFounded (fun next first : CutSource scope decls => ContextStep profile.selectedAscriptionNameRules first next) := by
  let aliases : WellFoundedRelation (CutSource scope decls) :=
    ⟨fun next first => ContextStep (checkedNameAliasRules host) first next, checkedAlias_literal_terminating host⟩
  let earlier := Prod.lex Nat.lt_wfRel Nat.lt_wfRel
  refine Subrelation.wf ?_ (InvImage.wf (fun term => ((term.reductionWeight, term.quoteShapeCost), term))
    (Prod.lex earlier aliases).wf)
  intro next first step
  rcases ContextStep.splitRootUnion (left := profile.selectedAscriptionRules) (right := checkedNameAliasRules host) step with
    chosen | alias
  · exact .left _ _ (profile.selected_ascription_rank chosen)
  · have weights : next.reductionWeight = first.reductionWeight := congrArg Prod.fst alias.checkedNameAlias_lexRank_eq
    have costs := nameAlias_cost_eq alias
    change Prod.Lex (Prod.Lex Nat.lt Nat.lt) aliases.rel
      ((next.reductionWeight, next.quoteShapeCost), next) ((first.reductionWeight, first.quoteShapeCost), first)
    rw [weights, costs]
    exact .right _ alias

private theorem selectedAscriptionName_excludes_intro : ExcludesPrincipalIntro profile.selectedAscriptionNameRules := by
  intro _ _ _ _ _ _ move shell
  rcases move with prior | alias
  · rcases profile.selectedAscription_moves_iff.mp prior with selected | ascription
    · cases profile.selected_principal selected <;> exact shell
    · rcases ascription with (ordinary | code) | exposure
      · cases ordinary; exact shell
      · cases code; exact shell
      · cases exposure; exact shell
  · cases alias; exact shell

theorem selectedAscriptionName_rootPeaks : RootContextPeaks profile.selectedAscriptionNameRules := by
  intro _ _ _ _ _ _ _ origin competing
  rcases origin with prior | alias
  · rcases profile.selectedAscription_moves_iff.mp prior with selected | ascription
    · refine profile.selected_rootPeak_with (rule := profile.selectedAscriptionNameRules)
        (fun move => .inl (profile.selectedAscription_moves_iff.mpr (.inl move)))
        profile.selectedAscriptionName_sound profile.selectedAscriptionName_excludes_intro ?_ selected competing
      intro _ _ _ _ _ _ _ own other
      rcases other with fromCore | name
      · rcases profile.selectedAscription_moves_iff.mp fromCore with root | admin
        · exact Option.some.inj (own.symm.trans root)
        · exact (principal_cannot_ascribe (profile.selected_principal own) (administration_can_ascribe admin)).elim
      · cases name
        have impossible := principal_cannot_name (profile.selected_principal own)
        cases impossible
    · refine ascriptionComputation_rootPeak_with (rule := profile.selectedAscriptionNameRules)
        (fun move => .inl (profile.selectedAscription_moves_iff.mpr (.inr move)))
        profile.selectedAscriptionName_sound ascription ?_ competing
      intro _ other
      rcases other with fromCore | name
      · rcases profile.selectedAscription_moves_iff.mp fromCore with root | admin
        · exact (principal_cannot_ascribe (profile.selected_principal root) (administration_can_ascribe ascription)).elim
        · exact admin
      · cases name
        have impossible := administration_cannot_name ascription
        cases impossible
  · cases alias with
    | alias less priorAt nextAt reads =>
      cases competing with
      | root other =>
        rcases other with prior | name
        · rcases profile.selectedAscription_moves_iff.mp prior with selected | ascription
          · have impossible := principal_cannot_name (profile.selected_principal selected)
            cases impossible
          · have impossible := administration_cannot_name ascription
            cases impossible
        · exact (checkedNames_literal_rootJoin (.alias less priorAt nextAt reads) name).map id
            (fun step => step.weakenRoots (nextRule := profile.selectedAscriptionNameRules) Or.inr)

/-- Literal confluence of the selected principal, checked
ascription and descending term-name computations together. -/
theorem selectedAscriptionName_confluent {source first next : CutSource scope decls}
    (left : ContextSteps profile.selectedAscriptionNameRules source first)
    (right : ContextSteps profile.selectedAscriptionNameRules source next) :
    ReductionJoin (ContextStep profile.selectedAscriptionNameRules) first next :=
  ContextSteps.confluent_of_rootPeaks profile.selectedAscriptionName_rootPeaks
    profile.selectedAscriptionName_stronglyNormalizing left right

theorem selectedAscriptionName_step_observe {first next : CutSource scope decls}
    (step : ContextStep profile.selectedAscriptionNameRules first next) : observe host first = observe host next :=
  (step.toEquality profile.selectedAscriptionName_sound).observe_eq

theorem selectedAscriptionName_path_readback {first next : CutSource scope decls}
    (path : ContextSteps profile.selectedAscriptionNameRules first next) (receiver : Conversions) :
    (compile host first).bind (ParameterSurface.infer receiver) =
      (compile host next).bind (ParameterSurface.infer receiver) := by
  rw [observe_compiled, observe_compiled]
  exact (path.toEquality profile.selectedAscriptionName_sound).observe_eq

end PrincipalSelectionProfile

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
