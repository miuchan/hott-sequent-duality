import CubicalLexicalDirectSelectedNameConfluence
import CubicalLexicalDirectCanonicalAscriptionAliases

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

private theorem quoteShapeCost_eq_of_roots {rule : RootRelation}
    (roots : ∀ {c n} {s : Telescope c n} {ds : VariableDeclarations s}
      {first next : CutSource s ds}, rule.moves first next → next.quoteShapeCost = first.quoteShapeCost)
    {first next : CutSource scope decls} (step : ContextStep rule first next) :
    next.quoteShapeCost = first.quoteShapeCost := by
  induction step with
  | root root => exact roots root
  | @composeWall _ _ _ _ _ _ _ _ before after row _ others ih =>
    have measures : (fun i => (after i).quoteShapeCost) = fun i => (before i).quoteShapeCost := by
      funext i
      by_cases selected : i = row
      · subst i
        exact ih
      · rw [others i selected]
    simp only [quoteShapeCost, measures]
  | _ => simp_all only [quoteShapeCost]

private theorem nameAlias_ascriptionCost_eq {first next : CutSource scope decls}
    (step : ContextStep (checkedNameAliasRules host) first next) :
    ascriptionCost writtenFormationRank next = ascriptionCost writtenFormationRank first := by
  induction step with
  | root root => cases root; rfl
  | @composeWall _ _ _ _ _ _ _ _ before after row _ others ih =>
    have measures : (fun i => ascriptionCost writtenFormationRank (after i)) =
        fun i => ascriptionCost writtenFormationRank (before i) := by
      funext i
      by_cases selected : i = row
      · subst i
        exact ih
      · rw [others i selected]
    simp only [ascriptionCost, measures]
  | _ => simp_all only [ascriptionCost]

namespace PrincipalSelectionProfile

variable (profile : PrincipalSelectionProfile host)

/-- Keep selected principal reductions, checked identity and code
exposure, descending name aliases, and the least type spelling. -/
def selectedAscriptionAliasRules : RootRelation :=
  withCanonicalTypeAliases host profile.selectedAscriptionNameRules

theorem selectedAscriptionAlias_sound : RootSound profile.selectedAscriptionAliasRules host :=
  withCanonicalTypeAliases_sound profile.selectedAscriptionName_sound

private def selectedIdentity : RootRelation :=
  ⟨fun first next => profile.selectedMoves first next ∨ (identityAscriptionRules host).moves first next⟩

private theorem selectedAscriptionRank {first next : CutSource scope decls}
    (step : ContextStep profile.selectedAscriptionRules first next) :
    Prod.Lex Nat.lt Nat.lt (next.reductionWeight, next.quoteShapeCost) (first.reductionWeight, first.quoteShapeCost) :=
  withCodeExposure_rank_lt (base := profile.selectedIdentity)
    (fun root => root.elim profile.selected_decreases (identityAscriptionRules_decreases host)) step

/-- The first two counters handle principal reductions and exposure.
At a tie, a type alias reduces the written annotation cost. Name
changes retain all three counters and use the existing final order. -/
theorem selectedAscriptionAlias_stronglyNormalizing :
    WellFounded (fun next first : CutSource scope decls => ContextStep profile.selectedAscriptionAliasRules first next) := by
  let structural := Prod.lex Nat.lt_wfRel Nat.lt_wfRel
  let last : WellFoundedRelation (CutSource scope decls) :=
    ⟨fun next first => ContextStep profile.selectedAscriptionNameRules first next,
      profile.selectedAscriptionName_stronglyNormalizing⟩
  let rank (term : CutSource scope decls) :=
    ((term.reductionWeight, term.quoteShapeCost), (ascriptionCost writtenFormationRank term, term))
  refine Subrelation.wf ?_ (InvImage.wf rank (Prod.lex structural (Prod.lex Nat.lt_wfRel last)).wf)
  intro next first move
  rcases ContextStep.splitRootUnion (left := profile.selectedAscriptionNameRules) (right := canonicalTypeAliasRules host) move
    with earlier | alias
  · rcases ContextStep.splitRootUnion (left := profile.selectedAscriptionRules) (right := checkedNameAliasRules host) earlier
      with chosen | name
    · exact .left _ _ (profile.selectedAscriptionRank chosen)
    · have weights : next.reductionWeight = first.reductionWeight := congrArg Prod.fst name.checkedNameAlias_lexRank_eq
      have shapes := quoteShapeCost_eq_of_roots (rule := checkedNameAliasRules host)
        (fun step => by cases step; rfl) name
      have annotations := nameAlias_ascriptionCost_eq name
      change Prod.Lex (Prod.Lex Nat.lt Nat.lt) (Prod.Lex Nat.lt last.rel)
        ((next.reductionWeight, next.quoteShapeCost), (ascriptionCost writtenFormationRank next, next))
        ((first.reductionWeight, first.quoteShapeCost), (ascriptionCost writtenFormationRank first, first))
      rw [weights, shapes, annotations]
      exact .right _ (.right _ earlier)
  · have ⟨words, annotations⟩ := (alias.weakenRoots (nextRule := ascriptionAliasRules host writtenFormationRank)
      CanonicalTypeAliasRoot.as_alias).ascriptionAlias_descends
    have weights := congrArg List.length words
    rw [preorderWord_length, preorderWord_length] at weights
    have shapes := quoteShapeCost_eq_of_roots (rule := canonicalTypeAliasRules host)
      (fun step => by cases step; rfl) alias
    change Prod.Lex (Prod.Lex Nat.lt Nat.lt) (Prod.Lex Nat.lt last.rel)
      ((next.reductionWeight, next.quoteShapeCost), (ascriptionCost writtenFormationRank next, next))
      ((first.reductionWeight, first.quoteShapeCost), (ascriptionCost writtenFormationRank first, first))
    rw [weights, shapes]
    exact .right _ (.left _ _ annotations)

private theorem selectedAscriptionAlias_excludes_intro : ExcludesPrincipalIntro profile.selectedAscriptionAliasRules := by
  intro _ _ _ _ _ _ move shell
  rcases move with (prior | name) | alias
  · rcases profile.selectedAscription_moves_iff.mp prior with selected | ascription
    · cases profile.selected_principal selected <;> exact shell
    · rcases ascription with (ordinary | code) | exposure
      · cases ordinary; exact shell
      · cases code; exact shell
      · cases exposure; exact shell
  · cases name; exact shell
  · cases alias; exact shell

private theorem liftEarlierJoin {first next : CutSource scope decls}
    (join : ReductionJoin (ContextStep profile.selectedAscriptionNameRules) first next) :
    ReductionJoin (ContextStep profile.selectedAscriptionAliasRules) first next :=
  join.map id (fun move => move.weakenRoots (nextRule := profile.selectedAscriptionAliasRules) Or.inl)

private theorem retainsAdministrative
    {c n} {s : Telescope c n} {ds : VariableDeclarations s} {first next : CutSource s ds}
    (move : (ascriptionComputationRules host).moves first next) : profile.selectedAscriptionAliasRules.moves first next :=
  .inl (.inl (profile.selectedAscription_moves_iff.mpr (.inr move)))

private theorem includesOrdinaryIdentity : IncludesIdentityAscription profile.selectedAscriptionAliasRules host :=
  fun root => profile.retainsAdministrative (.inl (.inl root))

private theorem codeAscription_rootPeak {written : Expr .code count scope.dimensionCount} {body first next : CutSource scope decls}
    (origin : (ascriptionComputationRules host).moves (.ascribeBuiltCode written body) first)
    (competing : ContextStep profile.selectedAscriptionAliasRules (.ascribeBuiltCode written body) next) :
    ReductionJoin (ContextStep profile.selectedAscriptionAliasRules) first next := by
  refine ascriptionComputation_rootPeak_with profile.retainsAdministrative profile.selectedAscriptionAlias_sound origin ?_ competing
  intro _ root
  rcases root with (prior | name) | alias
  · rcases profile.selectedAscription_moves_iff.mp prior with selected | ascription
    · cases profile.selected_principal selected
    · exact ascription
  · cases name
  · cases alias

theorem selectedAscriptionAlias_rootPeaks : RootContextPeaks profile.selectedAscriptionAliasRules := by
  intro _ _ _ _ _ _ _ origin competing
  rcases origin with (prior | name) | alias
  · rcases profile.selectedAscription_moves_iff.mp prior with selected | ascription
    · refine profile.selected_rootPeak_with (rule := profile.selectedAscriptionAliasRules)
        (fun move => .inl (.inl (profile.selectedAscription_moves_iff.mpr (.inl move))))
        profile.selectedAscriptionAlias_sound profile.selectedAscriptionAlias_excludes_intro ?_ selected competing
      intro _ _ _ _ _ _ _ own other
      rcases other with (earlier | termName) | change
      · rcases profile.selectedAscription_moves_iff.mp earlier with real | admin
        · exact Option.some.inj (own.symm.trans real)
        · rcases admin with (ordinary | code) | exposure
          · cases ordinary; cases profile.selected_principal own
          · cases code; cases profile.selected_principal own
          · cases exposure; cases profile.selected_principal own
      · cases termName; cases profile.selected_principal own
      · cases change; cases profile.selected_principal own
    · rcases ascription with (type | code) | exposure
      · cases type with
        | erase formed checked chosen =>
          have original := IdentityAscriptionRoot.erase formed checked chosen
          cases competing with
          | root other =>
            rcases other with earlier | change
            · exact profile.liftEarlierJoin (profile.selectedAscriptionName_rootPeaks
                (.inl (profile.selectedAscription_moves_iff.mpr (.inr (.inl (.inl original))))) (.root earlier))
            · exact (change.join_identity original profile.includesOrdinaryIdentity).symm
          | ascribeBuilt _ step =>
            exact original.child_join profile.selectedAscriptionAlias_sound profile.includesOrdinaryIdentity (.single step)
      · cases code with
        | erase formed checked chosen =>
          exact profile.codeAscription_rootPeak (.inl (.inr (.erase formed checked chosen))) competing
      · cases exposure with
        | expose formed checked offered decoded =>
          exact profile.codeAscription_rootPeak (.inr (.expose formed checked offered decoded)) competing
  · cases name with
    | alias smaller firstAt nextAt same =>
      cases competing with
      | root other =>
        rcases other with earlier | impossible
        · exact profile.liftEarlierJoin (profile.selectedAscriptionName_rootPeaks
            (.inr (.alias smaller firstAt nextAt same)) (.root earlier))
        · cases impossible
  · cases alias with
    | rename old least checked coercion smaller =>
      have original := CanonicalTypeAliasRoot.rename old least checked coercion smaller
      cases competing with
      | root other =>
        rcases other with (earlier | name) | another
        · rcases profile.selectedAscription_moves_iff.mp earlier with selected | ascription
          · cases profile.selected_principal selected
          · rcases ascription with (ordinary | code) | exposure
            · exact original.join_identity ordinary profile.includesOrdinaryIdentity
            · cases code
            · cases exposure
        · cases name
        · exact (original.targets_equal another) ▸ ReductionJoin.refl _ _
      | ascribeBuilt _ step =>
        exact original.join_body profile.selectedAscriptionAlias_sound (fun move => .inr move) (.single step)

theorem selectedAscriptionAlias_confluent {source first next : CutSource scope decls}
    (left : ContextSteps profile.selectedAscriptionAliasRules source first)
    (right : ContextSteps profile.selectedAscriptionAliasRules source next) :
    ReductionJoin (ContextStep profile.selectedAscriptionAliasRules) first next :=
  ContextSteps.confluent_of_rootPeaks profile.selectedAscriptionAlias_rootPeaks
    profile.selectedAscriptionAlias_stronglyNormalizing left right

theorem selectedAscriptionAlias_step_observe {first next : CutSource scope decls}
    (step : ContextStep profile.selectedAscriptionAliasRules first next) : observe host first = observe host next :=
  (step.toEquality profile.selectedAscriptionAlias_sound).observe_eq

theorem selectedAscriptionAlias_path_reading {first next : CutSource scope decls}
    (path : ContextSteps profile.selectedAscriptionAliasRules first next) (receiver : Conversions) :
    (compile host first).bind (ParameterSurface.infer receiver) =
      (compile host next).bind (ParameterSurface.infer receiver) := by
  rw [observe_compiled, observe_compiled]
  exact (path.toEquality profile.selectedAscriptionAlias_sound).observe_eq

/-- Restrict only the written type alias choices. All conversions
generated with unrestricted checked aliases are still retained. -/
theorem selectedAscriptionAlias_conversion_iff (tests : AscriptionGoalTests host) (first next : CutSource scope decls) :
    SourceConversion profile.selectedAscriptionAliasRules first next ↔
      SourceConversion (withAscriptionAliases profile.selectedAscriptionNameRules host writtenFormationRank) first next :=
  canonicalTypeAliases_conservative tests first next

end PrincipalSelectionProfile

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
