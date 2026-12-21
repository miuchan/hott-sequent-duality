import CubicalLexicalDirectSelectedPrincipal
import CubicalLexicalDirectKanSelectionConservativity

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

private abbrev RootInclusion (prior next : RootRelation) :=
  ∀ {c n} {s : Telescope c n} {ds : VariableDeclarations s} {a b : CutSource s ds},
    prior.moves a b → next.moves a b

theorem expand_by_root {base : RootRelation} {first next : CutSource scope decls}
    (move : base.moves first next) : SourceConversion (withScriptChanges base) first next :=
  .single (.inl (.root (.inl move)))

private theorem widen_conversion {base nextBase : RootRelation} (keep : RootInclusion base nextBase)
    {first next : CutSource scope decls} (path : SourceConversion (withScriptChanges base) first next) :
    SourceConversion (withScriptChanges nextBase) first next := by
  have liftStep {a b : CutSource scope decls} (step : ContextStep (withScriptChanges base) a b) :
      ContextStep (withScriptChanges nextBase) a b :=
    step.weakenRoots (firstRule := withScriptChanges base) (nextRule := withScriptChanges nextBase)
      (fun root => root.imp keep id)
  exact path.lift id (fun step => .single (step.imp liftStep liftStep))

private theorem join_conversion {base : RootRelation} {first next : CutSource scope decls}
    (join : ReductionJoin (ContextStep base) first next) :
    SourceConversion (withScriptChanges base) first next := by
  obtain ⟨middle, fromFirst, fromNext⟩ := join
  have liftSteps {a b : CutSource scope decls} (path : ContextSteps base a b) :
      SourceConversion (withScriptChanges base) a b :=
    path.lift id (fun step => .single (.inl
      (step.weakenRoots (nextRule := withScriptChanges base) Or.inl)))
  exact (liftSteps fromFirst).trans (liftSteps fromNext).reverse

private theorem join_same_body {base : RootRelation} (aliases : IncludesWrittenAscriptionAliases base host)
    {source body : CutSource scope decls} {first next : Expr .formation count scope.dimensionCount}
    (left : PrincipalRoot host source (.ascribeBuilt first body))
    (right : PrincipalRoot host source (.ascribeBuilt next body)) :
    ReductionJoin (ContextStep base) (.ascribeBuilt first body) (.ascribeBuilt next body) := by
  obtain ⟨leftRead⟩ := left.exact
  obtain ⟨rightRead⟩ := right.exact
  let common := leftRead.joinReadings rightRead
  have joins := accepted_ascriptions_join base writtenFormationRank common.sourceAt common.targetAt common.reads
    writtenFormationRank_inj
  exact joins.map id (fun move =>
    move.weakenRoots (firstRule := withAscriptionAliases base host writtenFormationRank)
      (nextRule := base) (fun edge => edge.elim id aliases))

private def projectionOrUnglue (source : CutSource scope decls) : Prop :=
  match source with
  | .first _ | .second _ | .unglue _ => True
  | _ => False

private theorem join_projection_or_unglue {base : RootRelation}
    (aliases : IncludesWrittenAscriptionAliases base host) (identity : IncludesIdentityAscription base host)
    {source first next : CutSource scope decls} (shape : projectionOrUnglue source)
    (left : PrincipalRoot host source first) (right : PrincipalRoot host source next) :
    ReductionJoin (ContextStep base) first next := by
  cases left with
  | first pair code =>
    cases right with
    | first nextPair nextCode =>
      exact join_same_body aliases (.first pair code) (.first nextPair nextCode)
  | second pair code =>
    cases right with
    | second nextPair nextCode =>
      exact join_same_body aliases (.second pair code) (.second nextPair nextCode)
  | unglue boundary code baseAt partAt =>
    cases right with
    | unglue nextBoundary nextCode nextBase nextPart =>
      exact join_same_body aliases (.unglue boundary code baseAt partAt)
        (.unglue nextBoundary nextCode nextBase nextPart)
    | unglueIdentity _ exactBase _ query =>
      exact ⟨_, .single (.root (identity (.erase code exactBase query))), .refl _⟩
  | unglueIdentity _ exactBase _ query =>
    cases right with
    | unglue _ code _ _ =>
      exact ⟨_, .refl _, .single (.root (identity (.erase code exactBase query)))⟩
    | unglueIdentity => exact ReductionJoin.refl _ _
  | _ => cases shape

namespace PrincipalSelectionProfile

variable (profile : PrincipalSelectionProfile host) (extra : RootRelation)

def admittedWith : RootRelation :=
  ⟨fun first next => profile.root.moves first next ∨ extra.moves first next⟩

/-- Local certificates for retaining all admitted principal
equations, including the actual residuals of omitted alternatives. -/
structure RecoveryConditions : Prop where
  sound : RootSound extra host
  aliases : IncludesWrittenAscriptionAliases extra host
  identity : IncludesIdentityAscription extra host
  endpoints : DeclaredEndpointSynchronization (profile.selectedWith extra) host
  walls : profile.kan.Synchronized (profile.selectedWith extra)

private theorem recover_projection_or_unglue (policy : profile.RecoveryConditions extra)
    {source next : CutSource scope decls} (admitted : profile.root.moves source next)
    (shape : projectionOrUnglue source) :
    SourceConversion (withScriptChanges (profile.selectedWith extra)) source next := by
  obtain ⟨choice, computed⟩ := Option.isSome_iff_exists.mp (profile.next_present admitted)
  have selected : profile.selectedMoves source choice.val := congrArg (Option.map Subtype.val) computed
  have joins := join_projection_or_unglue (base := profile.selectedWith extra)
    (fun step => Or.inr (policy.aliases step)) (fun step => Or.inr (policy.identity step))
    shape choice.property.1 admitted.1
  exact (expand_by_root (Or.inl selected)).trans (join_conversion joins)

private theorem recover_beta {source next : CutSource scope decls}
    (step : (writtenBetaRules host).moves source next) :
    SourceConversion (withScriptChanges (profile.selectedWith extra)) source next :=
  widen_conversion (base := withSelectedBeta host (profile.selectedWith extra))
    (fun move => move.elim id (fun beta => Or.inl (profile.includesBeta beta)))
    (expandWrittenBeta (profile.selectedWith extra) step)

/-- Expand any labelled principal root returned by the original
admission rules into actual steps of the retained system. -/
theorem expand_admitted (policy : profile.RecoveryConditions extra)
    {source next : CutSource scope decls} (admitted : profile.root.moves source next) :
    SourceConversion (withScriptChanges (profile.selectedWith extra)) source next := by
  have principal := admitted.1
  cases principal with
  | lambda _ _ _ _ | path _ _ | declaredPath _ _ _ _ _ _ =>
    exact profile.recover_beta extra ⟨admitted.1, True.intro, True.intro⟩
  | first _ _ | second _ _ | unglue _ _ _ _ | unglueIdentity _ _ _ _ =>
    exact profile.recover_projection_or_unglue extra policy admitted True.intro
  | endpoint _ _ _ _ _ _ _ _ _ =>
    exact expand_declaredEndpoint (base := profile.selectedWith extra)
      (fun move => Or.inl (profile.includesBeta move)) policy.endpoints (declaredEndpointRules_of_principal admitted.1)
  | kanFull =>
    have listed := admitted.2
    simp only [PrincipalSelectionProfile.admits] at listed
    have expands := profile.kan.expand_listed_move (base := profile.selectedWith extra)
      (fun step => step.elim profile.selected_sound policy.sound)
      (fun step => Or.inr (policy.aliases step)) policy.walls listed
    exact widen_conversion (base := profile.kan.selectedKanWith (profile.selectedWith extra))
      (fun move => move.elim id (fun selected => Or.inl (profile.includesKan selected))) expands

/-- The selector and the whole admitted catalogue generate exactly
the same conversion modulo scripts under the explicit local joins. -/
theorem admitted_conversion_iff_selected (policy : profile.RecoveryConditions extra)
    (first next : ScriptClass scope decls) :
    ScriptClassConversion (profile.admittedWith extra) first next ↔
      ScriptClassConversion (profile.selectedWith extra) first next := by
  apply scriptClassConversion_iff_of_root_expansions
    (old := profile.selectedWith extra) (extended := profile.admittedWith extra)
  · intro _ _ _ _ _ _ move
    rcases move with selected | retained
    · obtain ⟨actual, _, rfl⟩ := Option.map_eq_some_iff.mp selected
      exact Or.inl actual.property
    · exact Or.inr retained
  · intro _ _ _ _ _ _ move
    exact move.elim (profile.expand_admitted extra policy) (fun retained => expand_by_root (Or.inr retained))

/-- The previously checked repairs supply aliasing, identity deletion
and endpoint synchronization without adding unselected principal roots. -/
def selectorRepairRules (host : Host) : RootRelation :=
  withAscriptionAliases (withIdentityAscriptions ⟨EndpointRepairRoot host⟩ host) host writtenFormationRank

theorem selectorRepairRules_sound (host : Host) : RootSound (selectorRepairRules host) host :=
  withAscriptionAliases_sound writtenFormationRank
    (withIdentityAscriptions_sound (fun repair => (repair : EndpointRepairRoot host _ _).toEquality))

theorem recoveryWithCheckedRepairs
    (walls : profile.kan.Synchronized (profile.selectedWith (selectorRepairRules host))) :
    profile.RecoveryConditions (selectorRepairRules host) where
  sound := selectorRepairRules_sound host
  aliases := fun move => .inr move
  identity := fun move => .inl (.inr move)
  endpoints := DeclaredEndpointSynchronization.of_repair
    (base := profile.selectedWith (selectorRepairRules host)) (host := host)
    (fun repair => Or.inr (Or.inl (Or.inl repair)))
  walls := walls

theorem admitted_conversion_iff_with_checked_repairs
    (walls : profile.kan.Synchronized (profile.selectedWith (selectorRepairRules host)))
    (first next : ScriptClass scope decls) :
    ScriptClassConversion (profile.admittedWith (selectorRepairRules host)) first next ↔
      ScriptClassConversion (profile.selectedWith (selectorRepairRules host)) first next :=
  profile.admitted_conversion_iff_selected _ (profile.recoveryWithCheckedRepairs walls) first next

theorem selectedWithCheckedRepairs_stronglyNormalizing :
    WellFounded (fun next first : CutSource scope decls =>
      ContextStep (profile.selectedWith (selectorRepairRules host)) first next) := by
  have embeds : RootInclusion (profile.selectedWith (selectorRepairRules host)) (withOrdinaryRootJoins host writtenFormationRank) := by
    intro _ _ _ _ _ _ move
    rcases move with selected | ((repair | erase) | alias)
    · exact .inl (.inl (.inl (.inl (profile.selected_principal selected))))
    · exact .inl (.inl (.inr repair))
    · exact .inl (.inr erase)
    · exact .inr alias
  exact Subrelation.wf (fun move => move.weakenRoots (nextRule := withOrdinaryRootJoins host writtenFormationRank) embeds)
    (withOrdinaryRootJoins_stronglyNormalizing host writtenFormationRank)

end PrincipalSelectionProfile

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
