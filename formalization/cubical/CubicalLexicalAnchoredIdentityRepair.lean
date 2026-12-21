import CubicalLexicalJointNamePathReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames

open CutSource
open SimpleFunctions (ReductionJoin)
open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)

variable {parameters : Presheaf.{0}} (names : AnchoredNames parameters) (host : Host)
variable {context : Presheaf.{0}} {scope : Telescope context n} {decls : VariableDeclarations scope}

/-- A common written goal was lost by an actual checked identity
step. Recover that spelling and erase the name's cut spine. -/
inductive IdentityRecovery (names : AnchoredNames parameters) (host : Host)
    {context : Presheaf.{0}} {n : Nat} {scope : Telescope context n}
    {decls : VariableDeclarations scope} : CutSource scope decls → CutSource scope decls → Prop
  | repair {bare next : CutSource scope decls} (type : Expr .formation n scope.dimensionCount)
      (identity : IdentityAscriptionRoot (names.install host) (.ascribeBuilt type bare) bare)
      (anchored : names.EraseRoot host (.ascribeBuilt type bare) next) : IdentityRecovery names host bare next

theorem IdentityRecovery.decreases {names : AnchoredNames parameters} {host : Host}
    {bare next : CutSource scope decls} (move : IdentityRecovery names host bare next) :
    LexRankLt next bare := by
  cases move with
  | repair type _ anchor =>
    cases anchor with
    | erase spine nonempty _ =>
      rename_i label reading checked
      cases spine with
      | name => exact (Nat.lt_irrefl 1 nonempty).elim
      | @cut ctx child over previous =>
        have enough := reductionWeight_pos child
        have bound : (CutSource.ascribeBuilt (decls := ctx.targetDecls) type (.name label)).reductionWeight ≤
            (CutSource.cut ctx child).reductionWeight := by
          simp only [reductionWeight]
          omega
        rcases Nat.lt_or_eq_of_le bound with smaller | tied
        · exact .inl smaller
        · exact cutAboveAscribe ctx type child (.name label) tied

variable (catalogue : LostEndpointCatalogue) (profile : PrincipalSelectionProfile (names.install host))

theorem IdentityRecovery.expands {names : AnchoredNames parameters} {host : Host}
    {catalogue : LostEndpointCatalogue} {profile : PrincipalSelectionProfile (names.install host)}
    {bare next : CutSource scope decls} (move : IdentityRecovery names host bare next) :
    SourceConversion (names.jointRules host catalogue profile) bare next := by
  cases move with
  | repair type identity anchored =>
    have erases : profile.selectedAscriptionRules.moves (.ascribeBuilt type bare) bare :=
      profile.selectedAscription_moves_iff.mpr (.inr (.inl (.inl identity)))
    have back : SourceConversion (names.jointRules host catalogue profile) bare (.ascribeBuilt type bare) :=
      .single (.inr (.root (.inr (.inl erases))))
    exact back.trans (.single (.inl (.root (.inl anchored))))

/-- Both branches are found using the already installed selectors.
The candidate itself is only a written type expression. -/
def recoverIdentity (tests : names.ParameterTests) (bare : CutSource scope decls)
    (type : Expr .formation n scope.dimensionCount) :
    Option {next : CutSource scope decls // IdentityRecovery names host bare next} := do
  let found ← profile.selectedAscriptionSelector.next (.ascribeBuilt type bare)
  let anchor ← (names.selector host tests).next (.ascribeBuilt type bare)
  let identity := (LostEndpointProposal.selectedErasure profile found.property).2
  return ⟨anchor.val, .repair type identity anchor.property⟩

theorem recoverIdentity_exact (tests : names.ParameterTests)
    {bare next : CutSource scope decls} {type : Expr .formation n scope.dimensionCount}
    (identity : IdentityAscriptionRoot (names.install host) (.ascribeBuilt type bare) bare)
    (anchored : names.EraseRoot host (.ascribeBuilt type bare) next) :
    names.recoverIdentity host profile tests bare type = some ⟨next, .repair type identity anchored⟩ := by
  have selected : profile.selectedAscriptionRules.moves (.ascribeBuilt type bare) bare :=
    profile.selectedAscription_moves_iff.mpr (.inr (.inl (.inl identity)))
  cases erased : profile.selectedAscriptionSelector.next (.ascribeBuilt type bare) with
  | none => exact (profile.selectedAscriptionSelector.exhausted _ erased bare selected).elim
  | some found =>
    cases anchor : (names.selector host tests).next (.ascribeBuilt type bare) with
    | none => exact ((names.selector host tests).exhausted _ anchor next anchored).elim
    | some recovered =>
      have same := names.erase_root_target_unique recovered.property anchored
      simp [recoverIdentity, erased, anchor, same]

abbrev IdentityCatalogue :=
  ∀ {c : Presheaf.{0}} {k : Nat} {s : Telescope c k} {ds : VariableDeclarations s},
    CutSource s ds → List (Expr .formation k s.dimensionCount)

structure TypeNameSupport (names : AnchoredNames parameters) where
  labels : List Nat
  covers : ∀ label, (names.types label).isSome = true → label ∈ labels

def TypeNameSupport.identityOffers {names : AnchoredNames parameters} (support : TypeNameSupport names) :
    IdentityCatalogue :=
  fun _ => support.labels.map Expr.name

private def outerPull {c : Presheaf.{0}} {type : Small c} : Derivation c type → Prop
  | .pull _ _ => True
  | _ => False

private theorem spine_has_pull {host : Host} {label : Nat} {body : CutSource scope decls}
    (spine : names.Spine label body) (nonempty : 1 < body.reductionWeight)
    {reading : SurfaceReading scope} (checked : Derives (names.install host) body reading) :
    outerPull reading.formation := by
  cases spine with
  | name => exact (Nat.lt_irrefl 1 nonempty).elim
  | @cut ctx child over tail =>
    have computed := checked.accepts
    simp only [eliminate, Option.map_eq_some_iff] at computed
    obtain ⟨original, earlier, rfl⟩ := computed
    have form := (original.pull_reading ctx.target ctx.geometry.map)
    exact (congrArg (fun given : InferredMember ctx.new => outerPull given.formation) form).mpr True.intro

private theorem pulled_goal_has_name {host : Host} {type : Expr .formation n scope.dimensionCount}
    {result : Lexical.TypeReading context} (formed : Forms (names.install host) scope decls type result)
    (pull : outerPull result.expected.form) :
    ∃ label, type = .name label ∧ (names.types label).isSome = true := by
  cases formed with
  | typeName offered =>
    rename_i label result
    obtain ⟨declared, registered, _⟩ := Option.map_eq_some_iff.mp offered
    exact ⟨label, rfl, by simp [registered]⟩
  | pi => exact False.elim pull
  | sigma => exact False.elim pull
  | path => exact False.elim pull
  | decode => exact False.elim pull
  | glue => exact False.elim pull

/-- An identity ascription on a nonempty anchored spine can only
spell a pulled formation, hence uses an actual declared type name. -/
theorem TypeNameSupport.covers_identity_peak {names : AnchoredNames parameters} (support : TypeNameSupport names)
    {host : Host} {bare next : CutSource scope decls} {type : Expr .formation n scope.dimensionCount}
    (identity : IdentityAscriptionRoot (names.install host) (.ascribeBuilt type bare) bare)
    (anchored : names.EraseRoot host (.ascribeBuilt type bare) next) :
    type ∈ support.identityOffers bare := by
  cases anchored with
  | erase spine nonempty accepted =>
    cases identity with
    | erase formed checked registry =>
      rename_i selected
      have pulled := spine_has_pull names spine nonempty checked
      have actual : outerPull _ := (congrArg outerPull selected.formation).mp pulled
      obtain ⟨label, rfl, visible⟩ := pulled_goal_has_name names formed actual
      exact List.mem_map.mpr ⟨label, support.covers label visible, rfl⟩

variable (offers : IdentityCatalogue) (tests : names.ParameterTests)

def identityRules : RootRelation :=
  ⟨fun bare next => ∃ type ∈ offers bare, ∃ checked,
    names.recoverIdentity host profile tests bare type = some checked ∧ checked.val = next⟩

def identitySelector : RootSelector (names.identityRules host profile offers tests) where
  next bare := (offers bare).attach.findSome? fun offer =>
    (names.recoverIdentity host profile tests bare offer.val).attach.map fun checked =>
      ⟨checked.val.val, ⟨offer.val, offer.property, checked.val, checked.property, rfl⟩⟩
  exhausted bare missing next move := by
    obtain ⟨type, listed, checked, hit, _⟩ := move
    have absent := List.findSome?_eq_none_iff.mp missing ⟨type, listed⟩ (List.mem_attach _ _)
    rw [Option.attach_eq_some _ ⟨checked, hit⟩] at absent
    cases absent

def repairedRules : RootRelation :=
  ⟨fun left right => (names.jointRules host catalogue profile).moves left right ∨
    (names.identityRules host profile offers tests).moves left right⟩

theorem identityPeak_join {bare next : CutSource scope decls} {type : Expr .formation n scope.dimensionCount}
    (listed : type ∈ offers bare)
    (identity : IdentityAscriptionRoot (names.install host) (.ascribeBuilt type bare) bare)
    (anchored : names.EraseRoot host (.ascribeBuilt type bare) next) :
    ReductionJoin (ContextStep (names.repairedRules host catalogue profile offers tests)) bare next := by
  have moves : (names.identityRules host profile offers tests).moves bare next :=
    ⟨type, listed, ⟨next, .repair type identity anchored⟩,
      names.recoverIdentity_exact host profile tests identity anchored, rfl⟩
  exact ⟨next, .single (.root (.inr moves)), .refl _⟩

private theorem spine_blocks_selected {label : Nat} {source : CutSource scope decls}
    (spine : names.Spine label source) {next : CutSource scope decls}
    (competing : ContextStep profile.selectedAscriptionRules source next) : False := by
  induction spine with
  | name =>
    cases competing with
    | root root =>
      rcases profile.selectedAscription_moves_iff.mp root with selected | administrative
      · cases profile.selected_principal selected
      · rcases administrative with (identity | code) | exposure
        · cases identity
        · cases code
        · cases exposure
  | cut over tail ih =>
    rcases competing.cut_view with root | ⟨_, inside, _⟩
    · rcases profile.selectedAscription_moves_iff.mp root with selected | administrative
      · cases profile.selected_principal selected
      · rcases administrative with (identity | code) | exposure
        · cases identity
        · cases code
        · cases exposure
    · exact ih inside

/-- Every selected step competing with a root anchored erasure is
the identity step. A complete finite table of declared type names
supplies its missing annotation automatically. -/
theorem TypeNameSupport.joins_selected {names : AnchoredNames parameters} (support : TypeNameSupport names)
    {host : Host} {profile : PrincipalSelectionProfile (names.install host)}
    {source anchoredResult competingResult : CutSource scope decls} (tests : names.ParameterTests)
    (anchored : names.EraseRoot host source anchoredResult)
    (competing : ContextStep profile.selectedAscriptionRules source competingResult) :
    ReductionJoin (ContextStep (names.repairedRules host catalogue profile support.identityOffers tests))
      anchoredResult competingResult := by
  cases anchored with
  | erase spine nonempty checked =>
    cases competing with
    | root root =>
      obtain ⟨rfl, identity⟩ := LostEndpointProposal.selectedErasure profile root
      have earlier := EraseRoot.erase spine nonempty checked
      obtain ⟨common, left, right⟩ := names.identityPeak_join host catalogue profile support.identityOffers tests
        (support.covers_identity_peak identity earlier) identity earlier
      exact ⟨common, right, left⟩
    | ascribeBuilt _ inside => exact (spine_blocks_selected names host profile spine inside).elim

/-- Reconstruct a shared checked endpoint for the anchored branch
when the losing branch starts immediately below an erasable
ascription. The literal join uses canonical endpoint merges. -/
theorem anchored_lost_join (stable : CarrierConversions host.lexical.conversions)
    {bare first next : CutSource scope decls} {type : Expr .formation n scope.dimensionCount}
    (anchor : names.EraseRoot host (.ascribeBuilt type bare) first)
    (identity : IdentityAscriptionRoot (names.install host) (.ascribeBuilt type bare) bare)
    (lost : LostNamedEndpointRoot profile bare next)
    (mergeTests : AscriptionGoalTests (names.install host)) :
    ReductionJoin (ContextStep profile.withCanonicalEndpointMerges) first (.ascribeBuilt type next) := by
  have restored := identity.replayBody lost.sound
  obtain ⟨original⟩ := identity.exact
  have agrees : ContextualEquality (names.install host) bare first :=
    (ContextualEquality.principal original).symm.trans (names.eraseRules_sound stable anchor)
  obtain ⟨named, namedAt, same⟩ := agrees.transport original.targetAt
  cases anchor with
  | erase spine nonempty checked =>
    cases identity with
    | erase formed bodyAt conversion =>
      rename_i selected
      have pulled := spine_has_pull names spine nonempty bodyAt
      obtain ⟨label, rfl, _⟩ := pulled_goal_has_name names formed ((congrArg outerPull selected.formation).mp pulled)
      cases formed with
      | typeName assigned =>
        obtain ⟨common, left, right⟩ :=
          lost.join_same_checked_name (.typeName assigned) original.targetAt namedAt same mergeTests
        have drops : profile.selectedAscriptionRules.moves (.ascribeBuilt (.name label) next) next :=
          profile.selectedAscription_moves_iff.mpr (.inr (.inl (.inl restored)))
        exact ⟨common, left, .more (.root (.inl (.inl (.inl (.inl drops))))) right⟩

private theorem identityRules_checked {bare next : CutSource scope decls}
    (move : (names.identityRules host profile offers tests).moves bare next) :
    IdentityRecovery names host bare next := by
  obtain ⟨_, _, found, _, rfl⟩ := move
  exact found.property

theorem repairedConversion_iff (first next : CutSource scope decls) :
    SourceConversion (names.repairedRules host catalogue profile offers tests) first next ↔
    SourceConversion (names.jointRules host catalogue profile) first next := by
  constructor
  · apply SourceConversion.convert_via_roots
    intro _ _ _ _ _ _ move
    rcases move with existing | recovered
    · exact .single (.inl (.root existing))
    · exact (names.identityRules_checked host profile offers tests recovered).expands
  · exact SourceConversion.convert_via_roots (rule := names.jointRules host catalogue profile)
      (targetRule := names.repairedRules host catalogue profile offers tests)
      fun step => .single (.inl (.root (.inl step)))

private theorem jointWeakRank {first next : CutSource scope decls}
    (step : ContextStep (names.jointRules host catalogue profile) first next) :
    LexRankLt next first ∨ next.lexRank = first.lexRank := by
  rcases ContextStep.splitRootUnion (left := names.eraseRules host)
    (right := catalogue.contextualRules profile) step with anchored | previous
  · exact .inl (.inl (anchored.decreases (names.eraseRules_decrease host)))
  · exact profile.lostNamedEndpoints_weakRank (catalogue.contextual_mapped profile previous)

theorem repairedStrongNormalization :
    WellFounded (fun next first : CutSource scope decls =>
      ContextStep (names.repairedRules host catalogue profile offers tests) first next) := by
  let rank := Prod.lex Nat.lt_wfRel Nat.lt_wfRel
  let previous : WellFoundedRelation (CutSource scope decls) :=
    ⟨fun next first => ContextStep (names.jointRules host catalogue profile) first next,
      names.jointStrongNormalization host catalogue profile⟩
  refine Subrelation.wf ?_ (InvImage.wf (fun term => (term.lexRank, term)) (Prod.lex rank previous).wf)
  intro next first move
  rcases ContextStep.splitRootUnion (left := names.jointRules host catalogue profile)
    (right := names.identityRules host profile offers tests) move with earlier | recovered
  · rcases names.jointWeakRank host catalogue profile earlier with decrease | same
    · exact .left _ _ decrease.toProdLex
    · change Prod.Lex rank.rel previous.rel (next.lexRank, next) (first.lexRank, first)
      rw [same]
      exact .right _ earlier
  · exact .left _ _ (recovered.decreasesLex (fun step =>
      (names.identityRules_checked host profile offers tests step).decreases)).toProdLex

def repairedSelector : RootSelector (names.repairedRules host catalogue profile offers tests) where
  next source :=
    (((names.jointSelector host catalogue profile tests).next source).map
      (fun step => ⟨step.val, .inl step.property⟩)).orElse fun _ =>
      ((names.identitySelector host profile offers tests).next source).map
        (fun step => ⟨step.val, .inr step.property⟩)
  exhausted first missing next move := by
    cases found : (names.jointSelector host catalogue profile tests).next first with
    | some hit => simp [found] at missing
    | none =>
      have later : (names.identitySelector host profile offers tests).next first = none := by simpa [found] using missing
      exact move.elim ((names.jointSelector host catalogue profile tests).exhausted first found next)
        ((names.identitySelector host profile offers tests).exhausted first later next)

def repairedNormalize (source : CutSource scope decls) :
    FinishedReduction (names.repairedRules host catalogue profile offers tests) source :=
  (names.repairedStrongNormalization (scope := scope) (decls := decls) host catalogue profile offers tests).fix
    (C := fun term => FinishedReduction (names.repairedRules host catalogue profile offers tests) term)
    (fun term descend =>
      let selector := names.repairedSelector host catalogue profile offers tests
      match found : selector.locate term with
      | none => ⟨term, .refl _, (selector.locate_none_iff term).mp found⟩
      | some step =>
        let rest := descend step.val step.property
        ⟨rest.normal, .more step.property rest.path, rest.terminal⟩) source

theorem repairedNormalize_observe (stable : CarrierConversions host.lexical.conversions) (source : CutSource scope decls) :
    observe (names.install host) (names.repairedNormalize host catalogue profile offers tests source).normal =
      observe (names.install host) source := by
  let normalized := names.repairedNormalize host catalogue profile offers tests source
  have converted : SourceConversion (names.repairedRules host catalogue profile offers tests)
      source normalized.normal :=
    normalized.path.lift id (fun step => .single (.inl step))
  have earlier := (names.repairedConversion_iff host catalogue profile offers tests source normalized.normal).mp converted
  exact (earlier.toEquality (names.jointSound host catalogue profile stable)).observe_eq.symm

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames
