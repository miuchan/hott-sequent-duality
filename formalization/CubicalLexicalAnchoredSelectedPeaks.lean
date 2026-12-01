import CubicalLexicalAnchoredCombinedMerges

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames

open CutSource
open Lexical (SubstitutionContext)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {parameters : Presheaf.{0}} (names : AnchoredNames parameters) (host : Host)
variable (catalogue : LostEndpointCatalogue) (profile : PrincipalSelectionProfile (names.install host))
variable (offers : IdentityCatalogue) (tests : names.ParameterTests)
variable (endpoints : EndpointMergeCatalogue (names.repairedRules host catalogue profile offers tests) (names.install host))
variable (spines : SpineMergeCatalogue (names.repairedRules host catalogue profile offers tests))
variable {context : Presheaf.{0}} {scope : Telescope context n} {decls : VariableDeclarations scope}

inductive RepairShell :
    {c : Presheaf.{0}} → {k : Nat} → {s : Telescope c k} → {ds : VariableDeclarations s} → CutSource s ds → Prop
  | written {c : Presheaf.{0}} {k : Nat} {s : Telescope c k} {ds : VariableDeclarations s}
      (type : Expr .formation k s.dimensionCount) (body : CutSource s ds) : RepairShell (.ascribeBuilt type body)
  | cut (ctx : SubstitutionContext) (body : CutSource ctx.source ctx.sourceDecls) : RepairShell (.cut ctx body)

theorem combinedRootSound (stable : CarrierConversions host.lexical.conversions) :
    RootSound (names.combinedRules host catalogue profile offers tests endpoints spines) (names.install host) := by
  intro _ _ _ _ source target step
  have witnessed : SourceConversion (names.combinedRules host catalogue profile offers tests endpoints spines) source target :=
    .single (.inl (.root step))
  have earlier := (names.combinedConversion_iff host catalogue profile offers tests endpoints spines source target).mp witnessed
  exact earlier.toEquality (names.jointSound host catalogue profile stable)

theorem combinedRoot_view {source target : CutSource scope decls}
    (move : (names.combinedRules host catalogue profile offers tests endpoints spines).moves source target) :
    profile.selectedMoves source target ∨ (ascriptionComputationRules (names.install host)).moves source target ∨
      RepairShell source := by
  rcases move with ((anchored | computation | recovered) | identity) | (endpoint | spine)
  · cases anchored
    exact .inr (.inr (.written _ _))
  · rcases profile.selectedAscription_moves_iff.mp computation with principal | ascription
    · exact .inl principal
    · exact .inr (.inl ascription)
  · cases catalogue.recovered_sound profile recovered
    exact .inr (.inr (.cut _ _))
  · obtain ⟨_, _, ⟨_, accepted⟩, _, rfl⟩ := identity
    cases accepted with
    | repair _ _ anchored =>
      cases anchored with
      | erase chain nonempty _ =>
        cases chain with
        | name => exact (Nat.lt_irrefl 1 nonempty).elim
        | cut _ _ => exact .inr (.inr (.cut _ _))
  · cases endpoints.merge_checked endpoint <;> exact .inr (.inr (.written _ _))
  · cases spines.checked spine
    exact .inr (.inr (.written _ _))

private theorem combined_excludes_intro :
    ExcludesPrincipalIntro (names.combinedRules host catalogue profile offers tests endpoints spines) := by
  intro _ _ _ _ _ _ step introShell
  rcases names.combinedRoot_view host catalogue profile offers tests endpoints spines step with principal | ascription | shell
  · cases profile.selected_principal principal <;> exact introShell
  · rcases ascription with (ordinary | code) | exposure
    · cases ordinary; exact introShell
    · cases code; exact introShell
    · cases exposure; exact introShell
  · cases shell <;> exact introShell

private theorem combined_selected_root_unique
    {source first next : CutSource scope decls}
    (chosen : profile.selectedMoves source first)
    (move : (names.combinedRules host catalogue profile offers tests endpoints spines).moves source next) :
    first = next := by
  rcases names.combinedRoot_view host catalogue profile offers tests endpoints spines move with principal | ascription | shell
  · exact Option.some.inj (chosen.symm.trans principal)
  · rcases ascription with (ordinary | code) | exposure
    · cases ordinary; cases profile.selected_principal chosen
    · cases code; cases profile.selected_principal chosen
    · cases exposure; cases profile.selected_principal chosen
  · cases shell <;> cases profile.selected_principal chosen

/-- All selected principal steps replay in the combined contextual
calculus, including changes inside dependent Kan walls. -/
theorem combinedSelectedRootPeak (stable : CarrierConversions host.lexical.conversions)
    {source first next : CutSource scope decls} (root : profile.selectedMoves source first)
    (competing : ContextStep (names.combinedRules host catalogue profile offers tests endpoints spines) source next) :
    ReductionJoin (ContextStep (names.combinedRules host catalogue profile offers tests endpoints spines)) first next :=
  profile.selected_rootPeak_with (rule := names.combinedRules host catalogue profile offers tests endpoints spines)
    (fun move => .inl (.inl (.inr (.inl (profile.selectedAscription_moves_iff.mpr (.inl move))))))
    (names.combinedRootSound host catalogue profile offers tests endpoints spines stable)
    (names.combined_excludes_intro host catalogue profile offers tests endpoints spines)
    (fun choice other => names.combined_selected_root_unique host catalogue profile offers tests endpoints spines choice other)
    root competing

private theorem includes_ascription :
    ∀ {c : Presheaf.{0}} {k : Nat} {s : Telescope c k} {ds : VariableDeclarations s} {source target : CutSource s ds},
      (ascriptionComputationRules (names.install host)).moves source target →
      (names.combinedRules host catalogue profile offers tests endpoints spines).moves source target :=
  fun move => .inl (.inl (.inr (.inl (profile.selectedAscription_moves_iff.mpr (.inr move)))))

private theorem combined_code_root {code : Expr .code n scope.dimensionCount} {body next : CutSource scope decls}
    (step : (names.combinedRules host catalogue profile offers tests endpoints spines).moves (.ascribeBuiltCode code body) next) :
    (ascriptionComputationRules (names.install host)).moves (.ascribeBuiltCode code body) next := by
  rcases names.combinedRoot_view host catalogue profile offers tests endpoints spines step with principal | ascription | shell
  · cases profile.selected_principal principal
  · exact ascription
  · cases shell

/-- Code erasure and code exposure join every competing actual
combined step. No added repair can rewrite the code-ascription root. -/
theorem combinedCodeRootPeak (stable : CarrierConversions host.lexical.conversions)
    {code : Expr .code n scope.dimensionCount} {body first next : CutSource scope decls}
    (root : IdentityCodeAscriptionRoot (names.install host) (.ascribeBuiltCode code body) first ∨
      CodeAscriptionExposureRoot (names.install host) (.ascribeBuiltCode code body) first)
    (competing : ContextStep (names.combinedRules host catalogue profile offers tests endpoints spines)
      (.ascribeBuiltCode code body) next) :
    ReductionJoin (ContextStep (names.combinedRules host catalogue profile offers tests endpoints spines)) first next :=
  ascriptionComputation_rootPeak_with
    (names.includes_ascription host catalogue profile offers tests endpoints spines)
    (names.combinedRootSound host catalogue profile offers tests endpoints spines stable)
    (root.elim (fun identity => .inl (.inr identity)) Or.inr)
    (fun step => names.combined_code_root host catalogue profile offers tests endpoints spines step) competing

/-- The ordinary identity query continues to agree after any proper
computation inside the checked annotated operand. -/
theorem combinedIdentityProperPeak (stable : CarrierConversions host.lexical.conversions)
    {written : Expr .formation n scope.dimensionCount} {body moved : CutSource scope decls}
    (identity : IdentityAscriptionRoot (names.install host) (.ascribeBuilt written body) body)
    (inner : ContextSteps (names.combinedRules host catalogue profile offers tests endpoints spines) body moved) :
    ReductionJoin (ContextStep (names.combinedRules host catalogue profile offers tests endpoints spines))
      body (.ascribeBuilt written moved) :=
  identity.child_join (names.combinedRootSound host catalogue profile offers tests endpoints spines stable)
    (fun step => names.includes_ascription host catalogue profile offers tests endpoints spines (.inl (.inl step))) inner

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open Lexical (SubstitutionContext)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context n} {decls : VariableDeclarations scope}
variable {host : Host}

private theorem selectedAlias_noCut (profile : PrincipalSelectionProfile host)
    {ctx : SubstitutionContext} {body : CutSource ctx.source ctx.sourceDecls} {target : CutSource ctx.target ctx.targetDecls}
    (step : profile.selectedAscriptionAliasRules.moves (.cut ctx body) target) : False := by
  rcases step with (computed | name) | typeAlias
  · rcases profile.selectedAscription_moves_iff.mp computed with principal | rest
    · cases profile.selected_principal principal
    · rcases rest with (ordinary | code) | exposure
      · cases ordinary
      · cases code
      · cases exposure
  · cases name
  · cases typeAlias

private theorem selectedAlias_cutPath (profile : PrincipalSelectionProfile host)
    {ctx : SubstitutionContext} {first next : CutSource ctx.target ctx.targetDecls}
    (path : ContextSteps profile.selectedAscriptionAliasRules first next) :
    ∀ {body}, first = .cut ctx body →
      ∃ changed, next = .cut ctx changed ∧ ContextSteps profile.selectedAscriptionAliasRules body changed := by
  induction path with
  | refl _ =>
    intro body same
    exact ⟨body, same, .refl _⟩
  | more step _ retained =>
    intro body same
    rw [same] at step
    rcases step.cut_view with root | ⟨nextBody, inside, exactCut⟩
    · exact (selectedAlias_noCut profile root).elim
    · obtain ⟨changed, target, after⟩ := retained exactCut
      exact ⟨changed, target, .more inside after⟩

private theorem selectedAlias_scriptConversion (profile : PrincipalSelectionProfile host)
    {first next : CutSource scope decls} (path : ContextSteps profile.selectedAscriptionAliasRules first next) :
    ScriptClassConversion profile.withOuterEndpointRepairs (scriptClass first) (scriptClass next) :=
  path.lift scriptClass (fun step => .single (.inl
    ⟨_, _, step.weakenRoots (nextRule := profile.withOuterEndpointRepairs) Or.inl, rfl, rfl⟩))

/-- Replay the actual recovered endpoint after any selected compatible
path under the same cut. When the line stays bare the result is a
recovered root at the new term. If a direct ascription is exposed, its
actual recheck reconstructs a declared Path and uses the original
outer repair. The selected endpoint may itself retain its ascription. -/
theorem LostNamedEndpointRoot.replay_after_selected {profile : PrincipalSelectionProfile host}
    {source endpoint next : CutSource scope decls}
    (recovered : LostNamedEndpointRoot profile source endpoint)
    (chosen : ContextSteps profile.selectedAscriptionAliasRules source next) :
    LostNamedEndpointRoot profile next endpoint ∨ ContextSteps profile.withOuterEndpointRepairs next endpoint := by
  cases recovered with
  | @replay c count site ds beta endpoint goal entry line path lost covered =>
    let ctx := SubstitutionContext.singleDimension ds entry.endpoint.fork.position
    obtain ⟨changed, exactCut, childPath⟩ := selectedAlias_cutPath profile (ctx := ctx) chosen rfl
    have reaches : ContextSteps profile.selectedAscriptionAliasRules entry.endpoint.fromBeta (.cut ctx changed) :=
      exactCut ▸ path.trans chosen
    by_cases ascribed : ∃ written body, changed = .ascribeBuilt written body
    · obtain ⟨written, body, rfl⟩ := ascribed
      obtain ⟨_, returned, operands⟩ := selectedAlias_cutPath profile (ctx := ctx) reaches entry.endpoint.fork.betaShape
      have selectedLine := (CutSource.cut.inj returned).symm ▸ operands.toEquality profile.selectedAscriptionAlias_sound
      obtain ⟨fork⟩ := entry.endpoint.fork.replay_beta_line selectedLine
      let anchor : EndpointSpelling host (.cut ctx (.ascribeBuilt written body)) goal :=
        ⟨entry.written, ⟨entry.endpoint.label, _, fork, .refl _⟩, entry.annotation⟩
      have conversion := selectedAlias_scriptConversion profile reaches
      have scripts := Quotient.sound (s := scriptSetoid site ds) entry.endpoint.scripts
      change scriptClass entry.endpoint.fromBeta = scriptClass beta at scripts
      have transferred := covered.transfer profile anchor (scripts ▸ conversion)
      exact .inr (exactCut.symm ▸ transferred.reaches_from_beta profile)
    · have remains : ∀ written body, changed ≠ .ascribeBuilt written body := fun written body equal =>
        ascribed ⟨written, body, equal⟩
      exact .inl (exactCut.symm ▸ .replay entry changed reaches remains covered)

/-- The repaired original relation supplies the same directed target
after completing the competing selected branch. -/
theorem LostNamedEndpointRoot.join_selected {profile : PrincipalSelectionProfile host}
    {source endpoint next : CutSource scope decls}
    (recovered : LostNamedEndpointRoot profile source endpoint)
    (chosen : ContextSteps profile.selectedAscriptionAliasRules source next) :
    ReductionJoin (ContextStep profile.withLostNamedEndpoints) endpoint next := by
  rcases recovered.replay_after_selected chosen with root | original
  · exact ⟨_, .refl _, .single (.root (.inr root))⟩
  · exact ⟨_, .refl _, original.lift id
      (fun step => .single (step.weakenRoots (nextRule := profile.withLostNamedEndpoints) Or.inl))⟩

private theorem covered_below_cut
    {ctx : SubstitutionContext} {beta target : CutSource ctx.target ctx.targetDecls}
    {goal : ExpectedType ctx.new} (covered : CoveredNamedEndpoint host beta goal target)
    (body : CutSource ctx.source ctx.sourceDecls) : LexRankLt target (.cut ctx body) := by
  have present := reductionWeight_pos body
  cases covered with
  | original entry =>
    have sizes : entry.term.reductionWeight ≤ (CutSource.cut ctx body).reductionWeight := by
      change 2 ≤ body.reductionWeight + 1
      omega
    rcases Nat.lt_or_eq_of_le sizes with smaller | tied
    · exact .inl smaller
    · exact cutAboveAscribe ctx entry.written body (.name entry.endpoint.label) tied
  | canonical entry least =>
    have sizes : (entry.canonicalTerm least).reductionWeight ≤ (CutSource.cut ctx body).reductionWeight := by
      change 2 ≤ body.reductionWeight + 1
      omega
    rcases Nat.lt_or_eq_of_le sizes with smaller | tied
    · exact .inl smaller
    · exact cutAboveAscribe ctx least.selected.1 body (.name entry.endpoint.label) tied
  | bare =>
    apply Or.inl
    change 1 < body.reductionWeight + 1
    omega

/-- Remember an actual catalogue recovery while its beta cut takes
additional selected steps. The later root still has the original
written equality witnessed by the two old branches. -/
inductive FollowRecoveredRoot (catalogue : LostEndpointCatalogue) {host : Host}
    (profile : PrincipalSelectionProfile host) :
    {c : Presheaf.{0}} → {k : Nat} → {s : Telescope c k} → {ds : VariableDeclarations s} →
      CutSource s ds → CutSource s ds → Prop
  | follow {c : Presheaf.{0}} {k : Nat} {s : Telescope c k} {ds : VariableDeclarations s}
      {original result changed : CutSource s ds}
      (recovery : (catalogue.recoveredRules profile).moves original result)
      (later : ContextSteps profile.selectedAscriptionRules original changed) :
      FollowRecoveredRoot catalogue profile changed result

namespace FollowRecoveredRoot

variable {catalogue : LostEndpointCatalogue} {profile : PrincipalSelectionProfile host}
variable {first next : CutSource scope decls}

theorem expands (step : FollowRecoveredRoot catalogue profile first next) :
    SourceConversion (catalogue.contextualRules profile) first next := by
  cases step with
  | follow recovery later =>
    have earlier : SourceConversion (catalogue.contextualRules profile) _ _ :=
      later.lift id (fun move => .single (.inl (move.weakenRoots (nextRule := catalogue.contextualRules profile) Or.inl)))
    exact earlier.reverse.trans (.single (.inl (.root (.inr recovery))))

theorem cutShell (step : FollowRecoveredRoot catalogue profile first next) : AnchoredNames.RepairShell first := by
  cases step with
  | follow processed later =>
    have selected : ContextSteps profile.selectedAscriptionAliasRules _ _ :=
      later.lift id (fun move => .single (move.weakenRoots (nextRule := profile.selectedAscriptionAliasRules)
        (fun root => .inl (.inl root))))
    cases catalogue.recovered_sound profile processed with
    | @replay c count site ds _ _ _ entry _ _ _ covered =>
      obtain ⟨line, exactCut, _⟩ := selectedAlias_cutPath profile
        (ctx := SubstitutionContext.singleDimension ds entry.endpoint.fork.position) selected rfl
      exact (congrArg AnchoredNames.RepairShell exactCut).mpr (.cut _ line)

theorem decreases (step : FollowRecoveredRoot catalogue profile first next) : LexRankLt next first := by
  cases step with
  | follow processed later =>
    have selected : ContextSteps profile.selectedAscriptionAliasRules _ _ :=
      later.lift id (fun move => .single (move.weakenRoots (nextRule := profile.selectedAscriptionAliasRules)
        (fun root => .inl (.inl root))))
    cases catalogue.recovered_sound profile processed with
    | @replay c count site ds _ _ _ entry _ _ _ covered =>
      obtain ⟨newLine, exactCut, _⟩ := selectedAlias_cutPath profile
        (ctx := SubstitutionContext.singleDimension ds entry.endpoint.fork.position) selected rfl
      exact (congrArg (LexRankLt _) exactCut).mpr (covered_below_cut covered newLine)

end FollowRecoveredRoot

/-- Run the existing finite recovery selector on the original cut
and selected normalization on the competing branch. The returned
dependent record is already indexed at the computed new source. -/
def recordSelectedRecovery (catalogue : LostEndpointCatalogue) (profile : PrincipalSelectionProfile host)
    (source : CutSource scope decls) :
    Option ((current : CutSource scope decls) ×
      {target : CutSource scope decls // FollowRecoveredRoot catalogue profile current target}) :=
  ((catalogue.recoveredSelector profile).next source).map fun first =>
    let later := profile.normalizeSelectedAscription source
    ⟨later.normal, ⟨first.val, .follow first.property later.path⟩⟩

theorem recordSelectedRecovery_absent (catalogue : LostEndpointCatalogue) (profile : PrincipalSelectionProfile host)
    (source : CutSource scope decls) :
    recordSelectedRecovery catalogue profile source = none ↔
      ∀ target, ¬ (catalogue.recoveredRules profile).moves source target := by
  rw [recordSelectedRecovery, Option.map_eq_none_iff]
  constructor
  · intro missing target
    exact (catalogue.recoveredSelector profile).exhausted source missing target
  · intro noneFound
    cases found : (catalogue.recoveredSelector profile).next source with
    | none => rfl
    | some actual => exact (noneFound actual.val actual.property).elim

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames

open CutSource
open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context n} {decls : VariableDeclarations scope}
variable {host : Host} {catalogue : LostEndpointCatalogue} {profile : PrincipalSelectionProfile host}

/-- Offer finitely many previously checked recoveries at their actual
new sources, including outputs of `recordSelectedRecovery`. -/
abbrev RecoveryContinuationCatalogue (catalogue : LostEndpointCatalogue) {host : Host}
    (profile : PrincipalSelectionProfile host) :=
  ∀ {c : Presheaf.{0}} {k : Nat} {s : Telescope c k} {ds : VariableDeclarations s}
    (source : CutSource s ds), List {target : CutSource s ds // FollowRecoveredRoot catalogue profile source target}

namespace RecoveryContinuationCatalogue

variable (table : RecoveryContinuationCatalogue catalogue profile)

def rules : RootRelation :=
  ⟨fun first next => ∃ row ∈ table first, row.val = next⟩

theorem checked {first next : CutSource scope decls} (move : table.rules.moves first next) :
    FollowRecoveredRoot catalogue profile first next := by
  obtain ⟨row, _, rfl⟩ := move
  exact row.property

def selector : RootSelector table.rules where
  next source := (table source).attach.head?.map fun row =>
    ⟨row.val.val, ⟨row.val, row.property, rfl⟩⟩
  exhausted source missing _ move := by
    obtain ⟨row, listed, _⟩ := move
    have absent : (table source).attach = [] :=
      List.head?_eq_none_iff.mp (Option.map_eq_none_iff.mp missing)
    have contained := List.mem_attach (table source) ⟨row, listed⟩
    rw [absent] at contained
    exact List.not_mem_nil contained

theorem contextual_rank {first next : CutSource scope decls} (step : ContextStep table.rules first next) :
    LexRankLt next first :=
  step.decreasesLex (fun edge => (table.checked edge).decreases)

end RecoveryContinuationCatalogue

section Combined

variable {parameters : Presheaf.{0}} (names : AnchoredNames parameters) (host : Host)
variable (catalogue : LostEndpointCatalogue) (profile : PrincipalSelectionProfile (names.install host))
variable (offers : IdentityCatalogue) (tests : names.ParameterTests)
variable (endpoints : EndpointMergeCatalogue (names.repairedRules host catalogue profile offers tests) (names.install host))
variable (spines : SpineMergeCatalogue (names.repairedRules host catalogue profile offers tests))
variable (continuations : RecoveryContinuationCatalogue catalogue profile)

def continuedMerges : RootRelation :=
  ⟨fun first next => (bothMerges endpoints spines).moves first next ∨ continuations.rules.moves first next⟩

def continuedSelector : RootSelector (continuedMerges names host catalogue profile offers tests endpoints spines continuations) where
  next source :=
    (((bothMergeSelector endpoints spines).next source).map (fun hit => ⟨hit.val, .inl hit.property⟩)).orElse fun _ =>
      (continuations.selector.next source).map fun hit => ⟨hit.val, .inr hit.property⟩
  exhausted source missing next move := by
    cases original : (bothMergeSelector endpoints spines).next source with
    | some hit => simp [original] at missing
    | none =>
      have noContinuation : continuations.selector.next source = none := by simpa [original] using missing
      exact move.elim ((bothMergeSelector endpoints spines).exhausted source original next)
        (continuations.selector.exhausted source noContinuation next)

theorem continued_rank {first next : CutSource scope decls}
    (step : ContextStep (continuedMerges names host catalogue profile offers tests endpoints spines continuations) first next) :
    LexRankLt next first ∨
      (next.lexRank = first.lexRank ∧ (canonicalEndpointMergeRank next).2 < (canonicalEndpointMergeRank first).2) := by
  rcases ContextStep.splitRootUnion (left := bothMerges endpoints spines) (right := continuations.rules) step
    with original | follow
  · exact bothMerge_rank endpoints spines original
  · exact .inl (continuations.contextual_rank follow)

theorem continued_expands {first next : CutSource scope decls}
    (step : (continuedMerges names host catalogue profile offers tests endpoints spines continuations).moves first next) :
    SourceConversion (names.repairedRules host catalogue profile offers tests) first next := by
  rcases step with old | follow
  · exact bothMerge_expands endpoints spines old
  · exact SourceConversion.convert_via_roots (rule := catalogue.contextualRules profile)
      (targetRule := names.repairedRules host catalogue profile offers tests)
      (fun root => .single (.inl (.root (.inl (.inr root))))) (continuations.checked follow).expands

def continuedRules : RootRelation :=
  names.repairedWithLabelExtension host catalogue profile offers tests (continuedMerges names host catalogue profile offers tests endpoints spines continuations)

theorem continuedStrongNormalization :
    WellFounded (fun next first : CutSource scope decls =>
      ContextStep (names.continuedRules host catalogue profile offers tests endpoints spines continuations) first next) :=
  names.repairedWith_labelExtension_stronglyNormalizing host catalogue profile offers tests
    (continuedMerges names host catalogue profile offers tests endpoints spines continuations) (continued_rank names host catalogue profile offers tests endpoints spines continuations)

/-- Use the existing contextual traversal. The added rows remain
available beneath real binders, face scopes, and ordered Kan walls. -/
def continuedNormalize (source : CutSource scope decls) :
    FinishedReduction (names.continuedRules host catalogue profile offers tests endpoints spines continuations) source :=
  names.repairedWithLabelNormalize host catalogue profile offers tests (continuedSelector names host catalogue profile offers tests endpoints spines continuations)
    (continued_rank names host catalogue profile offers tests endpoints spines continuations) source

theorem continuedConversion_iff (first next : CutSource scope decls) :
    SourceConversion (names.continuedRules host catalogue profile offers tests endpoints spines continuations) first next ↔
      SourceConversion (names.combinedRules host catalogue profile offers tests endpoints spines) first next := by
  have repaired := names.repairedWithLabelConversion_iff host catalogue profile offers tests
    (fun move => names.continued_expands host catalogue profile offers tests endpoints spines continuations move) first next
  have original := names.repairedWithLabelConversion_iff host catalogue profile offers tests
    (fun move => bothMerge_expands endpoints spines move) first next
  exact repaired.trans original.symm

theorem continuedNormalize_observe (stable : CarrierConversions host.lexical.conversions)
    (source : CutSource scope decls) :
    observe (names.install host) (names.continuedNormalize host catalogue profile offers tests endpoints spines continuations source).normal =
      observe (names.install host) source := by
  let finish := names.continuedNormalize host catalogue profile offers tests endpoints spines continuations source
  have path : SourceConversion (names.continuedRules host catalogue profile offers tests endpoints spines continuations) source finish.normal :=
    finish.path.lift id (fun step => .single (.inl step))
  have original := (names.continuedConversion_iff host catalogue profile offers tests endpoints spines continuations _ _).mp path
  exact (original.toEquality (names.combinedRootSound host catalogue profile offers tests endpoints spines stable)).observe_eq.symm

/-- Once the actual descendant is recorded, this mixed peak joins
by one root step to the original recovered endpoint. -/
theorem recordedRecoverySelectedPeak {source endpoint next : CutSource scope decls}
    (recovery : (catalogue.recoveredRules profile).moves source endpoint)
    (selected : ContextSteps profile.selectedAscriptionRules source next)
    (listed : (⟨endpoint, FollowRecoveredRoot.follow recovery selected⟩ :
      {target : CutSource scope decls // FollowRecoveredRoot catalogue profile next target}) ∈ continuations next) :
    ReductionJoin (ContextStep (names.continuedRules host catalogue profile offers tests endpoints spines continuations))
      endpoint next :=
  ⟨endpoint, .refl _, .single (.root (.inr (.inr (⟨_, listed, rfl⟩))))⟩

end Combined

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames
