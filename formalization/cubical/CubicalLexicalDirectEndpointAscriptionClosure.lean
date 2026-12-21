import CubicalLexicalDirectScriptAdministrativePeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (PrincipalComputation)
open SimpleFunctions (ReductionPath ReductionJoin)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

/-- A change only to the written type of an existing ascription.
A non-alias spelling change retains the complete checked computation
of this particular occurrence. -/
inductive CheckedOuterAscriptionStep (host : Host) : CutSource scope decls → CutSource scope decls → Prop
  | alias {first next : CutSource scope decls} :
      AscriptionAliasRoot host writtenFormationRank first next → CheckedOuterAscriptionStep host first next
  | annotation {old new : Expr .formation count scope.dimensionCount} {body : CutSource scope decls}
      (change : UniverseReduction.Step old new)
      (checked : PrincipalComputation host (.ascribeBuilt old body) (.ascribeBuilt new body)) :
      CheckedOuterAscriptionStep host (.ascribeBuilt old body) (.ascribeBuilt new body)

theorem CheckedOuterAscriptionStep.toEquality {first next : CutSource scope decls}
    (move : CheckedOuterAscriptionStep host first next) : ContextualEquality host first next := by
  cases move with
  | alias change =>
    obtain ⟨checked⟩ := change.exact
    exact .principal checked
  | annotation _ checked => exact .principal checked

theorem CheckedOuterAscriptionStep.originalRoot {first next : CutSource scope decls}
    (move : CheckedOuterAscriptionStep host first next) : (scriptComputationRules host).moves first next := by
  cases move with
  | alias change => exact scriptComputation_includesAlias host change
  | annotation change _ => exact .inr (.ascribeBuilt _ change)

private theorem CheckedOuterAscriptionStep.structure_eq {first next : CutSource scope decls}
    (move : CheckedOuterAscriptionStep host first next) :
    first.reductionWeight = next.reductionWeight ∧ first.preorderWord = next.preorderWord := by
  cases move with
  | alias alias =>
    cases alias
    exact ⟨rfl, rfl⟩
  | annotation => exact ⟨rfl, rfl⟩

theorem CheckedOuterAscriptionStep.replay {first next representative : CutSource scope decls}
    (move : CheckedOuterAscriptionStep host first next) (same : ScriptEquivalent first representative) :
    ∃ reached, CheckedOuterAscriptionStep host representative reached ∧ ScriptEquivalent next reached := by
  cases move with
  | alias alias =>
    obtain ⟨reached, moved, equivalent⟩ := alias.replayRepresentative same
    exact ⟨reached, .alias moved, equivalent⟩
  | annotation change checked =>
    rename_i old new body
    obtain ⟨_, rfl, operands⟩ := same.ascriptionShape
    have ends := ScriptEquivalent.ascribeBuilt new operands
    exact ⟨_, .annotation change ⟨checked.before, checked.after, same.recheck checked.sourceAt,
      ends.recheck checked.targetAt, checked.reads⟩, ends⟩

private theorem ascriptionPath_equality {first next : CutSource scope decls}
    (path : ReductionPath (CheckedOuterAscriptionStep host) first next) : ContextualEquality host first next := by
  induction path with
  | refl term => exact .refl term
  | more edge _ ih => exact .trans edge.toEquality ih

private theorem ascriptionPath_structure {first next : CutSource scope decls}
    (path : ReductionPath (CheckedOuterAscriptionStep host) first next) :
    first.reductionWeight = next.reductionWeight ∧ first.preorderWord = next.preorderWord := by
  induction path with
  | refl => exact ⟨rfl, rfl⟩
  | more edge _ ih =>
    exact ⟨edge.structure_eq.1.trans ih.1, edge.structure_eq.2.trans ih.2⟩

/-- Close each existing checked endpoint repair under finite
certified changes of its outer type spelling and script recoding.
The original endpoint repair and its target remain in the witness. -/
def endpointRepairAfterAscriptionRules (host : Host) : RootRelation :=
  ⟨fun representative target =>
    ∃ original rewritten, (scriptEndpointRepairRules host).moves original target ∧
      ReductionPath (CheckedOuterAscriptionStep host) original rewritten ∧ ScriptEquivalent rewritten representative⟩

theorem endpointRepairAfterAscription_includesRepair {first next : CutSource scope decls}
    (move : (scriptEndpointRepairRules host).moves first next) :
    (endpointRepairAfterAscriptionRules host).moves first next :=
  ⟨first, first, move, .refl _, .refl _⟩

theorem endpointRepairAfterAscription_replay (host : Host) :
    RootScriptReplay (endpointRepairAfterAscriptionRules host) := by
  intro _ _ _ _ _ _ _ move same
  obtain ⟨original, rewritten, repair, changes, scripts⟩ := move
  exact ⟨_, ⟨original, rewritten, repair, changes, scripts.trans same⟩, .refl _⟩

theorem endpointRepairAfterAscription_sound (host : Host) :
    RootSound (endpointRepairAfterAscriptionRules host) host := by
  intro _ _ _ _ _ _ move
  obtain ⟨original, rewritten, repair, changes, scripts⟩ := move
  obtain ⟨checked⟩ := scriptEndpointRepairRules_exact repair
  obtain ⟨read, sourceAt, equal⟩ := (ascriptionPath_equality changes).transport checked.sourceAt
  exact .principal ⟨read, checked.after, scripts.recheck sourceAt, checked.targetAt, equal.symm.trans checked.reads⟩

theorem endpointRepairAfterAscription_decreases (host : Host) :
    RootLexDecreasing (endpointRepairAfterAscriptionRules host) := by
  intro _ _ _ _ _ _ move
  obtain ⟨original, rewritten, repair, changes, scripts⟩ := move
  obtain ⟨weights, words⟩ := ascriptionPath_structure changes
  have strict := scriptEndpointRepairRules_decreases host repair
  have weight := weights.trans scripts.weight_eq
  have order := congrArg preorderValue (words.trans scripts.preorderWord_eq)
  unfold LexRankLt at strict ⊢
  simp only [preorderRank] at strict ⊢
  rwa [weight, order] at strict

theorem endpointRepairAfterAscription_append {source against repaired : CutSource scope decls}
    (root : (endpointRepairAfterAscriptionRules host).moves source repaired)
    (change : CheckedOuterAscriptionStep host source against) :
    (endpointRepairAfterAscriptionRules host).moves against repaired := by
  obtain ⟨original, rewritten, repair, changes, scripts⟩ := root
  obtain ⟨after, actual, equivalent⟩ := change.replay scripts.symm
  exact ⟨original, after, repair, changes.trans (.single actual), equivalent.symm⟩

def scriptCoreWithAscriptionRepair (host : Host) : RootRelation :=
  ⟨fun first next => (principalWithCutFusion host).moves first next ∨
    (endpointRepairAfterAscriptionRules host).moves first next⟩

def scriptComputationWithAscriptionRepair (host : Host) : RootRelation :=
  scriptComputationWithCore host (scriptCoreWithAscriptionRepair host)

theorem scriptCoreWithAscriptionRepair_decreases (host : Host) :
    RootLexDecreasing (scriptCoreWithAscriptionRepair host) := by
  intro _ _ _ _ _ _ step
  rcases step with prior | repair
  · exact .inl (principalWithCutFusion_decrease host prior)
  · exact endpointRepairAfterAscription_decreases host repair

theorem scriptCoreWithAscriptionRepair_sound (host : Host) :
    RootSound (scriptCoreWithAscriptionRepair host) host := by
  intro _ _ _ _ _ _ step
  exact step.elim (principalWithCutFusion_sound host) (endpointRepairAfterAscription_sound host)

theorem scriptCoreWithAscriptionRepair_replay (host : Host) :
    RootScriptReplay (scriptCoreWithAscriptionRepair host) := by
  intro _ _ _ _ _ _ _ step same
  rcases step with before | repair
  · obtain ⟨_, actual, equivalent⟩ := principalWithCutFusion_scriptReplay host before same
    exact ⟨_, .inl actual, equivalent⟩
  · obtain ⟨_, actual, equivalent⟩ := endpointRepairAfterAscription_replay host repair same
    exact ⟨_, .inr actual, equivalent⟩

theorem scriptComputationWithAscriptionRepair_stronglyNormalizing (host : Host) :
    WellFounded (fun next first : ScriptClass scope decls =>
      QuotientScriptStep (scriptComputationWithAscriptionRepair host) first next) :=
  scriptComputationWithCore_stronglyNormalizing host (scriptCoreWithAscriptionRepair_decreases host)

theorem scriptComputationWithAscriptionRepair_sound (host : Host) (annotationSound : RootSound annotationRules host) :
    RootSound (scriptComputationWithAscriptionRepair host) host :=
  scriptComputationWithCore_sound host (scriptCoreWithAscriptionRepair_sound host) annotationSound

theorem scriptComputationWithAscriptionRepair_replay (host : Host) :
    RootScriptReplay (scriptComputationWithAscriptionRepair host) :=
  scriptComputationWithCore_replay host (scriptCoreWithAscriptionRepair_replay host)

theorem scriptComputationWithAscriptionRepair_includes_original {first next : CutSource scope decls}
    (move : (scriptComputationRules host).moves first next) :
    (scriptComputationWithAscriptionRepair host).moves first next := by
  rcases move with (((((prior | repair) | erase) | bridge) | alias) | annotation)
  · exact .inl (.inl (.inl (.inl (.inl prior))))
  · exact .inl (.inl (.inl (.inl (.inr (endpointRepairAfterAscription_includesRepair repair)))))
  · exact .inl (.inl (.inl (.inr erase)))
  · exact .inl (.inl (.inr bridge))
  · exact .inl (.inr alias)
  · exact .inr annotation

/-- Endpoint repair and an actual certified outer ascription change
form a directed join in the extension, at the original repair target. -/
theorem endpointRepairAfterAscription_peak {source against repaired : CutSource scope decls}
    (root : (endpointRepairAfterAscriptionRules host).moves source repaired)
    (change : CheckedOuterAscriptionStep host source against) :
    ReductionJoin (ContextStep (scriptComputationWithAscriptionRepair host)) repaired against := by
  have next : (scriptComputationWithAscriptionRepair host).moves against repaired :=
    .inl (.inl (.inl (.inl (.inr (endpointRepairAfterAscription_append root change)))))
  exact ⟨repaired, .refl _, .single (.root next)⟩

abbrev ScriptClassConversion (rule : RootRelation) (first next : ScriptClass scope decls) : Prop :=
  ReductionPath (fun a b => QuotientScriptStep rule a b ∨ QuotientScriptStep rule b a) first next

private theorem ScriptClassConversion.reverse {rule : RootRelation} {first next : ScriptClass scope decls}
    (path : ScriptClassConversion rule first next) : ScriptClassConversion rule next first := by
  induction path with
  | refl term => exact .refl term
  | more edge _ ih => exact ih.trans (.single (edge.elim Or.inr Or.inl))

private theorem endpointRepairAfterAscription_originalConversion {first next : CutSource scope decls}
    (move : (endpointRepairAfterAscriptionRules host).moves first next) :
    SourceConversion (withScriptChanges (scriptComputationRules host)) first next := by
  obtain ⟨original, rewritten, repair, changes, scripts⟩ := move
  have changePath : SourceConversion (withScriptChanges (scriptComputationRules host)) original rewritten :=
    changes.lift id (fun step => .single (.inl (.root (.inl step.originalRoot))))
  have rewrittenToFirst : SourceConversion (withScriptChanges (scriptComputationRules host)) rewritten first :=
    .single (.inl (.root (.inr scripts)))
  have originalToNext : (scriptComputationRules host).moves original next :=
    .inl (.inl (.inl (.inl (.inr repair))))
  exact (SourceConversion.reverse (changePath.trans rewrittenToFirst)).trans (.single (.inl (.root (.inl originalToNext))))

private theorem ascriptionRepair_root_to_originalConversion {first next : CutSource scope decls}
    (move : (scriptComputationWithAscriptionRepair host).moves first next) :
    SourceConversion (withScriptChanges (scriptComputationRules host)) first next := by
  have keep (original : (scriptComputationRules host).moves first next) :
      SourceConversion (withScriptChanges (scriptComputationRules host)) first next :=
    .single (.inl (.root (.inl original)))
  rcases move with (((((prior | repair) | erase) | bridge) | alias) | annotation)
  · exact keep (.inl (.inl (.inl (.inl (.inl prior)))))
  · exact endpointRepairAfterAscription_originalConversion repair
  · exact keep (.inl (.inl (.inl (.inr erase))))
  · exact keep (.inl (.inl (.inr bridge)))
  · exact keep (.inl (.inr alias))
  · exact keep (.inr annotation)

private theorem ContextStep.toScriptClassConversion {rule : RootRelation} {first next : CutSource scope decls}
    (edge : ContextStep (withScriptChanges rule) first next) :
    ScriptClassConversion rule (scriptClass first) (scriptClass next) := by
  rcases edge.scriptChanges_cases with kept | rewritten
  · exact .single (.inl ⟨first, next, kept, rfl, rfl⟩)
  · have same : scriptClass first = scriptClass next := Quotient.sound (s := scriptSetoid scope decls) rewritten
    exact same ▸ .refl (scriptClass first)

private theorem SourceConversion.toScriptClassConversion {rule : RootRelation} {first next : CutSource scope decls}
    (path : SourceConversion (withScriptChanges rule) first next) :
    ScriptClassConversion rule (scriptClass first) (scriptClass next) :=
  path.lift scriptClass (fun step => step.elim ContextStep.toScriptClassConversion
    (fun back => back.toScriptClassConversion.reverse))

theorem ScriptClassConversion.of_root_expansions {old nextRule : RootRelation}
    (expand : ∀ {localContext : Presheaf.{0}} {n : Nat} {localScope : Telescope localContext n}
      {localDecls : VariableDeclarations localScope} {before after : CutSource localScope localDecls},
      old.moves before after → SourceConversion (withScriptChanges nextRule) before after)
    {first next : ScriptClass scope decls}
    (path : ScriptClassConversion old first next) : ScriptClassConversion nextRule first next := by
  have project {start finish : ScriptClass scope decls}
      (step : QuotientScriptStep old start finish) : ScriptClassConversion nextRule start finish := by
    obtain ⟨_, _, written, rfl, rfl⟩ := step
    exact (written.convert_via_roots expand).toScriptClassConversion
  exact path.lift id (fun edge => edge.elim project (fun back => (project back).reverse))

/-- If new roots expand to old conversions modulo scripts, adding
them preserves exactly the conversion on script classes. -/
theorem scriptClassConversion_iff_of_root_expansions {old extended : RootRelation}
    (embedRoot : ∀ {localContext : Presheaf.{0}} {n : Nat} {localScope : Telescope localContext n}
      {localDecls : VariableDeclarations localScope} {before after : CutSource localScope localDecls},
      old.moves before after → extended.moves before after)
    (expandRoot : ∀ {localContext : Presheaf.{0}} {n : Nat} {localScope : Telescope localContext n}
      {localDecls : VariableDeclarations localScope} {before after : CutSource localScope localDecls},
      extended.moves before after → SourceConversion (withScriptChanges old) before after)
    (first next : ScriptClass scope decls) :
    ScriptClassConversion extended first next ↔ ScriptClassConversion old first next := by
  constructor
  · exact fun path => path.of_root_expansions expandRoot
  · have embed {start finish : ScriptClass scope decls}
        (step : QuotientScriptStep old start finish) : QuotientScriptStep extended start finish := by
      obtain ⟨first, next, written, starts, ends⟩ := step
      exact ⟨first, next, written.weakenRoots embedRoot, starts, ends⟩
    intro path
    exact path.lift id (fun edge => .single (edge.imp embed embed))

/-- The endpoint shortcut preserves the generated conversion. In
every context it expands to the checked spelling changes, the
original repair, and script equality. -/
theorem scriptComputationWithAscriptionRepair_conversion_iff (host : Host)
    (first next : ScriptClass scope decls) :
    ScriptClassConversion (scriptComputationWithAscriptionRepair host) first next ↔
      ScriptClassConversion (scriptComputationRules host) first next :=
  scriptClassConversion_iff_of_root_expansions scriptComputationWithAscriptionRepair_includes_original
    ascriptionRepair_root_to_originalConversion first next

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
