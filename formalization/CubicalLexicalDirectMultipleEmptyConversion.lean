import CubicalLexicalDirectMultipleEmptyQuotes

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

private def nameRestrictedRoots (host : Host) : RootRelation :=
  ⟨fun before after => (checkedWithNameAliasRules host).moves before after ∧ after.visibleNames ≤ before.visibleNames⟩

local notation "Written" => withScriptChanges (nameRestrictedRoots host)

private theorem retain {first next : CutSource scope decls}
    (root : (checkedWithNameAliasRules host).moves first next) (keeps : next.visibleNames ≤ first.visibleNames) :
    SourceConversion Written first next :=
  .single (.inl (.root (.inl ⟨root, keeps⟩)))

private theorem recode {first next : CutSource scope decls} (scripts : ScriptEquivalent first next) :
    SourceConversion Written first next :=
  .single (.inl (.root (.inr scripts)))

private theorem CutFusionRoot.visibleNames_eq {first next : CutSource scope decls}
    (root : CutFusionRoot host first next) : next.visibleNames = first.visibleNames := by
  cases root <;> rfl

private theorem IdentityAscriptionRoot.visibleNames_eq {first next : CutSource scope decls}
    (root : IdentityAscriptionRoot host first next) : next.visibleNames = first.visibleNames := by
  cases root <;> rfl

private theorem IdentityFusionRoot.visibleNames_eq {first next : CutSource scope decls}
    (root : IdentityFusionRoot host first next) : next.visibleNames = first.visibleNames := by
  cases root with
  | bridge erase fusion => exact fusion.visibleNames_eq.trans erase.visibleNames_eq.symm

private theorem AscriptionAliasRoot.visibleNames_eq {first next : CutSource scope decls}
    (root : AscriptionAliasRoot host writtenFormationRank first next) : next.visibleNames = first.visibleNames := by
  cases root <;> rfl

private theorem AnnotationRoot.visibleNames_eq {first next : CutSource scope decls}
    (root : AnnotationRoot first next) : next.visibleNames = first.visibleNames := by
  cases root <;> rfl

private theorem FusionFrameRepairRoot.visibleNames_eq {first next : CutSource scope decls}
    (root : FusionFrameRepairRoot host first next) : next.visibleNames = first.visibleNames := by
  cases root with
  | type fusion bridge =>
    exact fusion.visibleNames_eq.trans bridge.visibleNames_eq.symm
  | code fusion bridge =>
    exact fusion.visibleNames_eq.trans bridge.visibleNames_eq.symm

private theorem retainPrincipal {first next : CutSource scope decls} (root : PrincipalRoot host first next) :
    SourceConversion Written first next :=
  retain (.inl (checkedScriptWithCutRepair_includesPrincipal host root)) root.visibleNames_le

private theorem endpoint_repair_expands {first next : CutSource scope decls}
    (repair : EndpointRepairRoot host first next) : SourceConversion Written first next := by
  cases repair with
  | toEndpoint fork _ => exact (retainPrincipal fork.betaStep).reverse.trans (retainPrincipal fork.endpointStep)
  | toBeta fork _ => exact (retainPrincipal fork.endpointStep).reverse.trans (retainPrincipal fork.betaStep)

private theorem outerAscription_retained {first next : CutSource scope decls}
    (change : CheckedOuterAscriptionStep host first next) :
    SourceConversion Written first next := by
  cases change with
  | alias actual =>
    exact retain (.inl (.inl (.inl (.inr actual)))) (Nat.le_of_eq actual.visibleNames_eq)
  | annotation difference read =>
    rename_i _ _ body
    have written := AnnotationRoot.ascribeBuilt body difference
    exact retain (.inl (.inl (.inr ⟨written, ⟨read⟩⟩))) (Nat.le_of_eq written.visibleNames_eq)

private theorem ordinary_checked_expands {first next : CutSource scope decls}
    (root : (checkedScriptComputations host).moves first next) :
    SourceConversion Written first next := by
  have keep (nonincrease : next.visibleNames ≤ first.visibleNames) : SourceConversion Written first next :=
    retain (.inl (.inl root)) nonincrease
  rcases root with (((((((principal | fusion) | endpoint) | frame) | erase) | bridge) | alias) | annotation)
  · exact retainPrincipal principal
  · exact keep (Nat.le_of_eq fusion.visibleNames_eq)
  · obtain ⟨before, after, ⟨literal, actual, recoded⟩, annotations, spell⟩ := endpoint
    have changes : SourceConversion Written before after :=
      annotations.lift id outerAscription_retained
    exact (recode spell.symm).trans
      (changes.reverse.trans ((recode recoded.symm).trans (endpoint_repair_expands actual)))
  · obtain ⟨_, original, recoded⟩ := frame
    exact keep (Nat.le_of_eq (original.visibleNames_eq.trans recoded.visibleNames_eq))
  · exact keep (Nat.le_of_eq erase.visibleNames_eq)
  · exact keep (Nat.le_of_eq bridge.visibleNames_eq)
  · exact keep (Nat.le_of_eq alias.visibleNames_eq)
  · exact keep (Nat.le_of_eq annotation.1.visibleNames_eq)

private theorem checked_alias_root_expands {first next : CutSource scope decls}
    (root : (checkedWithNameAliasRules host).moves first next) : SourceConversion Written first next := by
  rcases root with (checked | cutRepair) | alias
  · exact ordinary_checked_expands checked
  · apply (endpointCutShortcut_expand cutRepair (checkedScript_includes_endpointRepair host)).convert_via_roots
    intro _ _ _ _ _ _ move
    exact move.elim ordinary_checked_expands recode
  · exact retain (.inr alias) (by cases alias; exact Nat.le_refl 1)

abbrev MultipleWrittenEmptyConversion (host : Host) (first next : ScriptClass scope decls) : Prop :=
  ReductionPath (fun a b => multipleCheckedWrittenEmpty host a b ∨ multipleCheckedWrittenEmpty host b a) first next

/-- The rank filter preserves the entire old conversion, including
endpoint repairs that may increase the number of visible names.
An excluded repair expands through its actual checked principal fork. -/
theorem checkedConversion_into_multipleWrittenEmpty {first next : ScriptClass scope decls}
    (path : ScriptClassConversion (checkedWithNameAliasRules host) first next) :
    MultipleWrittenEmptyConversion host first next := by
  have writtenPath := (scriptClassConversion_iff_of_root_expansions
    (old := nameRestrictedRoots host) (extended := checkedWithNameAliasRules host)
    (fun move => move.1) checked_alias_root_expands first next).mp path
  have embed {before after : ScriptClass scope decls}
      (step : QuotientScriptStep (nameRestrictedRoots host) before after) :
      multipleCheckedWrittenEmpty host before after := by
    obtain ⟨source, target, written, rfl, rfl⟩ := step
    exact .inl ⟨⟨source, target, written.weakenRoots (firstRule := nameRestrictedRoots host) (fun root => root.1), rfl, rfl⟩,
      written.visibleNames_le (rule := nameRestrictedRoots host) (fun root => root.2)⟩
  exact writtenPath.lift id (fun edge => .single (edge.imp embed embed))

/-- Directed scheduling changes no equality of the old calculus
extended by the actual name-bearing quotations. -/
theorem multipleWrittenEmpty_conversion_iff {first next : ScriptClass scope decls} :
    MultipleWrittenEmptyConversion host first next ↔
    ScriptClassConversion
      (⟨fun before after => (checkedWithNameAliasRules host).moves before after ∨
        (multipleQuoteRules host).moves before after⟩ : RootRelation) first next := by
  constructor
  · intro path
    have lift {before after : ScriptClass scope decls} (step : multipleCheckedWrittenEmpty host before after) :
        QuotientScriptStep ⟨fun before after => (checkedWithNameAliasRules host).moves before after ∨
          (multipleQuoteRules host).moves before after⟩ before after := by
      rcases step with ⟨kept, _⟩ | quote
      · exact QuotientScriptStep.weakenRoots Or.inl kept
      · exact QuotientScriptStep.weakenRoots Or.inr quote
    exact path.lift id (fun edge => .single (edge.imp lift lift))
  · have expand {before after : ScriptClass scope decls}
        (step : QuotientScriptStep ⟨fun before after => (checkedWithNameAliasRules host).moves before after ∨
          (multipleQuoteRules host).moves before after⟩ before after) :
        MultipleWrittenEmptyConversion host before after := by
      obtain ⟨source, target, written, rfl, rfl⟩ := step
      have cases : ContextStep (checkedWithNameAliasRules host) source target ∨
          ContextStep (multipleQuoteRules host) source target := ContextStep.splitRootUnion written
      rcases cases with retained | quote
      · exact checkedConversion_into_multipleWrittenEmpty (.single (.inl ⟨source, target, retained, rfl, rfl⟩))
      · exact .single (.inl quote.multipleQuote_into_quotient)
    have reverse {before after : ScriptClass scope decls} (path : MultipleWrittenEmptyConversion host before after) :
        MultipleWrittenEmptyConversion host after before := by
      induction path with
      | refl => exact .refl _
      | more edge _ ih => exact ih.trans (.single edge.symm)
    intro path
    exact path.lift id (fun edge => edge.elim expand (fun backward => reverse (expand backward)))

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
