import CubicalOpenSourceMixedConfluence
import CubicalOpenSourceReadbackPeaks

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms

open BoundSides (CubeSub)

variable {Γ Δ Θ Ξ : List Family} {family : Family}

namespace MixedSubstitution

/-- Literal transport asks that the ordinary replacements are strict
and preserve the written families' all-dimensional faithfulness. -/
structure Literal (morphism : MixedSubstitution Γ Δ d e) : Prop where
  strict : OrdinarySubstitution.Strict morphism.ordinary
  faithful : FaithfulReplacements morphism.ordinary

theorem Literal.thenDo {first : MixedSubstitution Γ Δ d e} {next : MixedSubstitution Δ Θ e f}
    (left : first.Literal) (right : next.Literal) : (first.thenDo next).Literal where
  strict name :=
    ((first.ordinary name).reindex next.cube).strict_subst
      ((first.ordinary name).strict_reindex (left.strict name) next.cube) next.ordinary right.strict
  faithful name available :=
    ((first.ordinary name).reindex next.cube).allFaithful_subst
      ((first.ordinary name).allFaithful_reindex (left.faithful name available) next.cube)
      next.ordinary right.faithful

theorem Literal.act {morphism : MixedSubstitution Γ Δ d e} (allowed : morphism.Literal)
    (term : OpenExpr Γ family d) (strict : term.Strict) (faithful : term.AllFaithful) :
    (morphism.act term).Strict ∧ (morphism.act term).AllFaithful :=
  ⟨(term.reindex morphism.cube).strict_subst (term.strict_reindex strict morphism.cube) morphism.ordinary allowed.strict,
    (term.reindex morphism.cube).allFaithful_subst (term.allFaithful_reindex faithful morphism.cube)
      morphism.ordinary allowed.faithful⟩

/-- The composition of written mixed actions is literal on strict
syntax with strict replacement terms. -/
theorem act_compose_literal (first : MixedSubstitution Γ Δ d e) (next : MixedSubstitution Δ Θ e f)
    (term : OpenExpr Γ family d) (strict : term.Strict)
    (strictFirst : OrdinarySubstitution.Strict first.ordinary)
    (strictNext : OrdinarySubstitution.Strict next.ordinary) :
    next.act (first.act term) = (first.thenDo next).act term := by
  change (((term.reindex first.cube).substVars first.ordinary).reindex next.cube).substVars next.ordinary =
    (term.reindex (first.cube.thenDo next.cube)).substVars
      (OrdinarySubstitution.thenDo (OrdinarySubstitution.reindex first.ordinary next.cube) next.ordinary)
  rw [(term.reindex first.cube).reindex_subst_literal first.ordinary strictFirst next.cube,
    term.reindex_compose_literal strict first.cube next.cube,
    (term.reindex (first.cube.thenDo next.cube)).subst_compose_literal
      (OrdinarySubstitution.reindex first.ordinary next.cube) next.ordinary strictNext]

/-- In the strict fragment the composite replacement tables, as well
as the composite dimension maps, associate literally. -/
theorem thenDo_assoc_literal (first : MixedSubstitution Γ Δ d e) (middle : MixedSubstitution Δ Θ e f)
    (last : MixedSubstitution Θ Ξ f g) (strictFirst : OrdinarySubstitution.Strict first.ordinary)
    (strictMiddle : OrdinarySubstitution.Strict middle.ordinary)
    (strictLast : OrdinarySubstitution.Strict last.ordinary) :
    (first.thenDo middle).thenDo last = first.thenDo (middle.thenDo last) := by
  unfold MixedSubstitution.thenDo
  rw [MixedSubstitution.mk.injEq]
  refine ⟨cube_compose first.cube middle.cube last.cube, ?_⟩
  funext family name
  exact middle.act_compose_literal last (first.ordinary name) (strictFirst name) strictMiddle strictLast

end MixedSubstitution

/-- Transport an actual combined source step through the signed map
and the strict simultaneous replacement table. -/
theorem SourceComputationStep.mixed_literal {before after : OpenExpr Γ family d}
    (move : SourceComputationStep before after) (strict : before.Strict) (faithful : before.AllFaithful)
    (morphism : MixedSubstitution Γ Δ d e) (strictReplacements : OrdinarySubstitution.Strict morphism.ordinary) :
    SourceComputationStep (morphism.act before) (morphism.act after) := by
  have moved := SourceComputationStep.reindex_literal move morphism.cube strict
    (before.faithfulAt_of_all faithful e)
  exact SourceComputationStep.subst_literal moved (before.strict_reindex strict morphism.cube)
    morphism.ordinary strictReplacements

theorem SourceComputationSteps.mixed_literal {before after : OpenExpr Γ family d}
    (path : SourceComputationSteps before after) (strict : before.Strict) (faithful : before.AllFaithful)
    (morphism : MixedSubstitution Γ Δ d e) (strictReplacements : OrdinarySubstitution.Strict morphism.ordinary) :
    SourceComputationSteps (morphism.act before) (morphism.act after) := by
  induction path with
  | refl => exact .refl _
  | more move _ ih =>
    have next := SourceComputationStep.preserves_literal_data move strict faithful
    exact .more (SourceComputationStep.mixed_literal move strict faithful morphism strictReplacements)
      (ih next.1 next.2)

theorem SourceComputationSteps.preserves_literal_data {before after : OpenExpr Γ family d}
    (path : SourceComputationSteps before after) (strict : before.Strict) (faithful : before.AllFaithful) :
    after.Strict ∧ after.AllFaithful := by
  induction path with
  | refl => exact ⟨strict, faithful⟩
  | more move _ ih =>
    have rest := SourceComputationStep.preserves_literal_data move strict faithful
    exact ih rest.1 rest.2

namespace MixedSubstitution

/-- Normalizing before the mixed action gives literally the same
normal form as normalizing only after the action. -/
theorem normalize_act_normal (morphism : MixedSubstitution Γ Δ d e) (allowed : morphism.Literal)
    (term : OpenExpr Γ family d) (strict : term.Strict) (faithful : term.AllFaithful) :
    (morphism.act term.normalizeComputations.normal).normalizeComputations.normal =
      (morphism.act term).normalizeComputations.normal := by
  let stage := (morphism.act term.normalizeComputations.normal).normalizeComputations
  have transported := SourceComputationSteps.mixed_literal term.normalizeComputations.path
    strict faithful morphism allowed.strict
  have data := allowed.act term strict faithful
  exact (sourceComputation_normal_unique_strict_faithful data.1 data.2
    (transported.trans stage.path) stage.terminal).symm

/-- Literal composition of the normalized actions. There is no need
to supply an ordinary environment at the intermediate cube. -/
theorem normalize_act_thenDo (first : MixedSubstitution Γ Δ d e) (next : MixedSubstitution Δ Θ e f)
    (allowedFirst : first.Literal) (allowedNext : next.Literal)
    (term : OpenExpr Γ family d) (strict : term.Strict) (faithful : term.AllFaithful) :
    (next.act (first.act term).normalizeComputations.normal).normalizeComputations.normal =
      ((first.thenDo next).act term).normalizeComputations.normal := by
  have firstData := allowedFirst.act term strict faithful
  rw [next.normalize_act_normal allowedNext (first.act term) firstData.1 firstData.2,
    first.act_compose_literal next term strict allowedFirst.strict allowedNext.strict]

/-- Initial, intermediate, and final normalization give the same
written result as applying the mixed composite and normalizing once. -/
theorem normalize_act_thenDo_normal (first : MixedSubstitution Γ Δ d e) (next : MixedSubstitution Δ Θ e f)
    (allowedFirst : first.Literal) (allowedNext : next.Literal)
    (term : OpenExpr Γ family d) (strict : term.Strict) (faithful : term.AllFaithful) :
    (next.act (first.act term.normalizeComputations.normal).normalizeComputations.normal).normalizeComputations.normal =
      ((first.thenDo next).act term).normalizeComputations.normal := by
  have normalized := SourceComputationSteps.preserves_literal_data term.normalizeComputations.path strict faithful
  rw [normalize_act_thenDo first next allowedFirst allowedNext term.normalizeComputations.normal
    normalized.1 normalized.2]
  exact (first.thenDo next).normalize_act_normal (allowedFirst.thenDo allowedNext) term strict faithful

end MixedSubstitution

namespace StagedNormalizationExample

open ComposedKanInference.Example (discreteFamily)

private abbrev scalar := discreteFamily Nat

private def atom (d : Nat) : OpenExpr [scalar] scalar d := .closed (.ordinary (.given 7))

private def guarded : OpenExpr [scalar] scalar 1 :=
  .compose () (atom 1) (.cons (.literal 0 true) (atom 2) .nil)

private def source : OpenExpr [scalar] scalar 1 :=
  .cut guarded (.binary (checkedBody scalar scalar) (.var .here) (.var (.there .here)))

private def firstNames : OrdinarySubstitution [scalar] [scalar, scalar] 1 := by
  intro family name
  cases name with
  | here => exact .var (.there .here)
  | there impossible => cases impossible

private def nextNames : OrdinarySubstitution [scalar, scalar] [] 0 := by
  intro family name
  cases name with
  | here => exact .closed (.ordinary (.given 5))
  | there previous =>
    cases previous with
    | here => exact .closed (.ordinary (.given 11))
    | there impossible => cases impossible

private def first : MixedSubstitution [scalar] [scalar, scalar] 1 1 :=
  ⟨fun name => .literal name false, firstNames⟩

private def next : MixedSubstitution [scalar, scalar] [] 1 0 :=
  ⟨fun _ => .bottom, nextNames⟩

private theorem firstLiteral : first.Literal := by
  constructor
  · intro family name
    cases name with
    | here => exact True.intro
    | there impossible => cases impossible
  · intro family name faith
    cases name with
    | here => exact faith
    | there impossible => cases impossible

private theorem nextLiteral : next.Literal := by
  constructor
  · intro family name
    cases name with
    | here => exact strict_faithful_atom (Γ := []) (family := scalar) (d := 0) 5 ClosedCanonicalExample.faithful
    | there previous =>
      cases previous with
      | here => exact strict_faithful_atom (Γ := []) (family := scalar) (d := 0) 11 ClosedCanonicalExample.faithful
      | there impossible => cases impossible
  · intro family name faith
    cases name with
    | here => exact faith
    | there previous =>
      cases previous with
      | here => exact faith
      | there impossible => cases impossible

private theorem sourceStrict : source.Strict :=
  ⟨⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, True.intro⟩, True.intro, True.intro⟩

private theorem sourceFaithful : source.AllFaithful :=
  let codes := ClosedCanonicalExample.faithful
  ⟨codes, ⟨codes, codes, ⟨codes, True.intro⟩⟩, ⟨codes, codes, codes⟩⟩

theorem same_written_normal :
    (next.act (first.act source).normalizeComputations.normal).normalizeComputations.normal =
      ((first.thenDo next).act source).normalizeComputations.normal :=
  MixedSubstitution.normalize_act_thenDo first next firstLiteral nextLiteral
    source sourceStrict sourceFaithful

#guard (next.act (first.act source).normalizeComputations.normal).normalizeComputations.normal.inferAt
  emptyEnvironment CubeSub.identity == some 11
#guard ((first.thenDo next).act source).normalizeComputations.normal.inferAt emptyEnvironment CubeSub.identity == some 11

end StagedNormalizationExample
end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms
