import CubicalFormationPullReduction
import CubicalLexicalConversionRequirements
import CubicalLexicalDirectPreparedCutReadback
import CubicalParameterValueSubstitution
import CubicalCanonicalConversionClosure

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open FormationCompiler (Derivation PullFusion)
open ScheduledRussellProducts (Small)

namespace Conversions

/-- A registry descends to prepared formations when both the selected
conversion and failure are independent of the spelling of either key. -/
def PreparedInvariant (registry : Conversions) : Prop :=
  ∀ {context : Presheaf.{0}} {before after : Small context}
    {source source' : Derivation context before} {target target' : Derivation context after},
    source.prepare = source'.prepare → target.prepare = target'.prepare →
      registry.query source target = registry.query source' target'

/-- Extending the domain of the registry may repair a missing lookup.
It cannot choose between conflicting successful lookups at one
prepared key while keeping both original certificates. -/
def PreparedCompatible (registry : Conversions) : Prop :=
  ∀ {context : Presheaf.{0}} {before after : Small context}
    {source source' : Derivation context before} {target target' : Derivation context after}
    {answer answer' : FibrantIso before after},
    source.prepare = source'.prepare → target.prepare = target'.prepare →
      registry.query source target = some answer → registry.query source' target' = some answer' →
        answer = answer'

private def suppliesAt {context : Presheaf.{0}} {before after : Small context} (registry : Conversions)
    (source : Derivation context before) (target : Derivation context after) (answer : FibrantIso before after) : Prop :=
  ∃ writtenSource writtenTarget, writtenSource.prepare = source ∧ writtenTarget.prepare = target ∧
    registry.query writtenSource writtenTarget = some answer

private noncomputable def chooseAnswer {Answer : Type u} (supports : Answer → Prop) : Option Answer := by
  classical
  exact if present : ∃ answer, supports answer then some (Classical.choose present) else none

private theorem chooseAnswer_exact {Answer : Type u} {supports : Answer → Prop}
    (unique : ∀ {first next}, supports first → supports next → first = next) {answer : Answer} :
    chooseAnswer supports = some answer ↔ supports answer := by
  classical
  unfold chooseAnswer
  split
  · rename_i present
    constructor
    · intro selected
      rw [← Option.some.inj selected]
      exact Classical.choose_spec present
    · intro supplied
      exact congrArg some (unique (Classical.choose_spec present) supplied)
  · rename_i absent
    constructor
    · intro impossible
      cases impossible
    · intro supplied
      exact (absent ⟨answer, supplied⟩).elim

/-- Fill a prepared key exactly when some representative already has
a certificate. The key retains the actual type indices, so the chosen
isomorphism needs no reindexing or proof about uniqueness of sections. -/
noncomputable def preparedExtension (registry : Conversions) : Conversions where
  query source target := chooseAnswer (registry.suppliesAt source.prepare target.prepare)

theorem preparedExtension_invariant (registry : Conversions) : registry.preparedExtension.PreparedInvariant := by
  intro _ _ _ _ _ _ _ source target
  simp only [preparedExtension, source, target]

theorem preparedExtension_exact {registry : Conversions} (compatible : registry.PreparedCompatible)
    {context : Presheaf.{0}} {before after : Small context}
    {source : Derivation context before} {target : Derivation context after} {answer : FibrantIso before after} :
    registry.preparedExtension.query source target = some answer ↔
      ∃ writtenSource writtenTarget, writtenSource.prepare = source.prepare ∧
        writtenTarget.prepare = target.prepare ∧ registry.query writtenSource writtenTarget = some answer := by
  change chooseAnswer (registry.suppliesAt source.prepare target.prepare) = some answer ↔
    registry.suppliesAt source.prepare target.prepare answer
  apply chooseAnswer_exact
  intro first next firstSupported nextSupported
  obtain ⟨_, _, sourceShape, targetShape, selected⟩ := firstSupported
  obtain ⟨_, _, sourceShape', targetShape', accepted⟩ := nextSupported
  exact compatible (sourceShape.trans sourceShape'.symm) (targetShape.trans targetShape'.symm) selected accepted

theorem preparedExtension_extends {registry : Conversions} (compatible : registry.PreparedCompatible) :
    registry.Extends registry.preparedExtension := by
  intro key answer accepted
  exact (preparedExtension_exact compatible).mpr ⟨key.source, key.target, rfl, rfl, accepted⟩

/-- Any registry that respects preparation and retains the original
successful answers must also retain every answer in the extension. -/
theorem preparedExtension_least {registry receiver : Conversions} (compatible : registry.PreparedCompatible)
    (retains : registry.Extends receiver) (invariant : receiver.PreparedInvariant) :
    registry.preparedExtension.Extends receiver := by
  intro key answer compiled
  obtain ⟨source, target, sourceShape, targetShape, selected⟩ := (preparedExtension_exact compatible).mp compiled
  have kept := retains ⟨key.context, key.before, key.after, source, target⟩ selected
  exact (invariant sourceShape targetShape).symm.trans kept

theorem exists_preparedExtension_iff (registry : Conversions) :
    (∃ receiver, registry.Extends receiver ∧ receiver.PreparedInvariant) ↔ registry.PreparedCompatible := by
  constructor
  · rintro ⟨receiver, retains, invariant⟩ context before after source source' target target' answer answer'
      sourceShape targetShape first next
    have left := retains ⟨context, before, after, source, target⟩ first
    have right := retains ⟨context, before, after, source', target'⟩ next
    exact Option.some.inj (left.symm.trans ((invariant sourceShape targetShape).trans right))
  · intro compatible
    exact ⟨registry.preparedExtension, preparedExtension_extends compatible, preparedExtension_invariant registry⟩

/-- Equivalently, checking must respect one directed formation fusion
on either operand. The inverse and arbitrary zigzags follow from
preparation, its normal form theorem, and equality of lookup results. -/
theorem preparedInvariant_iff_replays_fusion (registry : Conversions) :
    registry.PreparedInvariant ↔
      (∀ {context : Presheaf.{0}} {before after : Small context}
        {source source' : Derivation context before} (target : Derivation context after),
        PullFusion source source' → registry.query source target = registry.query source' target) ∧
      (∀ {context : Presheaf.{0}} {before after : Small context}
        (source : Derivation context before) {target target' : Derivation context after},
        PullFusion target target' → registry.query source target = registry.query source target') := by
  constructor
  · intro invariant
    constructor
    · intro _ _ _ _ _ _ move
      exact invariant move.prepare_eq rfl
    · intro _ _ _ _ _ _ move
      exact invariant rfl move.prepare_eq
  · rintro ⟨left, right⟩ context before after source source' target target' sameSource sameTarget
    have leftPath (fixed : Derivation context after) {first next : Derivation context before}
        (walk : SimpleFunctions.ReductionPath PullFusion first next) :
        registry.query first fixed = registry.query next fixed := by
      induction walk with
      | refl => rfl
      | more move _ ih => exact (left fixed move).trans ih
    have rightPath (fixed : Derivation context before) {first next : Derivation context after}
        (walk : SimpleFunctions.ReductionPath PullFusion first next) :
        registry.query fixed first = registry.query fixed next := by
      induction walk with
      | refl => rfl
      | more move _ ih => exact (right fixed move).trans ih
    calc
      registry.query source target = registry.query source.prepare target := leftPath _ (PullFusion.reachesPrepared source)
      _ = registry.query source.prepare target.prepare := rightPath _ (PullFusion.reachesPrepared target)
      _ = registry.query source'.prepare target'.prepare := by rw [sameSource, sameTarget]
      _ = registry.query source' target'.prepare := (leftPath _ (PullFusion.reachesPrepared source')).symm
      _ = registry.query source' target' := (rightPath _ (PullFusion.reachesPrepared target')).symm

private def preparedForms : FormationCanonicalization where
  normalize := Derivation.prepare
  idempotent := Derivation.prepare_idempotent

abbrev PreparedClosure (registry : Conversions) {context : Presheaf.{0}} {before after : Small context}
    (source : Derivation context before) (target : Derivation context after) (answer : FibrantIso before after) :=
  preparedForms.Closure registry source target answer

abbrev PreparedClosure.registered := @FormationCanonicalization.Closure.registered preparedForms
abbrev PreparedClosure.replace := @FormationCanonicalization.Closure.replace preparedForms
abbrev PreparedClosure.compose := @FormationCanonicalization.Closure.compose preparedForms

theorem PreparedClosure.forced {registry receiver : Conversions} (retains : registry.Extends receiver)
    (invariant : receiver.PreparedInvariant) (closed : receiver.Composes) {context : Presheaf.{0}}
    {before after : Small context} {source : Derivation context before} {target : Derivation context after}
    {answer : FibrantIso before after} (generated : registry.PreparedClosure source target answer) :
    receiver.query source target = some answer :=
  FormationCanonicalization.Closure.forced (canonical := preparedForms) retains invariant closed generated

def PreparedCompositesAgree (registry : Conversions) : Prop :=
  preparedForms.Compatible registry

noncomputable def preparedCompletion (registry : Conversions) : Conversions :=
  preparedForms.completion registry

theorem preparedCompletion_invariant (registry : Conversions) : registry.preparedCompletion.PreparedInvariant :=
  preparedForms.completion_respects registry

theorem preparedCompletion_exact {registry : Conversions} (agrees : registry.PreparedCompositesAgree)
    {context : Presheaf.{0}} {before after : Small context} {source : Derivation context before}
    {target : Derivation context after} {answer : FibrantIso before after} :
    registry.preparedCompletion.query source target = some answer ↔ registry.PreparedClosure source target answer :=
  FormationCanonicalization.completion_exact (canonical := preparedForms) agrees

theorem preparedCompletion_extends {registry : Conversions} (agrees : registry.PreparedCompositesAgree) :
    registry.Extends registry.preparedCompletion :=
  FormationCanonicalization.completion_extends (canonical := preparedForms) agrees

theorem preparedCompletion_composes {registry : Conversions} (agrees : registry.PreparedCompositesAgree) :
    registry.preparedCompletion.Composes :=
  FormationCanonicalization.completion_composes (canonical := preparedForms) agrees

theorem preparedCompletion_least {registry receiver : Conversions} (agrees : registry.PreparedCompositesAgree)
    (retains : registry.Extends receiver) (invariant : receiver.PreparedInvariant) (closed : receiver.Composes) :
    registry.preparedCompletion.Extends receiver :=
  FormationCanonicalization.completion_least (canonical := preparedForms) agrees retains invariant closed

/-- Arbitrarily long ascription chains can be supported by a coherent
prepared registry precisely when all forced paths with a common key
compose to the same certificate. -/
theorem exists_preparedCompletion_iff (registry : Conversions) :
    (∃ receiver, registry.Extends receiver ∧ receiver.PreparedInvariant ∧ receiver.Composes) ↔
      registry.PreparedCompositesAgree :=
  preparedForms.exists_completion_iff registry

end Conversions

namespace ParameterRaw

private def suppliedAscriptionReading {context : Presheaf.{0}} {scope : Telescope context count}
    {before after : Small context} (source : Derivation context before) (target : Derivation context after)
    (member : Section before) (answer : FibrantIso before after) : Typed scope :=
  ⟨after, ⟨convert answer member, .convert target answer (.supplied source member)⟩⟩

private theorem infer_supplied_ascription {context : Presheaf.{0}} {scope : Telescope context count}
    {before after : Small context} {registry : Conversions}
    {source : Derivation context before} {target : Derivation context after}
    (member : Section before) {answer : FibrantIso before after}
    (chosen : registry.query source target = some answer) :
    (ParameterRaw.ascribe (scope := scope) target (.given source member)).infer registry =
      some (suppliedAscriptionReading source target member answer) := by
  apply (infer_iff _ _ _).mpr
  exact .ascribe target (.given source member) ((Typed.coerceTo_exact _ _ _ _).mpr ⟨answer, chosen, rfl⟩)

/-- At a supplied operand the actual checker can replace either
written formation by a preparation-equivalent one. The selected
isomorphism and output section are retained literally. -/
theorem infer_ascribe_prepared {context : Presheaf.{0}} {scope : Telescope context count}
    {before after : Small context} {registry : Conversions} (invariant : registry.PreparedInvariant)
    {source source' : Derivation context before} {target target' : Derivation context after}
    (sourceShape : source.prepare = source'.prepare) (targetShape : target.prepare = target'.prepare)
    (member : Section before) {answer : FibrantIso before after}
    (chosen : registry.query source target = some answer) :
    ∃ first next : Typed scope,
      (ParameterRaw.ascribe target (.given source member)).infer registry = some first ∧
      (ParameterRaw.ascribe target' (.given source' member)).infer registry = some next ∧
      first.inferredMember.prepared = next.inferredMember.prepared := by
  have replayed : registry.query source' target' = some answer :=
    (invariant sourceShape targetShape).symm.trans chosen
  exact ⟨_, _, infer_supplied_ascription member chosen, infer_supplied_ascription member replayed,
    congrArg (InferredMember.mk after (convert answer member)) targetShape⟩

/-- With a fixed outer ascription the exact observation is retained.
Both expressions therefore join in the existing value evaluation. -/
theorem ascribe_convertible_of_prepared_source {context : Presheaf.{0}} {scope : Telescope context count}
    {before after : Small context} {registry : Conversions} (invariant : registry.PreparedInvariant)
    {source next : Derivation context before} {target : Derivation context after}
    (same : source.prepare = next.prepare) (member : Section before) {answer : FibrantIso before after}
    (chosen : registry.query source target = some answer) :
    EvaluationConvertible registry (.ascribe (scope := scope) target (.given source member))
      (.ascribe target (.given next member)) := by
  have replayed := (invariant same rfl).symm.trans chosen
  exact (evaluationConvertible_iff_equal_observation (infer_supplied_ascription member chosen)
    (infer_supplied_ascription member replayed) rfl rfl).mpr rfl

/-- Replacing a supplied formation by a sequence of fusions within a
fixed ascription is valid at any scoped operand position, including a
whole wall in an ordered Kan table. -/
theorem OperandContext.replay_ascribed_fusion {hole outer : RawScope} (enclosing : OperandContext hole outer)
    {before after : Small hole.context} {registry : Conversions} (invariant : registry.PreparedInvariant)
    {source next : Derivation hole.context before} {target : Derivation hole.context after}
    (path : SimpleFunctions.ReductionPath PullFusion source next) (member : Section before)
    {answer : FibrantIso before after} (chosen : registry.query source target = some answer)
    {input : Typed outer.telescope}
    (accepted : (enclosing.plug (.ascribe target (.given source member))).infer registry = some input) :
    EvaluationConvertible registry (enclosing.plug (.ascribe target (.given source member)))
      (enclosing.plug (.ascribe target (.given next member))) ∧
    ∃ output, (enclosing.plug (.ascribe target (.given next member))).infer registry = some output ∧
      input.inferredMember = output.inferredMember :=
  enclosing.congruence (ascribe_convertible_of_prepared_source invariant (PullFusion.path_prepare_eq path) member chosen) accepted

end ParameterRaw

namespace PreparedRegistryExample

open PresheafNat (terminal fibrantNat)

private def exchange : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => n + 2

private theorem exchange_twice (value : Nat) : exchange (exchange value) = value := by
  cases value with
  | zero => rfl
  | succ value => cases value <;> rfl

private def exchangeMap :
    FamilyMap fibrantNat.family.projection fibrantNat.family.projection (Map.identityMap terminal) where
  value := ⟨fun value => ⟨value.1, exchange value.2⟩, fun _ _ => rfl⟩
  over _ := rfl

private def exchangeIso : FibrantIso fibrantNat fibrantNat where
  forward := exchangeMap
  backward := exchangeMap
  backward_forward value := Sigma.ext rfl (heq_of_eq (exchange_twice value.2))
  forward_backward value := Sigma.ext rfl (heq_of_eq (exchange_twice value.2))
  forward_preserves := by intro d box allowed; rfl
  backward_preserves := by intro d box allowed; rfl

private def numeral (value : Nat) : Section fibrantNat :=
  ⟨⟨fun site => ⟨site, value⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private abbrev stay := Map.identityMap terminal
private abbrev actualType := (fibrantNat.reindex stay).reindex stay
private def unprepared : Derivation terminal actualType := .pull (.pull (.given fibrantNat) stay) stay
private def fused : Derivation terminal actualType := (Derivation.given fibrantNat).fusedPull stay stay
private theorem actualType_eq : fibrantNat = actualType := by
  have unit := fibrantNat.reindex_identity
  exact (congrArg (fun type : Small terminal => type.reindex stay) unit).trans unit |>.symm

private def asActual (iso : FibrantIso fibrantNat fibrantNat) : FibrantIso actualType actualType :=
  cast (congrArg (fun type : Small terminal => FibrantIso type type) actualType_eq) iso

private def source (direct : Bool) : Derivation terminal actualType := if direct then fused else unprepared
private def certificate (direct : Bool) : FibrantIso actualType actualType :=
  asActual (if direct then exchangeIso else FibrantIso.identity fibrantNat)

private def request (direct : Bool) : ConversionRequirement :=
  ⟨⟨terminal, actualType, actualType, source direct, unprepared⟩, certificate direct⟩

private theorem differentKeys : (request false).key ≠ (request true).key := by
  intro same
  have sizes := congrArg (fun key : ConversionKey => key.source.size) same
  change unprepared.size = fused.size at sizes
  unfold unprepared fused at sizes
  rw [Derivation.fusedPull_size] at sizes
  simp [Derivation.size] at sizes

private theorem coherent : ConversionRequirement.Coherent request := by
  intro i j same
  cases i <;> cases j
  · rfl
  · exact (differentKeys same).elim
  · exact (differentKeys same.symm).elim
  · rfl

private def noAnswers : Conversions := ⟨fun _ _ => none⟩
private noncomputable def registry : Conversions := ConversionRequirement.install request noAnswers

private theorem selected (direct : Bool) : registry.query (source direct) unprepared = some (certificate direct) :=
  ConversionRequirement.install_satisfies request noAnswers coherent direct

private theorem sourceShape : unprepared.prepare = fused.prepare :=
  ((Derivation.given fibrantNat).prepare_fusedPull stay stay).symm

private theorem compare_cast {first next : Small terminal} (same : first = next) (iso : FibrantIso first first)
    (member : Section first) :
    convert (cast (congrArg (fun type : Small terminal => FibrantIso type type) same) iso)
      (cast (congrArg Section same) member) = cast (congrArg Section same) (convert iso member) := by
  cases same
  rfl

private def actualZero : Section actualType := cast (congrArg Section actualType_eq) (numeral 0)

private theorem checks_differ : convert (certificate false) actualZero ≠ convert (certificate true) actualZero := by
  intro same
  change convert (asActual (FibrantIso.identity fibrantNat)) actualZero = convert (asActual exchangeIso) actualZero at same
  have left := compare_cast actualType_eq (FibrantIso.identity fibrantNat) (numeral 0)
  have right := compare_cast actualType_eq exchangeIso (numeral 0)
  have raw : convert (FibrantIso.identity fibrantNat) (numeral 0) = convert exchangeIso (numeral 0) := by
    simpa only [cast_cast, cast_eq] using
      congrArg (cast (congrArg Section actualType_eq.symm)) (left.symm.trans (same.trans right))
  have tested := congrArg (fun member : Section fibrantNat => (member.member.apply (d := 0) ()).2) raw
  exact (by decide : (0 : Nat) ≠ 1) tested

private abbrev scope := Telescope.empty terminal

private def ascription (direct : Bool) : ParameterRaw scope := .ascribe unprepared (.given (source direct) actualZero)

private def checked (direct : Bool) : Typed scope :=
  ParameterRaw.suppliedAscriptionReading (source direct) unprepared actualZero (certificate direct)

private theorem checks (direct : Bool) : (ascription direct).infer registry = some (checked direct) :=
  ParameterRaw.infer_supplied_ascription actualZero (selected direct)

/-- Distinct written keys are both accepted and send the same supplied
numeral to different values. Fusion identifies the input formations.
No deterministic extension can identify the keys and keep both
successful checker answers. -/
theorem accepted_fusion_conflict :
    ∃ (registry : Conversions) (type : Small terminal) (source fused target : Derivation terminal type)
      (member : Section type) (first next : Typed scope),
      PullFusion source fused ∧
      (ParameterRaw.ascribe target (.given source member)).infer registry = some first ∧
      (ParameterRaw.ascribe target (.given fused member)).infer registry = some next ∧
      first.inferredMember.prepared ≠ next.inferredMember.prepared ∧
      ¬ ∃ receiver, registry.Extends receiver ∧ receiver.PreparedInvariant := by
  refine ⟨registry, actualType, unprepared, fused, unprepared, actualZero, checked false, checked true,
    .root (.given fibrantNat) stay stay, checks false, checks true, ?_, ?_⟩
  · intro same
    apply checks_differ
    exact eq_of_heq (InferredMember.mk.injEq .. |>.mp same).2.1
  · rw [Conversions.exists_preparedExtension_iff]
    intro compatible
    apply checks_differ
    exact congrArg (fun iso => convert iso actualZero) (compatible sourceShape rfl (selected false) (selected true))

end PreparedRegistryExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
