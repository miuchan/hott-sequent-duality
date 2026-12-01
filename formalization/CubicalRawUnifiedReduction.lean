import CubicalRawReductionMeasure
import CubicalRawFullWallReduction
import CubicalRawKanHeadReduction
import CubicalParallelBeta

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open MixedSubstitution (Code)
open NatCubical.SimpleFunctions (ReductionPath)

namespace Raw

/-- Discharge an explicit substitution at an actual supplied leaf or
variable, or a selected conversion on a supplied leaf. -/
inductive LeafRootStep (registry : Conversions) : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → Raw scope → Raw scope → Prop
  | given {context new : Presheaf.{0}} {scope : Telescope context count} (newScope : Telescope new n)
      {change : Map new context} (written : Code new scope change) {type : Small context}
      (formed : Derivation context type) (member : Section type) :
      LeafRootStep registry (.substitute newScope written (.given formed member))
        (.given (.pull formed change) (member.pull change))
  | lookup {context new : Presheaf.{0}} {scope : Telescope context count} (newScope : Telescope new n)
      {change : Map new context} (written : Code new scope change) (index : Fin count) :
      LeafRootStep registry (.substitute newScope written (.variable scope index))
        (.given (.pull (variableFormation scope index) change) ((variableSection scope index).pull change))
  | ascribed {context : Presheaf.{0}} {scope : Telescope context count} {type expected : Small context}
      (found : Derivation context type) (member : Section type) (form : Derivation context expected)
      (picked : SelectedArgument registry form (.given (scope := scope) found member)) :
      LeafRootStep registry (.ascribe form (.given (scope := scope) found member))
        (.given (scope := scope) form picked.checked.member)

theorem LeafRootStep.preserve {context : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}
    {first next : Raw scope} (step : LeafRootStep registry first next) {input : Typed scope}
    (accepted : Elaborates registry first input) :
    ∃ output, Elaborates registry next output ∧ input.inferredMember = output.inferredMember := by
  cases step with
  | given _ _ _ _ =>
    cases accepted with
    | substitute _ _ inner =>
      cases inner
      exact ⟨_, .given _ _, rfl⟩
  | lookup _ _ _ =>
    cases accepted with
    | substitute _ _ inner =>
      cases inner
      exact ⟨_, .given _ _, rfl⟩
  | ascribed found member form picked =>
    cases accepted with
    | ascribe _ read fits =>
      have exact := picked.exact read fits
      cases exact
      obtain ⟨_, _, same⟩ := (picked.inferred.coerceTo_exact registry form _).mp picked.chosen
      refine ⟨_, .given form picked.checked.member, ?_⟩
      rw [same]
      rfl

inductive PrincipalStep (registry : Conversions) : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → Raw scope → Raw scope → Prop
  | ordinary {context : Presheaf.{0}} {scope : Telescope context count} {first next : Raw scope} :
      OrdinaryRootStep registry first next → PrincipalStep registry first next
  | path {context : Presheaf.{0}} {scope : Telescope context count} {first next : Raw scope} :
      PathRootStep first next → PrincipalStep registry first next
  | glue {context : Presheaf.{0}} {scope : Telescope context count} {first next : Raw scope} :
      GlueRootStep first next → PrincipalStep registry first next
  | russell {context : Presheaf.{0}} {scope : Telescope context count} {first next : Raw scope} :
      RussellCodeCut registry first next → PrincipalStep registry first next
  | kan {context : Presheaf.{0}} {scope : Telescope context count} {first next : Raw scope} :
      FullKanRootStep registry first next → PrincipalStep registry first next
  | kanByType {context : Presheaf.{0}} {scope : Telescope context count} {first next : Raw scope} :
      TypeKanRootStep registry first next → PrincipalStep registry first next
  | leaf {context : Presheaf.{0}} {scope : Telescope context count} {first next : Raw scope} :
      LeafRootStep registry first next → PrincipalStep registry first next

def principalRule (registry : Conversions) : RootRule := ⟨@PrincipalStep registry⟩

abbrev UnifiedStep {context : Presheaf.{0}} {scope : Telescope context count} (registry : Conversions) :
    Raw scope → Raw scope → Prop := ContextStep (principalRule registry)

theorem principalRule_preserves (registry : Conversions) : CheckPreserving (principalRule registry) registry := by
  intro _ _ _ _ _ step _ accepted
  cases step with
  | ordinary move => exact move.preserve accepted
  | path move => exact move.preserve accepted
  | glue move => exact move.preserve accepted
  | russell move => exact move.preserve accepted
  | kan move => exact move.preserve accepted
  | kanByType move => exact move.preserve accepted
  | leaf move => exact move.preserve accepted

theorem UnifiedStep.preserve {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {first next : Raw scope} (step : UnifiedStep registry first next)
    {input : Typed scope} (accepted : Elaborates registry first input) :
    ∃ output, Elaborates registry next output ∧ input.inferredMember = output.inferredMember :=
  ContextStep.preserve step (principalRule_preserves registry) accepted

theorem UnifiedStep.recheck {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {first next : Raw scope} (step : UnifiedStep registry first next)
    {input : Typed scope} (accepted : first.infer registry = some input) :
    ∃ output, next.infer registry = some output ∧ input.inferredMember = output.inferredMember :=
  ContextStep.recheck step (principalRule_preserves registry) accepted

theorem principalRule_decreases (registry : Conversions) : RootDecreasing (principalRule registry) := by
  intro _ _ _ first next step
  cases step with
  | ordinary move => exact move.decreases
  | path move => exact move.decreases
  | glue move => exact move.decreases
  | russell move => exact move.decreases
  | kan move =>
    cases move with
    | select _ cap _ _ _ _ =>
      have positive := cap.reductionSize_pos
      simp only [reductionSize]
      omega
  | kanByType move =>
    cases move with
    | compute _ cap _ _ _ _ =>
      have positive := cap.reductionSize_pos
      simp only [reductionSize]
      omega
  | leaf move =>
    cases move <;> simp only [reductionSize] <;> omega

theorem UnifiedStep.decreases {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {first next : Raw scope} (step : UnifiedStep registry first next) :
    next.reductionSize < first.reductionSize :=
  ContextStep.decreases step (principalRule_decreases registry)

theorem unified_stronglyNormalizing {context : Presheaf.{0}} (scope : Telescope context count)
    (registry : Conversions) : WellFounded (fun next first : Raw scope => UnifiedStep registry first next) :=
  ContextStep.stronglyNormalizing (principalRule_decreases registry)

abbrev UnifiedSteps {context : Presheaf.{0}} {scope : Telescope context count} (registry : Conversions) :
    Raw scope → Raw scope → Prop := ReductionPath (UnifiedStep registry)

theorem UnifiedSteps.recheck {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {first final : Raw scope} (steps : UnifiedSteps registry first final) :
    ∀ {input : Typed scope}, first.infer registry = some input →
      ∃ output, final.infer registry = some output ∧ input.inferredMember = output.inferredMember := by
  induction steps with
  | refl =>
    intro input accepted
    exact ⟨input, accepted, rfl⟩
  | more moved _ rest =>
    intro input accepted
    obtain ⟨middle, checked, firstSame⟩ := UnifiedStep.recheck moved accepted
    obtain ⟨output, result, lastSame⟩ := rest checked
    exact ⟨output, result, firstSame.trans lastSame⟩

def UnifiedTerminal {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) (term : Raw scope) : Prop := ∀ target, ¬ UnifiedStep registry term target

theorem given_terminal {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) {type : Small context} (formed : Derivation context type) (member : Section type) :
    UnifiedTerminal registry (Raw.given (scope := scope) formed member) := by
  intro _ move
  cases move with
  | root picked =>
    change PrincipalStep _ _ _ at picked
    cases picked <;> rename_i inner <;> cases inner

theorem FullKanRootStep.join_contextual {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {arity : Nat} {written : WrittenComposition scope arity}
    {cap newCap target : Raw scope} {walls newWalls : (i : Fin arity) → Raw (written.sideScope i)}
    {input : Typed scope}
    (head : FullKanRootStep registry (.compose written cap walls) target)
    (inside : UnifiedStep registry (.compose written cap walls) (.compose written newCap newWalls))
    (accepted : Elaborates registry (.compose written cap walls) input) :
    UnifiedStep registry (.compose written newCap newWalls) target := by
  obtain ⟨_, replacement, same⟩ := UnifiedStep.preserve inside accepted
  exact .root (PrincipalStep.kan (head.replay_box accepted replacement same))

private abbrev BoxHeadStep {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) (first next : Raw scope) :=
  FullKanRootStep registry first next ∨ TypeKanRootStep registry first next

private theorem BoxHeadStep.target {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {first next : Raw scope} (head : BoxHeadStep registry first next)
    {input : Typed scope} (accepted : Elaborates registry first input) :
    next = .given input.inferredMember.formation input.inferredMember.member :=
  head.elim (fun row => row.target accepted) (fun form => form.target accepted)

private theorem BoxHeadStep.unified {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {first next : Raw scope} (head : BoxHeadStep registry first next) :
    UnifiedStep registry first next :=
  head.elim (fun row => .root (PrincipalStep.kan row)) (fun form => .root (PrincipalStep.kanByType form))

private theorem BoxHeadStep.replay {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {arity : Nat} {written : WrittenComposition scope arity}
    {cap newCap target : Raw scope} {walls newWalls : (i : Fin arity) → Raw (written.sideScope i)}
    {first next : Typed scope} (head : BoxHeadStep registry (.compose written cap walls) target)
    (old : Elaborates registry (.compose written cap walls) first)
    (replacement : Elaborates registry (.compose written newCap newWalls) next)
    (same : first.inferredMember = next.inferredMember) :
    BoxHeadStep registry (.compose written newCap newWalls) target :=
  head.elim (fun row => .inl (row.replay_box old replacement same))
    (fun form => .inr (form.replay_box old replacement same))

private theorem UnifiedStep.compose_cases {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {arity : Nat} {written : WrittenComposition scope arity}
    {cap next : Raw scope} {walls : (i : Fin arity) → Raw (written.sideScope i)}
    (move : UnifiedStep registry (.compose written cap walls) next) :
    BoxHeadStep registry (.compose written cap walls) next ∨
      ∃ newCap newWalls, next = .compose written newCap newWalls := by
  cases move with
  | root head =>
    change PrincipalStep _ _ _ at head
    cases head with
    | ordinary change => cases change
    | path change => cases change
    | glue change => cases change
    | russell change => cases change
    | kan change => exact .inl (.inl change)
    | kanByType change => exact .inl (.inr change)
    | leaf change => cases change
  | composeCap _ _ change => exact .inr ⟨_, walls, rfl⟩
  | composeWall _ _ index change others => exact .inr ⟨cap, _, rfl⟩

private theorem BoxHeadStep.terminal {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source target : Raw scope} (head : BoxHeadStep registry source target) :
    UnifiedTerminal registry target := by
  rcases head with row | form
  · cases row
    exact given_terminal registry _ _
  · cases form
    exact given_terminal registry _ _

private theorem BoxHeadStep.join_trace {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source final : Raw scope}
    (branch : UnifiedSteps registry source final) :
    ∀ {arity} {written : WrittenComposition scope arity} {cap : Raw scope}
      {walls : (i : Fin arity) → Raw (written.sideScope i)} {target : Raw scope} {input : Typed scope},
      source = .compose written cap walls →
      BoxHeadStep registry (.compose written cap walls) target →
      Elaborates registry (.compose written cap walls) input →
      UnifiedSteps registry final target := by
  induction branch with
  | refl =>
    intro _ _ _ _ _ _ rfl head _
    exact .single (BoxHeadStep.unified head)
  | more step later ih =>
    intro _ _ _ _ _ _ rfl head checked
    rcases UnifiedStep.compose_cases step with collapsed | ⟨_, _, rfl⟩
    · have same := (BoxHeadStep.target collapsed checked).trans (BoxHeadStep.target head checked).symm
      cases later with
      | refl => exact same ▸ .refl _
      | more bad _ => exact (BoxHeadStep.terminal collapsed _ bad).elim
    · obtain ⟨_, replaced, agrees⟩ := UnifiedStep.preserve step checked
      exact ih rfl (BoxHeadStep.replay head checked replaced agrees) replaced

/-- From a checked box with a full wall, every finite contextual
branch can reach the same literal terminal reduct. -/
theorem FullKanRootStep.confluent_from {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {arity : Nat} {written : WrittenComposition scope arity}
    {cap target : Raw scope} {walls : (i : Fin arity) → Raw (written.sideScope i)}
    {input : Typed scope} (head : FullKanRootStep registry (.compose written cap walls) target)
    (checked : Elaborates registry (.compose written cap walls) input) :
    UnifiedTerminal registry target ∧
      ∀ {reached}, UnifiedSteps registry (.compose written cap walls) reached → UnifiedSteps registry reached target :=
  ⟨BoxHeadStep.terminal (.inl head), fun branch => BoxHeadStep.join_trace branch rfl (.inl head) checked⟩

/-- Any accepted box with a selected formed-type algorithm has one
literal terminal outcome, even if a full-face branch also applies. -/
theorem TypeKanRootStep.confluent_from {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {arity : Nat} {written : WrittenComposition scope arity}
    {cap target : Raw scope} {walls : (i : Fin arity) → Raw (written.sideScope i)}
    {input : Typed scope} (head : TypeKanRootStep registry (.compose written cap walls) target)
    (checked : Elaborates registry (.compose written cap walls) input) :
    UnifiedTerminal registry target ∧
      ∀ {reached}, UnifiedSteps registry (.compose written cap walls) reached → UnifiedSteps registry reached target :=
  ⟨BoxHeadStep.terminal (.inr head), fun branch => BoxHeadStep.join_trace branch rfl (.inr head) checked⟩

structure ReductionSelector {context : Presheaf.{0}} (scope : Telescope context count)
    (registry : Conversions) where
  next : (term : Raw scope) → Option {target : Raw scope // UnifiedStep registry term target}
  exhausted : ∀ term, (next term).isNone = true → UnifiedTerminal registry term

structure FinishedReduction {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) (term : Raw scope) where
  normal : Raw scope
  path : UnifiedSteps registry term normal
  terminal : UnifiedTerminal registry normal

/-- Run any complete one-step selector, retaining actual raw syntax
and the checked path from the input. -/
def normalizeWith {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} (selector : ReductionSelector scope registry) (term : Raw scope) :
    FinishedReduction registry term :=
  match chosen : selector.next term with
  | none => ⟨term, .refl _, selector.exhausted term (by rw [chosen]; rfl)⟩
  | some next =>
    let tail := normalizeWith selector next.val
    ⟨tail.normal, .more next.property tail.path, tail.terminal⟩
termination_by term.reductionSize
decreasing_by exact UnifiedStep.decreases next.property

theorem normalizeWith_recheck {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} (selector : ReductionSelector scope registry) {term : Raw scope}
    {input : Typed scope} (accepted : term.infer registry = some input) :
    ∃ output, (normalizeWith selector term).normal.infer registry = some output ∧
      input.inferredMember = output.inferredMember :=
  UnifiedSteps.recheck (normalizeWith selector term).path accepted

end Raw

namespace UnifiedReductionExample

open PresheafNat (terminal)
open DependentKan.NatRegression (ambient checker cap side)

private abbrev scope := Telescope.empty terminal

private noncomputable def exactTypes : Conversions where
  query {context} {before after} _ _ := by
    classical
    exact if same : before = after then some (same ▸ FibrantIso.identity before) else none

private def withFormation {context : Presheaf.{0}} {localScope : Telescope context count}
    {type : Small context} (form : Derivation context type) (input : TypedAt localScope type) :
    TypedAt localScope type :=
  ⟨input.member, .convert form (FibrantIso.identity _) input.derivation⟩

private theorem exact_conversion {context : Presheaf.{0}} {localScope : Telescope context count}
    {type : Small context} (form : Derivation context type) (input : TypedAt localScope type) :
    (⟨_, input⟩ : Typed localScope).coerceTo exactTypes form = some (withFormation form input) := by
  classical
  change (if same : type = type then some (same ▸ FibrantIso.identity type) else none).map _ = _
  rw [dite_eq_left rfl]
  rfl

private def supplied {context : Presheaf.{0}} {localScope : Telescope context count}
    {type : Small context} (form : Derivation context type) (member : Section type) :
    SelectedArgument exactTypes form (Raw.given (scope := localScope) form member) :=
  ⟨.given form member, withFormation form ⟨member, .supplied form member⟩,
    .given form member, exact_conversion form _⟩

private def box : WrittenComposition scope 1 := ⟨ambient, .given ambient, fun _ => .top, checker⟩
private def leaf : Raw scope := .given box.capFormation (cap 7)
private def delayedCap : Raw scope := .ascribe box.capFormation leaf
private def walls (i : Fin 1) : Raw (box.sideScope i) := .given (box.sideFormation i) (side 7 i)

private theorem accepted : ∃ input, Elaborates exactTypes (.compose box delayedCap walls) input := by
  let oldCap := supplied (localScope := scope) box.capFormation (cap 7)
  let sideReads := fun i => supplied (localScope := box.sideScope i) (box.sideFormation i) (side 7 i)
  have ready : box.boundary.test (withFormation box.capFormation oldCap.checked).member
      (fun i => (sideReads i).checked.member) = true := by rfl
  exact ⟨_, .compose box (.ascribe _ oldCap.read oldCap.chosen) (fun i => (sideReads i).read)
    (exact_conversion _ _) (fun i => (sideReads i).chosen) ready⟩

theorem contextual_cap_then_full_wall :
    ∃ target, Raw.UnifiedStep exactTypes (.compose box delayedCap walls) target ∧
      Raw.UnifiedStep exactTypes (.compose box delayedCap walls) (.compose box leaf walls) ∧
      Raw.UnifiedStep exactTypes (.compose box leaf walls) target ∧ Raw.UnifiedTerminal exactTypes target := by
  obtain ⟨input, checked⟩ := accepted
  have full : box.Full 0 := box.full_of_forced 0 rfl
  obtain ⟨target, head⟩ := Raw.FullKanRootStep.exists_at checked 0 full
  have inside : Raw.UnifiedStep exactTypes (.compose box delayedCap walls) (.compose box leaf walls) :=
    .composeCap box walls (.root (Raw.PrincipalStep.leaf
      (.ascribed box.capFormation (cap 7) box.capFormation (supplied _ _))))
  exact ⟨target, .root (Raw.PrincipalStep.kan head), inside, head.join_contextual inside checked,
    (head.confluent_from checked).1⟩

end UnifiedReductionExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
