import CubicalParameterLogicalReduction
import CubicalParameterPathReduction
import CubicalParameterKanReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw

/-- The principal computations of the annotated parameter grammar,
with operands in that same grammar at every nesting depth. -/
inductive PrincipalStep (registry : Conversions) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    ParameterRaw scope → ParameterRaw scope → Prop
  | ordinary {context : Presheaf.{0}} {scope : Telescope context count} {first next : ParameterRaw scope} :
      OrdinaryRootStep registry first next → PrincipalStep registry first next
  | path {context : Presheaf.{0}} {scope : Telescope context count} {first next : ParameterRaw scope} :
      PathRootStep first next → PrincipalStep registry first next
  | glue {context : Presheaf.{0}} {scope : Telescope context count} {first next : ParameterRaw scope} :
      GlueRootStep first next → PrincipalStep registry first next
  | russell {context : Presheaf.{0}} {scope : Telescope context count} {first next : ParameterRaw scope} :
      RussellCodeCut registry first next → PrincipalStep registry first next
  | kan {context : Presheaf.{0}} {scope : Telescope context count} {arity : Nat}
      {written : CodedComposition scope arity} {cap target : ParameterRaw scope}
      {walls : (i : Fin arity) → ParameterRaw (written.sideScope i)} :
      written.ParameterHeadStep registry cap walls target → PrincipalStep registry (.compose written cap walls) target
  | leaf {context : Presheaf.{0}} {scope : Telescope context count} {first next : ParameterRaw scope} :
      LeafRootStep registry first next → PrincipalStep registry first next

def principalRule (registry : Conversions) : RootRule := ⟨@PrincipalStep registry⟩

theorem principalRule_preserves (registry : Conversions) : CheckPreserving (principalRule registry) registry := by
  intro _ _ _ first next step input accepted
  cases step with
  | ordinary move => exact move.preserve accepted
  | path move => exact move.preserve accepted
  | glue move => exact move.preserve accepted
  | russell move => exact move.preserve accepted
  | kan move =>
    obtain ⟨output, checked, same⟩ := move.recheck ((infer_iff _ _ _).mpr accepted)
    exact ⟨output, infer_sound checked, same⟩
  | leaf move => exact move.preserve accepted

theorem principalRule_decreases (registry : Conversions) : RootDecreasing (principalRule registry) := by
  intro _ _ _ first next step
  cases step with
  | ordinary move => cases move <;> simp only [instantiateTerm, reductionSize] <;> omega
  | path move =>
    cases move with
    | inferredBeta body position =>
      simp only [instantiatePosition, reductionSize]
      omega
    | declaredBeta written lower upper body position =>
      have positive := lower.reductionSize_pos
      simp only [instantiatePosition, reductionSize]
      omega
    | endpoint written lower upper body position side selected =>
      cases side <;> simp only [declaredEndpoint, reductionSize] <;> omega
  | glue move => cases move <;> simp only [reductionSize] <;> omega
  | russell move =>
    cases move with
    | selected formed meaning witness value code found =>
      have positive := witness.reductionSize_pos
      simp only [reductionSize]
      omega
  | kan move =>
    cases move <;> simp only [reductionSize] <;> rename_i cap _ _ _ _ <;> have := reductionSize_pos cap <;> omega
  | leaf move => cases move <;> simp only [reductionSize] <;> omega

abbrev UnifiedStep {context : Presheaf.{0}} {scope : Telescope context count} (registry : Conversions) :
    ParameterRaw scope → ParameterRaw scope → Prop := ContextStep (principalRule registry)

abbrev UnifiedSteps {context : Presheaf.{0}} {scope : Telescope context count} (registry : Conversions) :
    ParameterRaw scope → ParameterRaw scope → Prop := ContextSteps (principalRule registry)

abbrev UnifiedTerminal {context : Presheaf.{0}} {scope : Telescope context count} (registry : Conversions) :
    ParameterRaw scope → Prop := Terminal (principalRule registry)

theorem UnifiedStep.preserve {context : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}
    {first next : ParameterRaw scope} (step : UnifiedStep registry first next) {input : Typed scope}
    (accepted : ParameterElaborates registry first input) :
    ∃ output, ParameterElaborates registry next output ∧ input.inferredMember = output.inferredMember :=
  ContextStep.preserve step (principalRule_preserves registry) accepted

theorem UnifiedSteps.recheck {context : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}
    {first next : ParameterRaw scope} (steps : UnifiedSteps registry first next) {input : Typed scope}
    (accepted : first.infer registry = some input) :
    ∃ output, next.infer registry = some output ∧ input.inferredMember = output.inferredMember :=
  ContextSteps.recheck steps (principalRule_preserves registry) accepted

theorem unified_stronglyNormalizing {context : Presheaf.{0}} (scope : Telescope context count)
    (registry : Conversions) : WellFounded (fun next first : ParameterRaw scope => UnifiedStep registry first next) :=
  ContextStep.stronglyNormalizing (principalRule_decreases registry)

theorem given_terminal {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) {type : ScheduledRussellProducts.Small context}
    (formed : FormationCompiler.Derivation context type) (member : Section type) :
    UnifiedTerminal registry (.given (scope := scope) formed member) := by
  intro _ step
  cases step with
  | root head =>
    change PrincipalStep _ _ _ at head
    cases head <;> rename_i move <;> cases move

private theorem head_terminal {context : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}
    {arity : Nat} {written : CodedComposition scope arity} {cap target : ParameterRaw scope}
    {walls : (i : Fin arity) → ParameterRaw (written.sideScope i)}
    (step : written.ParameterHeadStep registry cap walls target) : UnifiedTerminal registry target := by
  cases step <;> exact given_terminal registry _ _

private theorem UnifiedStep.compose_cases {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {arity : Nat} {written : CodedComposition scope arity} {cap next : ParameterRaw scope}
    {walls : (i : Fin arity) → ParameterRaw (written.sideScope i)}
    (step : UnifiedStep registry (.compose written cap walls) next) :
    written.ParameterHeadStep registry cap walls next ∨
      ∃ newCap newWalls, next = .compose written newCap newWalls := by
  cases step with
  | root head =>
    change PrincipalStep _ _ _ at head
    cases head with
    | ordinary move => cases move
    | path move => cases move
    | glue move => cases move
    | russell move => cases move
    | kan move => exact .inl move
    | leaf move => cases move
  | composeCap _ _ move => exact .inr ⟨_, walls, rfl⟩
  | composeWall _ _ index move others => exact .inr ⟨cap, _, rfl⟩

private theorem join_kan_trace {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source final : ParameterRaw scope}
    (branch : UnifiedSteps registry source final) :
    ∀ {arity} {written : CodedComposition scope arity} {cap : ParameterRaw scope}
      {walls : (i : Fin arity) → ParameterRaw (written.sideScope i)} {target : ParameterRaw scope} {input : Typed scope},
      source = .compose written cap walls →
      written.ParameterHeadStep registry cap walls target →
      ParameterElaborates registry (.compose written cap walls) input →
      UnifiedSteps registry final target := by
  induction branch with
  | refl =>
    intro _ _ _ _ _ _ rfl head _
    exact .single (.root (.kan head))
  | more step later ih =>
    intro _ _ _ _ _ _ rfl head checked
    rcases UnifiedStep.compose_cases step with collapsed | ⟨_, _, rfl⟩
    · have accepted := (infer_iff _ _ _).mpr checked
      have same := collapsed.unique_target head accepted
      cases later with
      | refl => exact same ▸ .refl _
      | more bad _ => exact (head_terminal collapsed _ bad).elim
    · obtain ⟨_, replaced, agrees⟩ := UnifiedStep.preserve step checked
      have before := (infer_iff _ _ _).mpr checked
      have after := (infer_iff _ _ _).mpr replaced
      exact ih rfl (head.replay before after agrees) replaced



/-- Once a checked Kan head is available, every contextual branch
joins its same literal terminal term, including reductions under walls. -/
theorem kan_confluent_from {context : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}
    {arity : Nat} {written : CodedComposition scope arity} {cap target : ParameterRaw scope}
    {walls : (i : Fin arity) → ParameterRaw (written.sideScope i)} {input : Typed scope}
    (head : written.ParameterHeadStep registry cap walls target)
    (accepted : (.compose written cap walls : ParameterRaw scope).infer registry = some input) :
    UnifiedTerminal registry target ∧
      ∀ {reached}, UnifiedSteps registry (.compose written cap walls) reached → UnifiedSteps registry reached target :=
  ⟨head_terminal head, fun branch => join_kan_trace branch rfl head (infer_sound accepted)⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw
