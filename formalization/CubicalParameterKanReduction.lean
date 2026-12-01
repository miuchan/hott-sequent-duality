import CubicalParameterLogicalReduction
import CubicalRawGeometryReduction
import CubicalRawPathReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open BoundSides (CubeSub)
open DependentPaths (endpointSite generic_endpoint)
open FormationCompiler (Comparison Derivation)
open MixedSubstitution (TermField)
open ScheduledRussellProducts (Small)

namespace ParameterSelectedArgument

variable {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}

theorem replay {registry : Conversions} {form : Derivation context type} {raw next : ParameterRaw scope}
    (argument : ParameterSelectedArgument registry form raw) {value : Typed scope}
    (read : ParameterElaborates registry next value)
    (same : argument.inferred.inferredMember = value.inferredMember) :
    ∃ replacement : ParameterSelectedArgument registry form next, argument.checked.member = replacement.checked.member := by
  obtain ⟨replacement, chosen, keeps⟩ := Typed.replayConversion same argument.chosen
  exact ⟨⟨value, replacement, read, chosen⟩, TypedAt.observed_member_eq keeps⟩

end ParameterSelectedArgument

namespace ParameterRaw

/-- A successful operand change is compared at the same formation and
section. The nested checking derivation can change. -/
def KeepsReading {context : Presheaf.{0}} {scope : Telescope context count} (registry : Conversions)
    (first next : ParameterRaw scope) : Prop :=
  ∀ {before : Typed scope}, ParameterElaborates registry first before →
    ∃ after, ParameterElaborates registry next after ∧ before.inferredMember = after.inferredMember

theorem KeepsReading.refl {context : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}
    (term : ParameterRaw scope) : KeepsReading registry term term :=
  fun read => ⟨_, read, rfl⟩

end ParameterRaw

namespace CodedComposition

variable {context : Presheaf.{0}} {scope : Telescope context count} {arity : Nat}
variable (written : CodedComposition scope arity)

structure ParameterInputs (registry : Conversions) (cap : ParameterRaw scope)
    (walls : (index : Fin arity) → ParameterRaw (written.sideScope index)) where
  capRead : ParameterSelectedArgument registry written.capFormation cap
  wallReads : ∀ index, ParameterSelectedArgument registry (written.sideFormation index) (walls index)
  checked : written.boundary.test capRead.checked.member (fun index => (wallReads index).checked.member) = true

def parameterCheck (registry : Conversions) (cap : ParameterRaw scope)
    (walls : (index : Fin arity) → ParameterRaw (written.sideScope index)) :
    Option (written.ParameterInputs registry cap walls) := do
  let lower ← ParameterSelectedArgument.select registry written.capFormation cap
  let sides ← allTable (fun index => ParameterSelectedArgument.select registry (written.sideFormation index) (walls index))
  if valid : written.boundary.test lower.checked.member (fun index => (sides index).checked.member) = true then
    some ⟨lower, sides, valid⟩
  else none

namespace ParameterInputs

variable {written : CodedComposition scope arity} {registry : Conversions}
variable {cap : ParameterRaw scope} {walls : (index : Fin arity) → ParameterRaw (written.sideScope index)}
variable (input : written.ParameterInputs registry cap walls)

abbrev valid : DependentKan.Valid written.faces input.capRead.checked.member
    (fun index => (input.wallReads index).checked.member) :=
  (written.boundary.exact _ _).mp input.checked

def result : Typed scope :=
  written.result input.capRead.checked (fun index => (input.wallReads index).checked) input.checked

theorem reads : ParameterElaborates registry (.compose written cap walls) input.result :=
  .compose written input.capRead.read (fun index => (input.wallReads index).read)
    input.capRead.chosen (fun index => (input.wallReads index).chosen) input.checked

theorem check_complete : written.parameterCheck registry cap walls = some input := by
  unfold parameterCheck
  rw [input.capRead.select_complete]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [allTable_complete _ input.wallReads (fun index => (input.wallReads index).select_complete),
    Option.bind_some, dite_eq_left input.checked]

private theorem section_same {type : Small context} {first next : Section type}
    (same : first.member = next.member) : first = next := by
  cases first
  cases next
  cases same
  rfl

private def computedField (kernel : KanKernel written.ambient) : TermField written.ambient (endpointSite context true) where
  member :=
    { apply := fun site => kernel.run (DependentKan.box input.valid site) (DependentKan.boxAllowed input.valid site)
      natural := fun site sub => by
        rw [kernel.exact, kernel.exact]
        exact (written.ambient.kan.natural (DependentKan.box input.valid site) _ sub).trans
          (written.ambient.kan.compose_equal (DependentKan.box_pull input.valid site sub) _ _) }
  indexed site := (kernel.atUpper (DependentKan.box input.valid site) _).trans (generic_endpoint context site true)

def computed (kernel : KanKernel written.ambient) : Section written.resultType :=
  Section.recover (Comparison.canonical written.ambient (endpointSite context true)) (input.computedField kernel)

theorem computed_exact (kernel : KanKernel written.ambient) : input.computed kernel = input.result.checked.member := by
  have same : DependentKan.compose input.valid = input.computed kernel := by
    apply section_same
    apply Section.recover_unique (Comparison.canonical written.ambient (endpointSite context true))
    intro d site
    exact (DependentKan.compose_exact input.valid site).trans (kernel.exact _ _).symm
  exact same.symm

private theorem result_same {newCap : ParameterRaw scope} {newWalls : (index : Fin arity) → ParameterRaw (written.sideScope index)}
    (replacement : written.ParameterInputs registry newCap newWalls)
    (capSame : input.capRead.checked.member = replacement.capRead.checked.member)
    (wallSame : (fun i => (input.wallReads i).checked.member) = fun i => (replacement.wallReads i).checked.member) :
    input.result = replacement.result := by
  let build := fun (cap : Section written.capType) (walls : DependentKan.Sides written.faces written.ambient)
      (valid : DependentKan.Valid written.faces cap walls) =>
    Typed.given (scope := scope) written.resultFormation (DependentKan.compose valid)
  have agrees {left right : Section written.capType} {leftWalls rightWalls : DependentKan.Sides written.faces written.ambient}
      (caps : left = right) (sides : leftWalls = rightWalls)
      (checkedLeft : DependentKan.Valid written.faces left leftWalls)
      (checkedRight : DependentKan.Valid written.faces right rightWalls) :
      build left leftWalls checkedLeft = build right rightWalls checkedRight := by
    cases caps
    cases sides
    rfl
  exact agrees capSame wallSame input.valid replacement.valid

/-- Rebuild the whole checked box from the nested operand readings.
The original face-boundary test remains true because its sections are unchanged. -/
theorem replay_operands {newCap : ParameterRaw scope} {newWalls : (index : Fin arity) → ParameterRaw (written.sideScope index)}
    (capMoves : ParameterRaw.KeepsReading registry cap newCap)
    (wallMoves : ∀ index, ParameterRaw.KeepsReading registry (walls index) (newWalls index)) :
    ∃ replacement : written.ParameterInputs registry newCap newWalls, input.result = replacement.result := by
  obtain ⟨_, capRead, keepsCap⟩ := capMoves input.capRead.read
  obtain ⟨checkedCap, capSame⟩ := input.capRead.replay capRead keepsCap
  have updated (index : Fin arity) :
      ∃ row : ParameterSelectedArgument registry (written.sideFormation index) (newWalls index),
        (input.wallReads index).checked.member = row.checked.member := by
    obtain ⟨_, read, same⟩ := wallMoves index (input.wallReads index).read
    exact (input.wallReads index).replay read same
  let checkedWalls index := Classical.choose (updated index)
  have wallSame : (fun index => (input.wallReads index).checked.member) =
      fun index => (checkedWalls index).checked.member :=
    funext fun index => Classical.choose_spec (updated index)
  have valid : written.boundary.test checkedCap.checked.member (fun index => (checkedWalls index).checked.member) = true :=
    capSame ▸ wallSame ▸ input.checked
  let replacement : written.ParameterInputs registry newCap newWalls := ⟨checkedCap, checkedWalls, valid⟩
  exact ⟨replacement, input.result_same replacement capSame wallSame⟩

end ParameterInputs

theorem parameter_infer_exact (registry : Conversions) (cap : ParameterRaw scope)
    (walls : (index : Fin arity) → ParameterRaw (written.sideScope index)) (out : Typed scope) :
    (ParameterRaw.compose written cap walls).infer registry = some out ↔
      ∃ input : written.ParameterInputs registry cap walls, input.result = out := by
  constructor
  · intro accepted
    have read := ParameterRaw.infer_sound accepted
    cases read with
    | compose written capRead wallReads capFits wallFits checked =>
      exact ⟨⟨⟨_, _, capRead, capFits⟩, fun index => ⟨_, _, wallReads index, wallFits index⟩, checked⟩, rfl⟩
  · rintro ⟨input, rfl⟩
    exact (ParameterRaw.infer_iff registry _ _).mpr input.reads

theorem parameterCheck_infer (registry : Conversions) (cap : ParameterRaw scope)
    (walls : (index : Fin arity) → ParameterRaw (written.sideScope index)) :
    (written.parameterCheck registry cap walls).map ParameterInputs.result =
      (ParameterRaw.compose written cap walls).infer registry := by
  cases found : written.parameterCheck registry cap walls with
  | none =>
    cases accepted : (ParameterRaw.compose written cap walls).infer registry with
    | none => rfl
    | some result =>
      obtain ⟨input, _⟩ := (written.parameter_infer_exact registry cap walls result).mp accepted
      rw [input.check_complete] at found
      contradiction
  | some input =>
    exact ((written.parameter_infer_exact registry cap walls input.result).mpr ⟨input, rfl⟩).symm

theorem parameter_recheck_operands {registry : Conversions} {cap newCap : ParameterRaw scope}
    {walls newWalls : (index : Fin arity) → ParameterRaw (written.sideScope index)}
    (capMoves : ParameterRaw.KeepsReading registry cap newCap)
    (wallMoves : ∀ index, ParameterRaw.KeepsReading registry (walls index) (newWalls index))
    {before : Typed scope} (accepted : (ParameterRaw.compose written cap walls).infer registry = some before) :
    (ParameterRaw.compose written newCap newWalls).infer registry = some before := by
  obtain ⟨input, exactBefore⟩ := (written.parameter_infer_exact registry cap walls before).mp accepted
  obtain ⟨replacement, exactReplacement⟩ := input.replay_operands capMoves wallMoves
  exact (written.parameter_infer_exact registry newCap newWalls before).mpr
    ⟨replacement, exactReplacement.symm.trans exactBefore⟩

/-- Both principal contractions use the checked cap and complete wall
terms of the actual nested syntax. -/
inductive ParameterHeadStep (registry : Conversions) (cap : ParameterRaw scope)
    (walls : (index : Fin arity) → ParameterRaw (written.sideScope index)) : ParameterRaw scope → Prop
  | typed (input : written.ParameterInputs registry cap walls)
      (kernel : KanKernel written.ambient) (choice : selectKanKernel written.formed = some kernel) :
      ParameterHeadStep registry cap walls (.given written.resultFormation (input.computed kernel))
  | full (input : written.ParameterInputs registry cap walls) (index : Fin arity) (full : written.Full index) :
      ParameterHeadStep registry cap walls
        (.given written.resultFormation (written.upperWall index full (input.wallReads index).checked.member))

def reduceParameterKernel (registry : Conversions) (cap : ParameterRaw scope)
    (walls : (index : Fin arity) → ParameterRaw (written.sideScope index)) : Option (ParameterRaw scope) := do
  let input ← written.parameterCheck registry cap walls
  match selectKanKernel written.formed with
  | none => none
  | some kernel => some (.given written.resultFormation (input.computed kernel))

def reduceParameterFull (registry : Conversions) (cap : ParameterRaw scope)
    (walls : (index : Fin arity) → ParameterRaw (written.sideScope index))
    (index : Fin arity) (full : written.Full index) : Option (ParameterRaw scope) := do
  let input ← written.parameterCheck registry cap walls
  return .given written.resultFormation (written.upperWall index full (input.wallReads index).checked.member)

theorem reduceParameterKernel_sound {registry : Conversions} {cap : ParameterRaw scope}
    {walls : (index : Fin arity) → ParameterRaw (written.sideScope index)} {out : ParameterRaw scope}
    (computed : written.reduceParameterKernel registry cap walls = some out) :
    written.ParameterHeadStep registry cap walls out := by
  unfold reduceParameterKernel at computed
  obtain ⟨input, _, result⟩ := Option.bind_eq_some_iff.mp computed
  cases chosen : selectKanKernel written.formed with
  | none => simp [chosen] at result
  | some kernel =>
    rw [chosen] at result
    cases Option.some.inj result
    exact .typed input kernel chosen

theorem reduceParameterFull_sound {registry : Conversions} {cap : ParameterRaw scope}
    {walls : (index : Fin arity) → ParameterRaw (written.sideScope index)} {out : ParameterRaw scope}
    {index : Fin arity} {full : written.Full index}
    (computed : written.reduceParameterFull registry cap walls index full = some out) :
    written.ParameterHeadStep registry cap walls out := by
  unfold reduceParameterFull at computed
  obtain ⟨input, _, result⟩ := Option.bind_eq_some_iff.mp computed
  cases Option.some.inj result
  exact .full input index full

namespace ParameterHeadStep

variable {written : CodedComposition scope arity} {registry : Conversions}
variable {cap : ParameterRaw scope} {walls : (index : Fin arity) → ParameterRaw (written.sideScope index)}
variable {next : ParameterRaw scope} {before : Typed scope}

theorem accepted (step : written.ParameterHeadStep registry cap walls next) :
    ∃ before, (ParameterRaw.compose written cap walls).infer registry = some before := by
  cases step with
  | typed input _ _ => exact ⟨input.result, (written.parameter_infer_exact registry cap walls _).mpr ⟨input, rfl⟩⟩
  | full input _ _ => exact ⟨input.result, (written.parameter_infer_exact registry cap walls _).mpr ⟨input, rfl⟩⟩

theorem target (step : written.ParameterHeadStep registry cap walls next)
    (accepted : (ParameterRaw.compose written cap walls).infer registry = some before) :
    next = .given before.inferredMember.formation before.inferredMember.member := by
  cases step with
  | typed input kernel choice =>
    have observed := (written.parameter_infer_exact registry cap walls input.result).mpr ⟨input, rfl⟩
    have same := Option.some.inj (observed.symm.trans accepted)
    rw [← same, input.computed_exact kernel]
    rfl
  | full input index full =>
    have observed := (written.parameter_infer_exact registry cap walls input.result).mpr ⟨input, rfl⟩
    have same := Option.some.inj (observed.symm.trans accepted)
    rw [← same, ← written.compose_full input.valid index full]
    rfl

theorem recheck (step : written.ParameterHeadStep registry cap walls next)
    (accepted : (ParameterRaw.compose written cap walls).infer registry = some before) :
    ∃ after, next.infer registry = some after ∧ before.inferredMember = after.inferredMember := by
  rw [step.target accepted]
  exact ⟨.given before.inferredMember.formation before.inferredMember.member, rfl, rfl⟩

theorem unique_target {left right : ParameterRaw scope}
    (first : written.ParameterHeadStep registry cap walls left)
    (second : written.ParameterHeadStep registry cap walls right)
    (accepted : (ParameterRaw.compose written cap walls).infer registry = some before) : left = right :=
  (first.target accepted).trans (second.target accepted).symm

theorem replay {newCap : ParameterRaw scope} {newWalls : (index : Fin arity) → ParameterRaw (written.sideScope index)}
    {changed : Typed scope} (step : written.ParameterHeadStep registry cap walls next)
    (accepted : (ParameterRaw.compose written cap walls).infer registry = some before)
    (changedAccepted : (ParameterRaw.compose written newCap newWalls).infer registry = some changed)
    (same : before.inferredMember = changed.inferredMember) :
    written.ParameterHeadStep registry newCap newWalls next := by
  have oldTarget := step.target accepted
  obtain ⟨newInputs, _⟩ := (written.parameter_infer_exact registry newCap newWalls changed).mp changedAccepted
  have transport {other : ParameterRaw scope} (now : written.ParameterHeadStep registry newCap newWalls other) :
      written.ParameterHeadStep registry newCap newWalls next := by
    have newTarget := now.target changedAccepted
    have sameLeaf := congrArg (fun member : InferredMember context =>
      ParameterRaw.given (scope := scope) member.formation member.member) same
    exact (newTarget.trans (sameLeaf.symm.trans oldTarget.symm)) ▸ now
  cases step with
  | typed _ kernel choice => exact transport (.typed newInputs kernel choice)
  | full _ index full => exact transport (.full newInputs index full)

theorem replay_operands {newCap : ParameterRaw scope}
    {newWalls : (index : Fin arity) → ParameterRaw (written.sideScope index)}
    (capMoves : ParameterRaw.KeepsReading registry cap newCap)
    (wallMoves : ∀ index, ParameterRaw.KeepsReading registry (walls index) (newWalls index))
    (step : written.ParameterHeadStep registry cap walls next) :
    written.ParameterHeadStep registry newCap newWalls next := by
  obtain ⟨before, original⟩ := step.accepted
  exact step.replay original (written.parameter_recheck_operands capMoves wallMoves original) rfl

end ParameterHeadStep

/-- When both root contractions are available, their executable reductions
produce the identical typed leaf. -/
theorem kernel_full_same {registry : Conversions} {cap : ParameterRaw scope}
    {walls : (index : Fin arity) → ParameterRaw (written.sideScope index)} {before : Typed scope}
    (accepted : (ParameterRaw.compose written cap walls).infer registry = some before)
    {kernel : KanKernel written.ambient} (choice : selectKanKernel written.formed = some kernel)
    (index : Fin arity) (full : written.Full index) :
    written.reduceParameterKernel registry cap walls =
      some (.given before.inferredMember.formation before.inferredMember.member) ∧
    written.reduceParameterFull registry cap walls index full =
      some (.given before.inferredMember.formation before.inferredMember.member) := by
  obtain ⟨input, _⟩ := (written.parameter_infer_exact registry cap walls before).mp accepted
  have typed := (ParameterHeadStep.typed input kernel choice).target accepted
  have whole := (ParameterHeadStep.full input index full).target accepted
  constructor
  · unfold reduceParameterKernel
    rw [input.check_complete]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [choice]
    exact congrArg some typed
  · unfold reduceParameterFull
    rw [input.check_complete]
    simp only [Option.bind_eq_bind, Option.bind_some]
    exact congrArg some whole

end CodedComposition

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
