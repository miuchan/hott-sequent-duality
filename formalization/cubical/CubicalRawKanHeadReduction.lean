import CubicalRawPathGlueKernels
import CubicalRawKanProductKernels

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison Derivation)
open DependentPaths (endpointSite generic_endpoint)
open MixedSubstitution (TermField)

/-- Dispatch on the formed annotation. A pull changes the actual box
and its result index, so it carries the selected algorithm with it. -/
def selectKanKernel : {context : Presheaf.{0}} → {type : Small context} →
    Derivation context type → Option (KanKernel type)
  | _, _, .pi (domain := domain) (codomain := codomain) _ _ => some (KanKernel.pi domain codomain)
  | _, _, .sigma (domain := domain) (codomain := codomain) _ _ => some (KanKernel.sigma domain codomain)
  | _, _, .path (ambient := family) _ data => some (KanKernel.path family data)
  | _, _, .glue (input := input) _ _ extension => some (KanKernel.glue input extension)
  | _, _, .pull before change => (selectKanKernel before).map (fun kernel => kernel.pull change)
  | _, _, .given _ | _, _, .universeTerm _ => none

namespace SelectedArgument

variable {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}

def select (registry : Conversions) (form : Derivation context type) (raw : Raw scope) :
    Option (SelectedArgument registry form raw) :=
  match read : raw.infer registry with
  | none => none
  | some inferred =>
    match fits : inferred.coerceTo registry form with
    | none => none
    | some checked => some ⟨inferred, checked, Raw.infer_sound read, fits⟩

theorem select_complete {registry : Conversions} {form : Derivation context type} {raw : Raw scope}
    (actual : SelectedArgument registry form raw) : select registry form raw = some actual := by
  cases actual with
  | mk inferred checked read fits =>
    have found := (Raw.infer_iff registry raw inferred).mpr read
    unfold select
    split
    · rename_i missing
      rw [found] at missing
      contradiction
    · rename_i seen received
      cases Option.some.inj (received.symm.trans found)
      split
      · rename_i missing
        rw [fits] at missing
        contradiction
      · rename_i kept accepted
        cases Option.some.inj (accepted.symm.trans fits)
        rfl

end SelectedArgument

namespace WrittenComposition

variable {context : Presheaf.{0}} {scope : Telescope context count} {arity : Nat}

structure Inputs (registry : Conversions) (written : WrittenComposition scope arity) (cap : Raw scope)
    (walls : (i : Fin arity) → Raw (written.sideScope i)) where
  lower : SelectedArgument registry written.capFormation cap
  side : (i : Fin arity) → SelectedArgument registry (written.sideFormation i) (walls i)
  ready : written.boundary.test lower.checked.member (fun i => (side i).checked.member) = true

def checkInputs (registry : Conversions) (written : WrittenComposition scope arity) (cap : Raw scope)
    (walls : (i : Fin arity) → Raw (written.sideScope i)) : Option (Inputs registry written cap walls) := do
  let lower ← SelectedArgument.select registry written.capFormation cap
  let side ← allTable (fun i => SelectedArgument.select registry (written.sideFormation i) (walls i))
  if ready : written.boundary.test lower.checked.member (fun i => (side i).checked.member) = true then
    some ⟨lower, side, ready⟩
  else none

namespace Inputs

variable {registry : Conversions} {written : WrittenComposition scope arity} {cap : Raw scope}
  {walls : (i : Fin arity) → Raw (written.sideScope i)} (input : Inputs registry written cap walls)

theorem check_complete : checkInputs registry written cap walls = some input := by
  unfold checkInputs
  rw [input.lower.select_complete]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [allTable_complete _ input.side (fun i => (input.side i).select_complete), Option.bind_some,
    dite_eq_left input.ready]

def elaborate : Typed scope :=
  Typed.nativeCompose written input.lower.checked (fun i => (input.side i).checked) input.ready

theorem elaborates : Elaborates registry (.compose written cap walls) input.elaborate :=
  .compose written input.lower.read (fun i => (input.side i).read)
    input.lower.chosen (fun i => (input.side i).chosen) input.ready

theorem exists_of_elaborates {output : Typed scope} (accepted : Elaborates registry (.compose written cap walls) output) :
    ∃ input : Inputs registry written cap walls, input.elaborate = output := by
  cases accepted with
  | compose _ capRead sideReads capFits sidesFit ready =>
    exact ⟨⟨⟨_, _, capRead, capFits⟩, fun i => ⟨_, _, sideReads i, sidesFit i⟩, ready⟩, rfl⟩

abbrev valid : DependentKan.Valid written.faces input.lower.checked.member (fun i => (input.side i).checked.member) :=
  (written.boundary.exact _ _).mp input.ready

private def outputField (kernel : KanKernel written.ambient) : TermField written.ambient (endpointSite context true) where
  member :=
    { apply := fun site => kernel.run (DependentKan.box input.valid site) (DependentKan.boxAllowed input.valid site)
      natural := fun site sub => by
        rw [kernel.exact, kernel.exact]
        exact (written.ambient.kan.natural (DependentKan.box input.valid site) _ sub).trans
          (written.ambient.kan.compose_equal (DependentKan.box_pull input.valid site sub) _ _)}
  indexed site :=
    (kernel.atUpper (DependentKan.box input.valid site) _).trans (generic_endpoint context site true)

def value (kernel : KanKernel written.ambient) : Section written.resultType :=
  Section.recover (Comparison.canonical written.ambient (endpointSite context true)) (input.outputField kernel)

theorem value_exact (kernel : KanKernel written.ambient) : input.value kernel = input.elaborate.checked.member := by
  have same : (DependentKan.compose input.valid).member = (input.value kernel).member := by
    apply Section.recover_unique (Comparison.canonical written.ambient (endpointSite context true))
    intro d site
    exact (DependentKan.compose_exact input.valid site).trans (kernel.exact _ _).symm
  change input.value kernel = DependentKan.compose input.valid
  generalize DependentKan.compose input.valid = original at *
  generalize input.value kernel = computed at *
  cases original
  cases computed
  cases same
  rfl

end Inputs

end WrittenComposition

namespace Raw

inductive TypeKanRootStep (registry : Conversions) : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → Raw scope → Raw scope → Prop
  | compute {context : Presheaf.{0}} {scope : Telescope context count} {arity : Nat}
      (written : WrittenComposition scope arity) (cap : Raw scope) (walls : (i : Fin arity) → Raw (written.sideScope i))
      (kernel : KanKernel written.ambient) (head : selectKanKernel written.formed = some kernel)
      (input : written.Inputs registry cap walls) :
      TypeKanRootStep registry (.compose written cap walls) (.given written.resultFormation (input.value kernel))

/-- Run the structurally selected kernel on the original checked cap
and every whole wall. The output is written at the exact upper type. -/
def computeTypeKan {context : Presheaf.{0}} {scope : Telescope context count} {arity : Nat}
    (registry : Conversions) (written : WrittenComposition scope arity) (cap : Raw scope)
    (walls : (i : Fin arity) → Raw (written.sideScope i)) : Option (Raw scope) :=
  match selectKanKernel written.formed with
  | none => none
  | some kernel => (written.checkInputs registry cap walls).map
    (fun input => .given written.resultFormation (input.value kernel))

theorem computeTypeKan_iff {context : Presheaf.{0}} {scope : Telescope context count} {arity : Nat}
    (registry : Conversions) (written : WrittenComposition scope arity) (cap target : Raw scope)
    (walls : (i : Fin arity) → Raw (written.sideScope i)) :
    computeTypeKan registry written cap walls = some target ↔
      TypeKanRootStep registry (.compose written cap walls) target := by
  unfold computeTypeKan
  constructor
  · intro read
    cases chosen : selectKanKernel written.formed with
    | none => simp only [chosen] at read; cases read
    | some kernel =>
      simp only [chosen] at read
      obtain ⟨input, _, rfl⟩ := Option.map_eq_some_iff.mp read
      exact .compute written cap walls kernel chosen input
  · intro step
    cases step with
    | compute _ _ _ kernel head input =>
      simp only [head, input.check_complete, Option.map_some]

theorem TypeKanRootStep.exists_at {context : Presheaf.{0}} {scope : Telescope context count} {arity : Nat}
    {registry : Conversions} {written : WrittenComposition scope arity} {cap : Raw scope}
    {walls : (i : Fin arity) → Raw (written.sideScope i)} {out : Typed scope}
    (accepted : Elaborates registry (.compose written cap walls) out)
    {kernel : KanKernel written.ambient} (head : selectKanKernel written.formed = some kernel) :
    ∃ next, TypeKanRootStep registry (.compose written cap walls) next := by
  obtain ⟨input, _⟩ := WrittenComposition.Inputs.exists_of_elaborates accepted
  exact ⟨_, .compute written cap walls kernel head input⟩

theorem computeTypeKan_accepted {context : Presheaf.{0}} {scope : Telescope context count} {arity : Nat}
    (registry : Conversions) (written : WrittenComposition scope arity) (cap : Raw scope)
    (walls : (i : Fin arity) → Raw (written.sideScope i)) :
    (computeTypeKan registry written cap walls).isSome = true ↔
      ((Raw.compose written cap walls).infer registry).isSome = true ∧
        (selectKanKernel written.formed).isSome = true := by
  simp only [Option.isSome_iff_exists]
  constructor
  · rintro ⟨target, read⟩
    have step := (computeTypeKan_iff registry written cap target walls).mp read
    cases step with
    | compute _ _ _ kernel head input =>
      exact ⟨⟨input.elaborate, (infer_iff _ _ _).mpr input.elaborates⟩, ⟨kernel, head⟩⟩
  · rintro ⟨⟨input, accepted⟩, ⟨kernel, head⟩⟩
    obtain ⟨target, step⟩ := TypeKanRootStep.exists_at (infer_sound accepted) head
    exact ⟨target, (computeTypeKan_iff registry written cap target walls).mpr step⟩

theorem TypeKanRootStep.preserve {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {first next : Raw scope} (step : TypeKanRootStep registry first next)
    {output : Typed scope} (accepted : Elaborates registry first output) :
    ∃ result, Elaborates registry next result ∧ output.inferredMember = result.inferredMember := by
  cases step with
  | compute written cap walls kernel head input =>
    have reading := input.elaborates.unique accepted
    refine ⟨_, .given _ _, ?_⟩
    rw [← reading, input.value_exact]
    rfl

theorem computeTypeKan_recheck {context : Presheaf.{0}} {scope : Telescope context count} {arity : Nat}
    {registry : Conversions} {written : WrittenComposition scope arity} {cap target : Raw scope}
    {walls : (i : Fin arity) → Raw (written.sideScope i)}
    (computed : computeTypeKan registry written cap walls = some target) {input : Typed scope}
    (accepted : (Raw.compose written cap walls).infer registry = some input) :
    ∃ output, target.infer registry = some output ∧ input.inferredMember = output.inferredMember := by
  have step := (computeTypeKan_iff registry written cap target walls).mp computed
  obtain ⟨output, read, same⟩ := step.preserve (infer_sound accepted)
  exact ⟨output, (infer_iff _ _ _).mpr read, same⟩

theorem TypeKanRootStep.target {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {first next : Raw scope} (step : TypeKanRootStep registry first next)
    {output : Typed scope} (accepted : Elaborates registry first output) :
    next = .given output.inferredMember.formation output.inferredMember.member := by
  cases step with
  | compute written cap walls kernel head input =>
    have reading := input.elaborates.unique accepted
    rw [← reading, input.value_exact]
    rfl

theorem TypeKanRootStep.replay_box {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {arity : Nat} {written : WrittenComposition scope arity}
    {cap newCap target : Raw scope} {walls newWalls : (i : Fin arity) → Raw (written.sideScope i)}
    {first next : Typed scope} (head : TypeKanRootStep registry (.compose written cap walls) target)
    (old : Elaborates registry (.compose written cap walls) first)
    (replacement : Elaborates registry (.compose written newCap newWalls) next)
    (same : first.inferredMember = next.inferredMember) :
    TypeKanRootStep registry (.compose written newCap newWalls) target := by
  have original := head.target old
  cases head with
  | compute _ _ _ _ selected _ =>
    obtain ⟨result, move⟩ := TypeKanRootStep.exists_at replacement selected
    have sameLeaf := congrArg (fun seen : InferredMember context =>
      Raw.given (scope := scope) seen.formation seen.member) same
    have equal := (move.target replacement).trans (sameLeaf.symm.trans original.symm)
    exact equal ▸ move

end Raw

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
