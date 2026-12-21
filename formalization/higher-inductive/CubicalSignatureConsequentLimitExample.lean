import CubicalSignatureConsequentModelLimits
import CubicalSignatureSymmetricGuards
import CubicalSignatureVaryingInfinitary

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ConsequentLimitExample

open LedgerIteration ConstructorCharts ScheduledTarget
open Signature

private def swapped :
    (sig : Signature UnboundedProfile.sorts) ×
      (written : Presentation sig) × PLift (ConsequentLaws.Typed (C := UnboundedProfile.chain) written) :=
  ⟨_, _, ⟨SymmetricGuards.Examples.consequent_typed⟩⟩

private abbrev written := swapped.2.1
private abbrev chain := UnboundedProfile.chain

private abbrev labels := SignatureVaryingInfinitary.naturalDiagram UnboundedProfile.sorts
private abbrev seed := written.domains.seed chain labels
private noncomputable abbrev theory := (written.lower chain).canonicalTheory seed
private noncomputable abbrev carrier := ConsequentLaws.canonicalAt written chain labels
private noncomputable abbrev includeLabels := ConsequentLaws.seedInclusion written chain labels

private def arithmetic (f : Nat → Nat) : DiagramMap labels labels where
  component _ := ⟨fun value => f value, fun _ _ => rfl⟩
  commutes _ _ := rfl

private def nextValue (n value : Nat) : Nat := value * value + (n + 1)

private def iterate (value : Nat) : Nat → Nat
  | 0 => value
  | n + 1 => nextValue n (iterate value n)

inductive Step : Nat → Nat → Type
  | next (n : Nat) : Step n (n + 1)

private def seedStep {a b : Nat} (_edge : Step a b) : DiagramMap labels labels :=
  arithmetic (nextValue a)

private noncomputable def comparison {a b : Nat} (edge : Step a b) :
    ConsequentLaws.SeedComparison written chain (seedStep edge) :=
  ConsequentLaws.compareSeeds written swapped.2.2.down (seedStep edge)

private noncomputable def family : DiagramFamily UnboundedProfile.sorts Step where
  vertex _ := carrier
  edge step := (comparison step).map

private theorem coordinateFull : FullTarget (written.model chain labels) (written.domains.templates chain) :=
  theory.canonical_full seed

private noncomputable def models : DemandInterpretation.ModelFamily (swapped.1.profile chain) family where
  vertex _ := written.model chain labels
  edge step := (comparison step).rows
  functional _ := coordinateFull.functional

private theorem coordinateLaws : written.RowsCompute (written.model chain labels) :=
  ConsequentLaws.canonical_computes written labels swapped.2.2.down

private noncomputable def seedCone : family.Cone labels where
  leg n := composeMap (arithmetic (fun value => iterate value n)) includeLabels
  commutes := by
    intro a b edge
    cases edge
    change composeMap (arithmetic (fun value => iterate value a))
      (composeMap includeLabels (comparison (.next a)).map) = _
    rw [(comparison (.next a)).onSeed]
    exact DiagramMap.ext_components fun _ _ _ => rfl

private noncomputable def compareLimit : DiagramMap carrier family.limit :=
  ConsequentLaws.limitComparison written models seedCone swapped.2.2.down
    (fun _ => coordinateFull) (fun _ => coordinateLaws)

private theorem polynomial_projection_at (i : UnboundedProfile.sorts.Obj) (d : Nat) :
    let original := (includeLabels.component i).apply (d := d) (2 : Nat)
    ((family.projection 3).component i).apply ((compareLimit.component i).apply original) =
      (includeLabels.component i).apply (d := d) (732 : Nat) := by
  have seedLaw := ConsequentLaws.limit_comparison_seed written models seedCone swapped.2.2.down
    (fun _ => coordinateFull) (fun _ => coordinateLaws)
  exact congrArg (fun f : DiagramMap labels family.limit =>
    ((family.projection 3).component i).apply ((f.component i).apply (d := d) (2 : Nat))) seedLaw

/-- Using the polynomial transitions, the seed label 2 projects to
    732 at stage 3 in the limit of canonical models. -/
theorem polynomial_seed_projection :
    ((family.projection 3).component ()).apply
        ((compareLimit.component ()).apply ((includeLabels.component ()).apply (d := 0) (2 : Nat))) =
      (includeLabels.component ()).apply (d := 0) (732 : Nat) :=
  polynomial_projection_at () 0

/-- Both the guarded positive model structure and the original endpoints
    survive the limit over all natural-number stages. -/
theorem tower_full : FullTarget models.limit (written.domains.templates chain) :=
  models.full (fun _ => coordinateFull)

theorem original_endpoint_in_tower (side : Bool) :
    let law := Presentation.Law.endpoint (written := written) (show PUnit from PUnit.unit) side
    let eq := written.equation law
    ∀ row : models.limit.Row eq.op,
      DemandTerm.Eval models.limit (fun slot => models.limit.input row slot) (eq.result.lower chain)
        ((eq.lower chain).observe (models.limit.output row)) := by
  dsimp only
  exact ConsequentLaws.limit_computes written models (fun _ => coordinateLaws) (Presentation.Law.endpoint PUnit.unit side)


private abbrev identityOp :=
  (written.equation (Presentation.Law.endpoint (written := written) (show PUnit from PUnit.unit) false)).op

private def seedEnv : ((swapped.1.profile chain).scopeOf identityOp).Env labels := fun _ => (2 : Nat)

private theorem seed_checks (guard : (written.domains.templates chain).Index identityOp) :
    ((written.domains.templates chain).test identityOp guard).Holds seed.live.records seedEnv := by
  cases guard with
  | inl old =>
    cases old with
    | inl impossible => cases impossible
    | inr impossible => cases impossible.property
  | inr tag =>
    rcases tag with ⟨name, evidence⟩
    cases name
    let scope := (swapped.1.profile chain).scopeOf identityOp
    let lastName : scope.Variable := Sum.inr PUnit.unit
    let priorName : scope.Variable := Sum.inl (Sum.inr PUnit.unit)
    let leftTerm : DemandTerm (swapped.1.profile chain) scope () 0 :=
      .project () (.restrict BoundSides.CubeSub.identity (DemandTerm.var (scope := scope) lastName))
    let rightTerm : DemandTerm (swapped.1.profile chain) scope () 0 :=
      .project () (.restrict BoundSides.CubeSub.identity (DemandTerm.var (scope := scope) priorName))
    change (DemandTest.equal leftTerm rightTerm).Holds seed.live.records seedEnv
    exact ⟨(2 : Nat), .project () (.restrict BoundSides.CubeSub.identity (.var lastName)),
      .project () (.restrict BoundSides.CubeSub.identity (.var priorName))⟩

private theorem seed_constructor_exists :
    ∃ row : (written.model chain labels).Row identityOp,
      ∀ slot, (written.model chain labels).input row slot = (seedEnv.map includeLabels) slot :=
  coordinateFull.eligible (seedEnv.map includeLabels) fun guard =>
    DemandTest.holds_map (theory.canonicalSeed seed).rows (seed_checks guard)

private noncomputable def seedConstructor := Classical.choose seed_constructor_exists

private noncomputable def compareLimitRows :
    DemandInterpretation.Map (written.model chain labels) models.limit compareLimit :=
  ConsequentLaws.limitComparisonRows written models seedCone swapped.2.2.down
    (fun _ => coordinateFull) (fun _ => coordinateLaws)

/-- A coherent constructor row actually exists on the diagonal source
    arguments from seed label 2. -/
noncomputable def polynomialConstructor : models.limit.Row identityOp :=
  compareLimitRows.row seedConstructor

theorem polynomial_constructor_input (slot : (swapped.1.profile chain).Slot identityOp) :
    let i := (swapped.1.profile chain).inputSort identityOp slot
    let d := (swapped.1.profile chain).inputCube identityOp slot
    ((family.projection 3).component i).apply (models.limit.input polynomialConstructor slot) =
      (includeLabels.component i).apply (d := d) (732 : Nat) := by
  dsimp only
  rw [show models.limit.input polynomialConstructor slot =
      ((compareLimit.component _).apply ((written.model chain labels).input seedConstructor slot))
      from compareLimitRows.input seedConstructor slot]
  rw [show (written.model chain labels).input seedConstructor slot = (seedEnv.map includeLabels) slot
    from Classical.choose_spec seed_constructor_exists slot]
  exact polynomial_projection_at _ _

/-- Both original raw endpoint expressions compute at this concrete
    coherent constructor, with the prescribed restriction and projection. -/
theorem polynomial_constructor_endpoints (side : Bool) :
    let law := Presentation.Law.endpoint (written := written) (show PUnit from PUnit.unit) side
    let eq := written.equation law
    DemandTerm.Eval models.limit (fun slot => models.limit.input polynomialConstructor slot) (eq.result.lower chain)
      ((eq.lower chain).observe (models.limit.output polynomialConstructor)) :=
  original_endpoint_in_tower side polynomialConstructor


end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ConsequentLimitExample
