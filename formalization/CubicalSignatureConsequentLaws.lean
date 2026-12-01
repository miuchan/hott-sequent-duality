import CubicalSignatureGuardEntailment
import CubicalSignatureRawInitialModel

namespace NatCubical.Glue.Sections.PrincipalMatching.ConstructorCharts.Theory

open LedgerIteration

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C} (theory : Theory R)
  {Y : Diagram.{m,m,m} J} (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y)

theorem guarded_models_iff (functional : TargetEvaluation.Functional records) :
    theory.withDefinedPremises.Models records ↔ theory.WhereDefined records := by
  constructor
  · intro guarded i d rule env assumptions first next left right
    have valid : ∀ premise, ((theory.withDefinedPremises.declare rule).test premise).Holds records env := by
      rintro (written | side)
      · exact assumptions written
      cases side
      · exact ⟨first, left⟩
      · exact ⟨next, right⟩
    obtain ⟨value, leftAgain, rightAgain⟩ := guarded rule env valid
    exact (TargetEvaluation.unique records env functional _ left leftAgain).trans
      (TargetEvaluation.unique records env functional _ right rightAgain).symm
  · intro given
    apply theory.withDefinedPremises.models_of_defined (theory.withDefinedPremises_defined records)
    intro i d rule env valid first next left right
    exact given rule env (fun premise => valid (.inl premise)) left right

end NatCubical.Glue.Sections.PrincipalMatching.ConstructorCharts.Theory

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ConsequentLaws

open LedgerIteration ConstructorCharts

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} (written : Signature.Presentation sig)

/-- Every original law is licensed under proofs from the declared
    operation guards, in its own source scope. -/
def Typed : Prop :=
  ∀ {i d} (law : written.Law i d),
    let eq := written.equation law
    eq.result.Licensed written.domains C (DemandTest.Entails (written.domains.templates C)
      (fun test => ∃ testName, (written.domains.context eq.op).test C testName = test))

section Models

variable {Y : Diagram.{m,m,m} J} (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) Y)
  (full : FullTarget records (written.domains.templates C))

include full in
theorem right_defined (typed : Typed (C := C) written) {i d} (law : written.Law i d)
    (env : (sig.head (written.equation law).op).inputs.scope.Env Y)
    (valid : ∀ guard, ((written.domains.context (written.equation law).op).test C guard).Holds records env) :
    ∃ value, DemandTerm.Eval records env ((written.equation law).result.lower C) value := by
  apply DemandTerm.Licensed.evaluate full env _ (Signature.Code.Licensed.lower written.domains (typed law) (fun _ fact => fact))
  intro test fromGuards
  apply fromGuards.sound full env
  rintro _ ⟨guard, rfl⟩
  exact valid guard

include full in
/-- The written law still computes on every actual row. Its guard
    derivation is used to establish definedness, while the canonical
    system continues to impose the original equation. -/
theorem rows_of_where_defined (typed : Typed (C := C) written)
    (model : ((written.lower C).compile (written.domains.templates C)).WhereDefined records) :
    written.RowsCompute records := by
  intro i d rule eq row
  let law := eq.lower C
  let env := law.inputs records row
  have original := full.reverse row
  obtain ⟨value, rhs⟩ := right_defined written records full typed rule env original
  have evaluated := law.observes_exact_row records env row (fun _ => rfl)
  have visible : ((written.lower C).GuardedComputes (written.domains.templates C) records) :=
    ((written.lower C).whereDefined_iff (written.domains.templates C) records full.functional).mp model
  have same := visible rule env ⟨original, fun impossible => PEmpty.elim impossible⟩ PUnit.unit evaluated (PositiveExpr.Eval.term rhs)
  exact same.symm ▸ rhs

include full in
theorem rows_compute_iff (typed : Typed (C := C) written) :
    written.RowsCompute records ↔
      ((written.lower C).compile (written.domains.templates C)).withDefinedPremises.Models records := by
  refine Iff.trans ?_ (((written.lower C).compile (written.domains.templates C)).guarded_models_iff records full.functional).symm
  constructor
  · intro computations
    have fullComputations : (written.lower C).Computes (written.domains.templates C) records :=
      (written.rows_compute_iff records full).mp computations
    apply ((written.lower C).whereDefined_iff (written.domains.templates C) records full.functional).mpr
    intro i d rule eq env active mark fromLeft fromRight first second
    obtain ⟨result, observed, _, all⟩ := fullComputations rule env active
    exact (TargetEvaluation.unique records env full.functional _ first observed).trans (all mark fromRight second).symm
  · exact rows_of_where_defined written records full typed

end Models

section CanonicalModels

variable (base : Diagram.{m,m,m} J)

local notation "Seed" => Signature.Domains.seed C written.domains base
local notation "Compiled" => MultiSortedBoundaries.canonicalTheory (Signature.Presentation.lower C written) Seed
local notation "Canonical" => CanonicalDisplayed.canonical Compiled Seed

theorem canonical_computes (typed : Typed (C := C) written) : written.RowsCompute (written.model C base) :=
  (rows_compute_iff written (written.model C base) ((Compiled).canonical_full Seed) typed).mpr
    ((Compiled).canonical_guarded_model Seed)

theorem initial_over_original_seed (typed : Typed (C := C) written) {Y : Diagram.{m,m,m} J}
    (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) Y)
    (full : FullTarget records (written.domains.templates C)) (laws : written.RowsCompute records)
    (seedMap : DiagramMap base Y) :
    ∃ map : DiagramMap Canonical Y,
      Nonempty (DemandInterpretation.Map (written.model C base) records map) ∧
      ScheduledTarget.composeMap ((Compiled).canonicalSeed Seed).map map = seedMap ∧
      ∀ candidate : DiagramMap Canonical Y,
        DemandInterpretation.Map (written.model C base) records candidate →
        ScheduledTarget.composeMap ((Compiled).canonicalSeed Seed).map candidate = seedMap → candidate = map :=
  (Compiled).initial_over_seed Seed records full (written.domains.liftSeed records seedMap)
    ((rows_compute_iff written records full typed).mp laws)

end CanonicalModels

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ConsequentLaws
