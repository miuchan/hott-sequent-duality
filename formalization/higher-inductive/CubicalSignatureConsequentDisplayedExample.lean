import CubicalSignatureConsequentDisplayedElimination
import CubicalSignatureSymmetricGuards

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ConsequentDisplayedExample

open LedgerIteration ConstructorCharts
open Signature

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} {X : Diagram.{m,m,m} J}

private def terminalFibre (X : Diagram.{m,m,m} J) : SplitMotive X where
  family _ :=
    { fibre := fun _ => PUnit
      restrict _ _ := PUnit.unit
      identity value := by cases value; rfl
      compose _ _ _ := HEq.rfl
      congruent := by intros; rfl }
  lift := by intros; exact PUnit.unit
  natural := by intros; rfl
  identity value := by cases value; rfl
  compose := by intros; rfl

private def unitSection (X : Diagram.{m,m,m} J) : SplitSection (terminalFibre X) where
  value _ := PUnit.unit
  restriction _ _ := HEq.rfl
  projection _ _ := HEq.rfl

variable (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) X)

private def methods : DisplayedMethods (terminalFibre X) records where
  admissible _ _ := True
  method _ _ _ := PUnit.unit

private def unitRows : DemandInterpretation.Map records (methods records).totalRows (unitSection X).graph where
  row row := ⟨row, fun _ => PUnit.unit, True.intro⟩
  input _ _ := rfl
  output _ := rfl

private theorem remains_functional (baseFunctional : TargetEvaluation.Functional records) :
    TargetEvaluation.Functional (methods records).totalRows := by
  intro op first next agrees
  have sourceEq := baseFunctional first.baseRow next.baseRow (fun slot => congrArg Sigma.fst (agrees slot))
  exact Sigma.ext sourceEq HEq.rfl

private theorem exact_domain (domains : Domains sig) (full : FullTarget records (domains.templates C)) :
    domains.MethodDomains (methods records) := by
  intro op row args
  constructor
  · intro _
    let env : (sig.head op).inputs.scope.Env X := fun slot => records.input row slot
    let paired : (sig.head op).inputs.scope.Env (terminalFibre X).total :=
      fun slot => ⟨records.input row slot, args slot⟩
    have same : env.map (unitSection X).graph = paired := by
      funext slot
      apply Sigma.ext rfl
      change HEq PUnit.unit (args slot)
      cases args slot; rfl
    have checks : ∀ guard, ((domains.context op).test C guard).Holds (methods records).totalRows (env.map (unitSection X).graph) :=
      fun guard => DemandTest.holds_map (unitRows records) (full.reverse row guard)
    exact ((domains.context op).valid_iff_checks (methods records).totalRows (remains_functional records full.functional) paired).mpr
      (same ▸ checks)
  · intro _
    exact True.intro

private theorem keeps_written_laws (written : Presentation sig) (computed : written.RowsCompute records) :
    written.RowsCompute (methods records).totalRows := by
  intro i d name law row
  let env : (sig.head law.op).inputs.scope.Env X := fun slot => records.input row.baseRow slot
  have evaluated := computed name row.baseRow
  have result := evaluated.map (unitRows records)
  have equalInputs : env.map (unitSection X).graph = (fun slot => (methods records).totalRows.input row slot) := by
    funext slot
    apply Sigma.ext rfl
    change HEq PUnit.unit (row.arguments slot)
    cases row.arguments slot; rfl
  have equalOutputs : ((law.lower C).observe (Y := (terminalFibre X).total) ((methods records).totalRows.output row)) =
      (((unitSection X).graph.component i).apply ((law.lower C).observe (records.output row.baseRow))) :=
    (law.lower C).observe_map (unitSection X).graph (records.output row.baseRow)
  change DemandTerm.Eval (methods records).totalRows (env.map (unitSection X).graph) (law.result.lower C)
    (((unitSection X).graph.component i).apply ((law.lower C).observe (records.output row.baseRow))) at result
  exact equalOutputs.symm ▸ equalInputs ▸ result

section Source

variable (written : Presentation sig) (typed : ConsequentLaws.Typed (C := C) written) (base : Diagram.{m,m,m} J)

local notation "Seed" => Domains.seed C written.domains base
local notation "Compiled" => ConstructorCharts.MultiSortedBoundaries.canonicalTheory (Presentation.lower C written) Seed
local notation "Canonical" => CanonicalDisplayed.canonical Compiled Seed

/-- A concrete inhabited displayed algebra for every consequence-typed
    signature, supplied by constant singleton fibres over its actual
    canonical model. This includes signatures which need nonliteral
    guard proofs at their written boundaries. -/
noncomputable def unitDisplay : written.DisplayedRules C base where
  motive := terminalFibre Canonical
  methods := methods (written.model C base)
  functional := remains_functional (written.model C base) ((Compiled).canonical_full Seed).functional
  domains := exact_domain (written.model C base) written.domains ((Compiled).canonical_full Seed)
  equations := keeps_written_laws (written.model C base) written (ConsequentLaws.canonical_computes written base typed)
  seedLift := ScheduledTarget.composeMap ((Compiled).canonicalSeed Seed).map (unitSection Canonical).graph
  seedOver _ _ _ := rfl

theorem unit_eliminator_is_given_section :
    (unitDisplay written typed base).eliminate typed = unitSection Canonical := by
  symm
  apply (unitDisplay written typed base).eliminate_unique typed
  · intro op row
    exact ⟨True.intro, rfl⟩
  · rfl

end Source

/- The proof below specializes the construction to the actual source
   example which requires a reversed typed premise. Its private
   signature is inferred from the public raw certification theorem. -/
private def swapped :
    (sig : Signature UnboundedProfile.sorts) ×
      (written : Presentation sig) × PLift (ConsequentLaws.Typed (C := UnboundedProfile.chain) written) :=
  ⟨_, _, ⟨SymmetricGuards.Examples.consequent_typed⟩⟩

/-- In the accepted raw swapped-operand example, the original written
    endpoint also computes in a concrete displayed algebra. -/
theorem swapped_endpoint_eliminates (base : Diagram UnboundedProfile.sorts) (side : Bool) :
    let written := swapped.2.1
    let rules := unitDisplay written swapped.2.2.down base
    let cell : written.Identity := (show PUnit from PUnit.unit)
    let law := Presentation.Law.endpoint (written := written) cell side
    let eq := written.equation law
    ∀ row : (written.model UnboundedProfile.chain base).Row eq.op,
      let displayed := (rules.methods.graphRows (rules.eliminate_computes swapped.2.2.down)).row row
      DemandTerm.Eval rules.methods.totalRows (fun slot => rules.methods.totalRows.input displayed slot)
        (eq.result.lower UnboundedProfile.chain)
        ((eq.lower UnboundedProfile.chain).observe (rules.methods.totalRows.output displayed)) := by
  dsimp only
  intro row
  exact (unitDisplay swapped.2.1 swapped.2.2.down base).equations
    (Presentation.Law.endpoint (written := swapped.2.1) PUnit.unit side) _

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ConsequentDisplayedExample
