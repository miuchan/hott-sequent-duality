import CubicalSignatureSequentialComputationSemantics

namespace NatCubical.Glue.Sections.SignatureSequentialComputationComparison

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open SignatureComputedBatches (Batch)
open SignatureSequentialComputationSemantics (Chain)
open LedgerIteration ScheduledTarget
open DeclarativeRaw.Named (Names)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {X Y Z : Diagram.{m,m,m} J}

set_option hygiene false in
local notation "StageType" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

variable {stage : StageType} (batch : Batch stage.compiled X) (change : DiagramMap X Y)

/-- Transport the assigned cubes to the preceding stage's free carrier.
Each assignment remains at the same operation and uses its typed slots. -/
def mapBatch : Batch stage.compiled Y where
  Site := batch.Site
  Parameter := batch.Parameter
  operation := batch.operation
  inputs site point slot := (change.component _).apply (batch.inputs site point slot)
  value site point := (change.component _).apply (batch.value site point)

theorem mapBatch_realizes (target : stage.Rows Z) (map : DiagramMap Y Z)
    (site : batch.Site) (point : batch.Parameter site) (row : target.Row (batch.operation site)) :
    (mapBatch batch change).Realizes target map site point row ↔
      batch.Realizes target (composeMap change map) site point row :=
  Iff.rfl

/-- The rows of a stepwise model and its entire composite seed map. -/
structure Stepwise (X : Diagram.{m,m,m} J) (stage : StageType) where
  carrier : Diagram.{m,m,m} J
  rows : stage.Rows carrier
  unit : DiagramMap X carrier

namespace Stepwise

variable {original final : StageType} (seed : original.Rows X)

private noncomputable def complete (stage : StageType) (seed : stage.Rows Y) (unit : DiagramMap X Y) : Stepwise X stage :=
  ⟨stage.compiled.Free seed, stage.compiled.freeRows seed, composeMap unit (stage.compiled.unit seed)⟩

private noncomputable def nextSeed {middle : StageType} (previous : Stepwise X middle)
    (step : AdaptiveSequential.Step middle) (batch : Batch step.next.compiled X) : step.next.Rows previous.carrier :=
  SignatureAppendedComputationSemantics.seed step previous.rows (mapBatch batch previous.unit)

/-- Saturate after each actual append, transporting that step's
assigned inputs and outputs along the preceding stages' unit. -/
noncomputable def build : ∀ {last : StageType}, Chain X original last → Stepwise X last
  | _, .nil => complete original seed (RowImage.identity X)
  | _, .snoc before step batch _ =>
    let previous := build before
    complete step.next (nextSeed previous step batch) previous.unit

theorem full (history : Chain X original final) : final.Full (build seed history).rows := by
  cases history with
  | nil => exact original.compiled.free_is_source_model seed
  | snoc before step batch fresh =>
    exact step.next.compiled.free_is_source_model (nextSeed (build seed before) step batch)

theorem separated (history : Chain X original final) : RowImage.Separated (build seed history).rows := by
  cases history with
  | nil => exact original.compiled.free_separated seed
  | snoc before step batch fresh =>
    exact step.next.compiled.free_separated (nextSeed (build seed before) step batch)

/-- The stepwise construction has the same factorization criterion
over the original carrier as the joint calculation with all batches. -/
theorem factor_iff (history : Chain X original final) (target : final.Rows Y) (fullTarget : final.Full target)
    (separatedTarget : RowImage.Separated target) (map : DiagramMap X Y) :
    (∃ extension : RowImage.Strict (build seed history).rows target,
      composeMap (build seed history).unit extension.1 = map) ↔
      Nonempty (DemandInterpretation.Map seed (history.raw.reduct target) map) ∧ history.Realizes target map := by
  induction history generalizing map with
  | nil => exact Chain.factor_iff seed .nil target fullTarget separatedTarget map
  | snoc before step batch fresh ih =>
    let previous := build seed before
    let mapped := mapBatch batch previous.unit
    let enlarged := nextSeed previous step batch
    let attached := step.next.compiled.unit enlarged
    let restricted := step.reduct target
    have restrictedFull := step.reduct_full target fullTarget
    have restrictedSep : RowImage.Separated restricted :=
      (AdaptiveSequential.Chain.snoc .nil step).reduct_separated target separatedTarget
    constructor
    · rintro ⟨extension, factors⟩
      let inner := composeMap attached extension.1
      obtain ⟨⟨reads⟩, current⟩ := (SignatureAppendedComputationSemantics.factor_iff step
        previous.rows mapped target inner fullTarget separatedTarget).mp ⟨extension, rfl⟩
      have roundTrip : composeMap previous.unit inner = map := factors
      obtain ⟨beforeRead, prior⟩ := (ih restricted restrictedFull restrictedSep map).mp ⟨⟨inner, reads⟩, roundTrip⟩
      refine ⟨beforeRead, prior, ?_⟩
      intro site point
      obtain ⟨row, realizes⟩ := current site point
      exact ⟨row, roundTrip ▸ (mapBatch_realizes batch previous.unit target inner site point row).mp realizes⟩
    · rintro ⟨beforeRead, prior, current⟩
      obtain ⟨extension, factors⟩ := (ih restricted restrictedFull restrictedSep map).mpr ⟨beforeRead, prior⟩
      have assigned : ∀ site point, ∃ row, mapped.Realizes target extension.1 site point row := by
        intro site point
        obtain ⟨row, realizes⟩ := current site point
        exact ⟨row, (mapBatch_realizes batch previous.unit target extension.1 site point row).mpr
          (factors.symm ▸ realizes)⟩
      obtain ⟨through, agree⟩ := (SignatureAppendedComputationSemantics.factor_iff step previous.rows mapped target
          extension.1 fullTarget separatedTarget).mpr ⟨⟨extension.2⟩, assigned⟩
      exact ⟨through, (congrArg (composeMap previous.unit) agree).trans factors⟩

private theorem unique_at_unit {stage : StageType} (seed : stage.Rows X)
    (target : stage.Rows Y) (full : stage.Full target) (separated : RowImage.Separated target)
    {first next : RowImage.Strict (stage.compiled.freeRows seed) target}
    (agree : composeMap (stage.compiled.unit seed) first.1 = composeMap (stage.compiled.unit seed) next.1) :
    first = next := by
  let unit : RowImage.Strict seed (stage.compiled.freeRows seed) := ⟨stage.compiled.unit seed, stage.compiled.unitRows seed⟩
  obtain ⟨canonical, _, unique⟩ := stage.compiled.free_strict_initial seed target full separated (unit.thenMap next)
  exact (unique first (RowImage.Strict.ext separated agree)).trans (unique next rfl).symm

theorem factor_unique (history : Chain X original final) (target : final.Rows Y) (fullTarget : final.Full target)
    (separatedTarget : RowImage.Separated target) {first next : RowImage.Strict (build seed history).rows target}
    (same : composeMap (build seed history).unit first.1 = composeMap (build seed history).unit next.1) :
    first = next := by
  induction history with
  | nil => exact unique_at_unit seed target fullTarget separatedTarget same
  | snoc before step batch fresh ih =>
    let previous := build seed before
    let mapped := mapBatch batch previous.unit
    let enlarged := nextSeed previous step batch
    let attached := step.next.compiled.unit enlarged
    let inherited := SignatureAppendedComputationSemantics.priorOnFree step previous.rows mapped
    let restrict (extension : RowImage.Strict (build seed (.snoc before step batch fresh)).rows target) :
        RowImage.Strict previous.rows (step.reduct target) :=
      ⟨composeMap attached extension.1, composeRows inherited (step.restrictMap extension.2)⟩
    have agrees := ih (step.reduct target) (step.reduct_full target fullTarget)
      ((AdaptiveSequential.Chain.snoc .nil step).reduct_separated target separatedTarget)
      (first := restrict first) (next := restrict next) same
    exact unique_at_unit enlarged target fullTarget separatedTarget (congrArg Sigma.fst agrees)

end Stepwise

section Compare

variable {original final : StageType} (history : Chain X original final) (seed : original.Rows X)

set_option hygiene false in
local notation "Iterated" => Stepwise.build seed history

structure Comparison where
  toJoint : RowImage.Strict (Iterated).rows (history.rows seed)
  toIterated : RowImage.Strict (history.rows seed) (Iterated).rows
  jointUnit : composeMap (Iterated).unit toJoint.1 = history.unit seed
  iteratedUnit : composeMap (history.unit seed) toIterated.1 = (Iterated).unit
  iteratedInverse : toJoint.thenMap toIterated = RowImage.Strict.id (Iterated).rows
  jointInverse : toIterated.thenMap toJoint = RowImage.Strict.id (history.rows seed)

/-- Saturating after every append or closing the accumulated computed
seed once yields inverse strict maps, including the actual functions
on row witnesses, over the same original seed. -/
theorem compare : Nonempty (Comparison history seed) := by
  have jointReady := (history.factor_iff seed (history.rows seed) (history.free_full seed)
    (history.free_separated seed) (history.unit seed)).mp ⟨RowImage.Strict.id _, rfl⟩
  have iteratedReady := (Stepwise.factor_iff seed history (Iterated).rows (Stepwise.full seed history)
    (Stepwise.separated seed history) (Iterated).unit).mp ⟨RowImage.Strict.id _, rfl⟩
  obtain ⟨toJoint, jointUnit⟩ := (Stepwise.factor_iff seed history (history.rows seed) (history.free_full seed)
    (history.free_separated seed) (history.unit seed)).mpr jointReady
  obtain ⟨toIterated, iteratedUnit⟩ := (history.factor_iff seed (Iterated).rows (Stepwise.full seed history)
    (Stepwise.separated seed history) (Iterated).unit).mpr iteratedReady
  refine ⟨⟨toJoint, toIterated, jointUnit, iteratedUnit, ?_, ?_⟩⟩
  · apply Stepwise.factor_unique seed history _ (Stepwise.full seed history) (Stepwise.separated seed history)
    exact (congrArg (fun first => composeMap first toIterated.1) jointUnit).trans iteratedUnit
  · apply history.factor_unique seed _ (history.free_full seed) (history.free_separated seed)
    exact (congrArg (fun first => composeMap first toJoint.1) iteratedUnit).trans jointUnit

end Compare

end NatCubical.Glue.Sections.SignatureSequentialComputationComparison
