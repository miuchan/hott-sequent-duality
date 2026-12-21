import CubicalPrincipalMatchingConstructorModel

namespace NatCubical.Glue.Sections.PrincipalMatching.ConstructorCharts

open BoundSides (CubeSub)

universe m

variable {S : DirectedStages.{m}} {J : SortCategory.{m,m}}
  {C : DiagramChain.{m,m,m,m} S J} {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C}

/-- Register one constructor equation at its declared sort and cube. -/
def Theory.single {sort : J.Obj} {cube : Nat} (declaration : Declaration R sort cube) : Theory R where
  Rule i d := ULift.{m} (PLift (i = sort ∧ d = cube))
  declare index := by
    obtain ⟨rfl, rfl⟩ := index.down.down
    exact declaration

section ProjectionLaw

variable (op : R.Operation) (slot : R.Slot op)
  (project : J.Hom (R.outputSort op) (R.inputSort op slot))
  (sub : CubeSub (R.outputCube op) (R.inputCube op slot))

private def callInputs (op : R.Operation) :
    DemandTerm R (R.scopeOf op) (R.outputSort op) (R.outputCube op) :=
  .call op (fun argument => DemandTerm.var (R := R) (scope := R.scopeOf op) argument)

/-- Restrict and project a constructor output to recover an input. -/
def projectionDeclaration : Declaration R (R.inputSort op slot) (R.inputCube op slot) where
  scope := R.scopeOf op
  Premise := PUnit
  test _ := .defined (callInputs op)
  left := .project project (.restrict sub (callInputs op))
  right := DemandTerm.var (R := R) (scope := R.scopeOf op) slot

abbrev projectionTheory : Theory R := Theory.single (projectionDeclaration op slot project sub)

theorem projection_defined {Y : Diagram.{m,m,m} J} (target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y) :
    (projectionTheory op slot project sub).DefinedSides target := by
  intro sort cube rule environment supported
  rcases rule with ⟨⟨⟨rfl, rfl⟩⟩⟩
  obtain ⟨result, read⟩ := supported PUnit.unit
  exact ⟨⟨_, .project project (.restrict sub read)⟩, ⟨_, DemandTerm.Eval.var (records := target) (env := environment) slot⟩⟩

theorem projection_model {Y : Diagram.{m,m,m} J} (target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y)
    (holds : ∀ row : target.Row op,
      (Y.arrow project).apply ((Y.carrier (R.outputSort op)).restrict (target.output row) sub) =
        target.input row slot) :
    (projectionTheory op slot project sub).Models target := by
  intro sort cube rule environment supported
  rcases rule with ⟨⟨⟨rfl, rfl⟩⟩⟩
  obtain ⟨result, read⟩ := supported PUnit.unit
  have call : DemandTerm.Eval target environment (callInputs op) result := read
  obtain ⟨row, inputs, output⟩ := LedgerIteration.TargetEvaluation.inspect target environment call
  have oldInput : environment slot = target.input row slot :=
    LedgerIteration.TargetEvaluation.inspect target environment (inputs slot)
  have projected :
      (Y.arrow project).apply ((Y.carrier (R.outputSort op)).restrict result sub) = environment slot :=
    (congrArg (fun value => (Y.arrow project).apply ((Y.carrier (R.outputSort op)).restrict value sub))
      output.symm).trans ((holds row).trans oldInput.symm)
  exact ⟨environment slot, projected ▸ (.project project (.restrict sub call)), DemandTerm.Eval.var (records := target) (env := environment) slot⟩

variable (stage : LedgerIteration.State R) (inputs : StageAttachment.Arguments stage.live.oldRows op)
  (ready : stage.live.ready op inputs)

private def rawInputs : (R.scopeOf op).Env (rawDiagram stage) :=
  fun argument => ((StageAttachment.includeOld stage.live.oldRows stage.live.ready).component
    (R.inputSort op argument)).apply (inputs argument)

abbrev freshRoot :=
  StageAttachment.root stage.live.oldRows stage.live.ready op inputs ready

theorem fresh_call :
    DemandTerm.Eval (rawRecords stage) (rawInputs op stage inputs) (callInputs op)
      (freshRoot op stage inputs ready) :=
  DemandTerm.Eval.call (records := rawRecords stage) (env := rawInputs op stage inputs)
    (fun argument => DemandTerm.var (R := R) (scope := R.scopeOf op) argument)
    (Sum.inr ⟨inputs, ready⟩)
    (fun argument => DemandTerm.Eval.var (records := rawRecords stage) (env := rawInputs op stage inputs) argument)

/-- A generated chart equates the projected restriction of a fresh
root with the corresponding old input. -/
theorem fresh_projection_chart :
    (projectionTheory op slot project sub).charts stage (R.inputSort op slot) (R.inputCube op slot)
      (((rawDiagram stage).arrow project).apply
        (((rawDiagram stage).carrier (R.outputSort op)).restrict (freshRoot op stage inputs ready) sub))
      ((rawInputs op stage inputs) slot) :=
  (projectionTheory op slot project sub).charts_witness stage ⟨⟨⟨rfl, rfl⟩⟩⟩ (rawInputs op stage inputs)
    (fun _ => ⟨_, fresh_call op stage inputs ready⟩)
    (.project project (.restrict sub (fresh_call op stage inputs ready)))
    (DemandTerm.Eval.var (records := rawRecords stage) (env := rawInputs op stage inputs) slot)

theorem fresh_projection_in_successor :
    let equations := stage.live.seeds ((projectionTheory op slot project sub).charts stage)
    let quotient := StageAttachment.stageCongruence stage.live.oldRows stage.live.ready equations
    let map := quotient.project.component (R.inputSort op slot)
    map.apply (((rawDiagram stage).arrow project).apply
      (((rawDiagram stage).carrier (R.outputSort op)).restrict (freshRoot op stage inputs ready) sub)) =
      map.apply ((rawInputs op stage inputs) slot) :=
  StageAttachment.stage_equation stage.live.oldRows stage.live.ready
    (stage.live.seeds ((projectionTheory op slot project sub).charts stage))
    (.inl (fresh_projection_chart op slot project sub stage inputs ready))

end ProjectionLaw
end NatCubical.Glue.Sections.PrincipalMatching.ConstructorCharts
