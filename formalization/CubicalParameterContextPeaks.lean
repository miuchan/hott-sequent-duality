import CubicalParameterOperandLayer
import CubicalContextualMixedPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw

open NatCubical.SimpleFunctions (ReductionPath)
open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)

namespace Operator

/-- Place a step in one operand, at its actual scope; all other
operands are kept literally. -/
theorem liftStep {scope : RawScope} (head : Operator scope) {rule : RootRule}
    {before after : head.Operands} (index : Fin head.arity)
    (one : ContextStep rule (before index) (after index))
    (keeps : ∀ row, row ≠ index → before row = after row) :
    ContextStep rule (head.build before) (head.build after) := by
  cases head with
  | given => exact index.elim0
  | «variable» => exact index.elim0
  | lambda form =>
    have only : index = 0 := Subsingleton.elim _ _
    subst index
    exact .lambda form one
  | first head tail =>
    have only : index = 0 := Subsingleton.elim _ _
    subst index
    exact .projectFirst head tail one
  | second head tail =>
    have only : index = 0 := Subsingleton.elim _ _
    subst index
    exact .projectSecond head tail one
  | substitute target change =>
    have only : index = 0 := Subsingleton.elim _ _
    subst index
    exact .substitute target change one
  | ascribe form =>
    have only : index = 0 := Subsingleton.elim _ _
    subst index
    exact .ascribe form one
  | pathAbstract =>
    have only : index = 0 := Subsingleton.elim _ _
    subst index
    exact .abstract one
  | pathApply position =>
    have only : index = 0 := Subsingleton.elim _ _
    subst index
    exact .application position one
  | unglue =>
    have only : index = 0 := Subsingleton.elim _ _
    subst index
    exact .unglue one
  | apply head tail =>
    cases index using Fin.cases with
    | zero =>
      simp only [build, ← keeps 1 (show (1 : Fin 2) ≠ 0 by decide)]
      exact .applyFn head tail (before 1) one
    | succ index =>
      have only : index = 0 := Subsingleton.elim _ _
      subst index
      simp only [build, ← keeps 0 (show (0 : Fin 2) ≠ 1 by decide)]
      exact .applyArg head tail (before 0) one
  | pair head tail =>
    cases index using Fin.cases with
    | zero =>
      simp only [build, ← keeps 1 (show (1 : Fin 2) ≠ 0 by decide)]
      exact .pairLeft head tail (before 1) one
    | succ index =>
      have only : index = 0 := Subsingleton.elim _ _
      subst index
      simp only [build, ← keeps 0 (show (0 : Fin 2) ≠ 1 by decide)]
      exact .pairRight head tail (before 0) one
  | glue formed test =>
    cases index using Fin.cases with
    | zero =>
      simp only [build, ← keeps 1 (show (1 : Fin 2) ≠ 0 by decide)]
      exact .glueBase formed test (before 1) one
    | succ index =>
      have only : index = 0 := Subsingleton.elim _ _
      subst index
      simp only [build, ← keeps 0 (show (0 : Fin 2) ≠ 1 by decide)]
      exact .gluePart formed test (before 0) one
  | ascribeRussell formed meaning =>
    cases index using Fin.cases with
    | zero =>
      simp only [build, ← keeps 1 (show (1 : Fin 2) ≠ 0 by decide)]
      exact .russellCode formed meaning (before 1) one
    | succ index =>
      have only : index = 0 := Subsingleton.elim _ _
      subst index
      simp only [build, ← keeps 0 (show (0 : Fin 2) ≠ 1 by decide)]
      exact .russellValue formed meaning (before 0) one
  | pathAbstractAt _ written =>
    cases index using Fin.cases with
    | zero =>
      simp only [build, ← keeps 1 (show (1 : Fin 3) ≠ 0 by decide), ← keeps 2 (show (2 : Fin 3) ≠ 0 by decide)]
      exact .declaredLower written (before 1) (before 2) one
    | succ tail =>
      cases tail using Fin.cases with
      | zero =>
        simp only [build, ← keeps 0 (show (0 : Fin 3) ≠ 1 by decide), ← keeps 2 (show (2 : Fin 3) ≠ 1 by decide)]
        exact .declaredUpper written (before 0) (before 2) one
      | succ index =>
        have only : index = 0 := Subsingleton.elim _ _
        subst index
        simp only [build, ← keeps 0 (show (0 : Fin 3) ≠ 2 by decide), ← keeps 1 (show (1 : Fin 3) ≠ 2 by decide)]
        exact .declaredBody written (before 0) (before 1) one
  | compose written =>
    cases index using Fin.cases with
    | zero =>
      have sameWalls : (fun row => after (Fin.succ row)) = fun row => before (Fin.succ row) :=
        funext fun row => (keeps row.succ (Fin.succ_ne_zero row)).symm
      simp only [build, sameWalls]
      exact .composeCap written (fun row => before row.succ) one
    | succ index =>
      simp only [build, ← keeps 0 (Ne.symm (Fin.succ_ne_zero index))]
      exact .composeWall written (before 0) index one
        (fun other different => keeps other.succ (fun same => different (Fin.succ_inj.mp same)))

theorem replaceStep {scope : RawScope} (head : Operator scope) {rule : RootRule}
    (values : head.Operands) (index : Fin head.arity) {next : (head.operandScope index).Term}
    (move : ContextStep rule (values index) next) :
    ContextStep rule (head.build values) (head.build (replace values index next)) := by
  apply head.liftStep index
  · simpa only [replace_same] using move
  · exact fun row different => (replace_other values different next).symm

theorem replace_original {scope : RawScope} {head : Operator scope}
    (values : head.Operands) (index : Fin head.arity) :
    replace values index (values index) = values := by
  funext row
  by_cases same : row = index
  · subst row
    exact replace_same _ _ _
  · exact replace_other values same (values index)

theorem replacePaths {scope : RawScope} (head : Operator scope) {rule : RootRule}
    (values : head.Operands) (index : Fin head.arity)
    {first next : (head.operandScope index).Term} (path : ContextSteps rule first next) :
    ContextSteps rule (head.build (replace values index first)) (head.build (replace values index next)) := by
  apply path.lift (fun item => head.build (replace values index item))
  intro fromChild nextChild step
  apply ReductionPath.single
  have onRow : ContextStep rule (replace values index fromChild index) nextChild := by
    simpa only [replace_same] using step
  simpa only [replace_replace_same] using
    head.replaceStep (replace values index fromChild) index onRow

theorem independentDiamond {scope : RawScope} (head : Operator scope) {rule : RootRule}
    (values : head.Operands) {i j : Fin head.arity} (different : i ≠ j)
    {left : (head.operandScope i).Term} {right : (head.operandScope j).Term}
    (leftStep : ContextStep rule (values i) left) (rightStep : ContextStep rule (values j) right) :
    ∃ common,
      ContextStep rule (head.build (replace values i left)) common ∧
      ContextStep rule (head.build (replace values j right)) common := by
  have rightStill : ContextStep rule (replace values i left j) right := by
    rw [replace_other values (Ne.symm different) left]
    exact rightStep
  have leftStill : ContextStep rule (replace values j right i) left := by
    rw [replace_other values different right]
    exact leftStep
  refine ⟨head.build (replace (replace values i left) j right),
    head.replaceStep _ j rightStill, ?_⟩
  rw [replace_commute values different left right]
  exact head.replaceStep _ i leftStill

end Operator

/-- Every nonprincipal step changes one actual immediate operand.
The decomposed head is the written one, and the changed subtree can
itself be a reduction at any depth. -/
def OperandStep {context : Presheaf.{0}} {scope : Telescope context count} (rule : RootRule)
    (source target : ParameterRaw scope) : Prop :=
  ∃ (index : Fin source.layer.1.arity) (next : (source.layer.1.operandScope index).Term),
    ContextStep rule (source.layer.2 index) next ∧
      target = source.layer.1.build (Operator.replace source.layer.2 index next)

theorem ContextStep.root_or_operand {context : Presheaf.{0}} {scope : Telescope context count}
    {rule : RootRule} {source target : ParameterRaw scope} (moved : ContextStep rule source target) :
    rule.moves source target ∨ OperandStep rule source target := by
  cases moved with
  | root step => exact .inl step
  | composeWall written cap index step keeps =>
    rename_i before after
    refine .inr ⟨index.succ, after index, step, ?_⟩
    simp only [layer, Operator.build]
    have capKept := Operator.replace_other (head := .compose written) (Fin.cases cap before)
      (Ne.symm (Fin.succ_ne_zero index)) (after index)
    rw [capKept]
    apply congrArg (ParameterRaw.compose written cap)
    funext row
    let values : (Operator.compose written).Operands := Fin.cases cap before
    change after row = Operator.replace values index.succ (after index) row.succ
    by_cases picked : row = index
    · subst row
      exact (Operator.replace_same values index.succ (after index)).symm
    · have notSelected : row.succ ≠ index.succ := fun same => picked (Fin.succ_inj.mp same)
      have unchanged : after row = values row.succ := (keeps row picked).symm
      have remaining : Operator.replace values index.succ (after index) row.succ = values row.succ :=
        Operator.replace_other values notSelected (after index)
      exact unchanged.trans remaining.symm
  | substitute target code inside =>
    apply Or.inr
    simp only [OperandStep, layer]
    exact ⟨0, _, inside, rfl⟩
  | _ =>
    rename_i step
    apply Or.inr
    simp only [OperandStep, layer]
    first | exact ⟨0, _, step, rfl⟩ | exact ⟨1, _, step, rfl⟩ | exact ⟨2, _, step, rfl⟩

theorem OperandStep.step {context : Presheaf.{0}} {scope : Telescope context count}
    {rule : RootRule} {source target : ParameterRaw scope} (moved : OperandStep rule source target) :
    ContextStep rule source target := by
  obtain ⟨index, next, one, rfl⟩ := moved
  have step := source.layer.1.replaceStep source.layer.2 index one
  simpa only [layer_build_back] using step

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw
