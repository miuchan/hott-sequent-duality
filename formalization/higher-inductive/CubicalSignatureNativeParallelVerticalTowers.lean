import CubicalSignatureNativeIndexedCompiledTower
import CubicalSignatureNativeCompiledVerticalExample

namespace NatCubical.Glue.Sections.SignatureNativeParallelVerticalTowers

open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model)
open SignatureNativeCompiledAttachmentTower (FirstStageChart rawCell)
open SignatureNativePrefixRecursiveCellTower (Algebra)
open SignatureNativeIndexedGuardedOperations (signature FamilyAlgebra)
open SignatureNativeIndexedCompiledTower (originalInput cell_condition_iff)
open SignatureNativeIndexedCompiledRules (joined NamedModel)
open SignatureNativeGuardRelativeAlgebraMaps (GuardedAction pathInputGuardedAction pre)
open SignatureNativeRecursiveAlgebraMapSpaces (StrictMaps)
open SignatureNativePrefixRecursiveCellTower.Ordinal (clock_pointwise)
open SignatureNativePrefixVerticalPathTower (pointObject ClockBoundary rawAlgebra)
open SignatureNativePathInputRule (Clock)
open PrincipalMatching (OrdinalShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {I : Type (u+1)} {B : Context.{u}} (X : Model B)

abbrev rules (B : Context.{u}) := fun _ : I => SignatureNativeCompiledVerticalTower.rule B
abbrev theories (X : Model B) := fun _ : I => SignatureNativeCompiledVerticalTower.theory X
abbrev charts (X : Model B) := fun _ : I => SignatureNativeCompiledVerticalTower.firstChart X
abbrev actions (X : Model B) : ∀ i : I, GuardedAction (theories X i) :=
  fun _ => pathInputGuardedAction X.index.family.total

abbrev chart := SignatureNativeIndexedCompiledTower.chart (rules (I := I) B) X (theories X) (charts X)
abbrev action : GuardedAction (signature (theories (I := I) X)) :=
  SignatureNativeIndexedGuardedMapSpaces.joinedGuardedAction (theories X) (actions X)

/-- The earlier native model carries the actual path evaluation at
    every original declaration label. -/
def evaluated : SignatureNativePrefixGuardedEndpoints.Model (joined (rules (I := I) B)) :=
  NamedModel.name (rules B) ⟨X, fun _ => (SignatureNativeCompiledVerticalTower.evaluated X).value,
    fun _ => (SignatureNativeCompiledVerticalTower.evaluated X).over,
    fun _ => (SignatureNativeCompiledVerticalTower.evaluated X).onBoundary⟩

section Ordinal

variable {O : OrdinalShape.{u}} (start : O.Index) (noLast : ∀ i, ∃ j, O.before i j)

/-- All labelled vertical operations run on one common recursive
    carrier. The two continuity conditions come from the original
    path-and-clock evaluations on that common history. -/
def complete :=
  SignatureNativeIndexedCompiledTower.complete (rules (I := I) B) X (theories X) (charts X) start noLast
    (fun _ {_} system => clock_pointwise system Clock) (fun _ {_} system => clock_pointwise system ClockBoundary)

variable {start} (least : ∀ stage, O.atOrBefore start stage)

def mappingIso (target : Algebra (signature (theories (I := I) X))) :
    Iso (StrictMaps (action (I := I) X).input (complete (I := I) X start noLast).algebra target)
      ((chart (I := I) X).AttachmentCubes (action X) target) :=
  SignatureNativeIndexedCompiledTower.mappingIso (rules B) X (theories X) (charts X) (actions X)
    least (complete X start noLast) target

end Ordinal

/-- The original cell inclusions really retain distinct names, even
    when two declarations have the very same written arity. -/
theorem labels_distinct {i j : I} (different : i ≠ j) {d : Nat}
    (first next : (rawCell (SignatureNativeCompiledVerticalTower.rule B) X).total.At d) :
    (originalInput (rules B) X i).val.apply first ≠ (originalInput (rules B) X j).val.apply next :=
  fun same => different (congrArg Sigma.fst same)

section Boolean

open SignatureNativeCompiledVerticalExample (base model stages received moving reads_moving)
open SignatureNativeCompiledVerticalTower (seedUnpack)

abbrev Names := ULift.{1} Bool

private theorem nextStage (stage : stages.Index) : ∃ later, stages.before stage later :=
  ⟨Nat.succ stage, Nat.lt_succ_self stage⟩

private theorem firstStage (stage : stages.Index) : stages.atOrBefore 0 stage := by
  cases stage with
  | zero => exact .inl rfl
  | succ stage => exact .inr (Nat.zero_lt_succ stage)

private abbrev nativeTarget : Algebra (signature (theories (I := Names) model)) :=
  FamilyAlgebra.name (theories model) ⟨(pointObject model), fun _ => (rawAlgebra (pointObject model)).operation,
    fun _ => (rawAlgebra (pointObject model)).agrees⟩

/-- Two actual declarations retain the same checked moving proof at
    distinct labelled inputs to the compiled rule. -/
theorem boolean_names {d : Nat} (point : model.index.family.total.At d) :
    (originalInput (rules (I := Names) base) model ⟨false⟩).val.apply (received point) ≠
      (originalInput (rules (I := Names) base) model ⟨true⟩).val.apply (received point) :=
  labels_distinct model (fun same => by cases same) _ _

theorem boolean_reads_moving (i : Names) {d : Nat} (point : model.index.family.total.At d) :
    (seedUnpack model).val.apply ((evaluated (I := Names) model).value.apply
      ((originalInput (rules (I := Names) base) model i).val.apply (received point))) = moving.line point :=
  reads_moving point

def booleanAllRanks : Iso
    (StrictMaps (action (I := Names) model).input (complete (O := stages) model 0 nextStage).algebra nativeTarget)
    ((chart (I := Names) model).AttachmentCubes (action model) nativeTarget) :=
  mappingIso model nextStage firstStage nativeTarget

end Boolean
end
end NatCubical.Glue.Sections.SignatureNativeParallelVerticalTowers
