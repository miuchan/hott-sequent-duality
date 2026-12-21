import CubicalSignatureNativePrefixDirectedRecursiveObjects
import CubicalSignatureNativePrefixRecursiveCellStageMaps

namespace NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower.Directed

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativePrefixCellAttachment (pushout over seed cell)
open SignatureNativePrefixRecursiveCellStep (ExactOverlap)
open PrincipalMatching (DirectedStages)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {A : Context.{u}} {I : DirectedStages.{u}} (theory : Signature A)

/-- A compatible directed family of actual partial operations.
    Its two charts are the carriers before and after each attachment. -/
structure History (theory : Signature A) (I : DirectedStages.{u}) where
  stages : I.Stage → Stage theory
  advance : ∀ {a b}, I.reaches a b → StageArrow (stages a) (stages b)
  advance_id : ∀ a, advance (I.refl a) = StageArrow.id (stages a)
  advance_comp : ∀ {a b c} (old : I.reaches a b) (next : I.reaches b c),
    (advance old).thenDo (advance next) = advance (I.trans old next)

namespace History

variable {theory} (past : History theory I)

def before : Diagram A I where
  objects a := (past.stages a).before
  move step := (past.advance step).before
  move_id a := congrArg StageArrow.before (past.advance_id a)
  move_comp first next := congrArg StageArrow.before (past.advance_comp first next)

def after : Diagram A I where
  objects a := (past.stages a).after
  move step := (past.advance step).after
  move_id a := congrArg StageArrow.after (past.advance_id a)
  move_comp first next := congrArg StageArrow.after (past.advance_comp first next)

abbrev accumulated := past.after.colimit

def retained : Diagram.Cone past.before past.accumulated where
  leg a := (past.stages a).inclusion.thenDo (past.after.leg a)
  law step := Subtype.ext
    ((congrArg (fun map => map.thenMap (past.after.leg _).val) (past.advance step).seedSquare).symm.trans
      (congrArg (past.stages _).inclusion.val.thenMap (congrArg Subtype.val (past.after.leg_commutes step))))

theorem retained_mono (a : I.Stage) : Mono (past.retained.leg a).val :=
  fun d _ _ same => (past.stages a).preserves d
    (past.after.chain.inclusion_mono (fun step => (past.advance step).monoAfter) a d same)

/-- The arities are evaluated before the corresponding operations
    are inserted into the carrier diagram. -/
abbrev evaluatedInputs := past.retained.map theory.input
abbrev evaluatedGuards := past.retained.map theory.guard

def guardedInput : Diagram.Cone (past.before.map theory.guard) (past.before.map theory.input).colimit where
  leg n := (theory.includeGuard (past.stages n).before).thenDo ((past.before.map theory.input).leg n)
  law step := Subtype.ext
    ((congrArg (fun map => map.thenMap ((past.before.map theory.input).leg _).val)
      (theory.guard_natural (past.before.move step))).trans
      (congrArg (theory.includeGuard (past.stages _).before).val.thenMap
        (congrArg Subtype.val ((past.before.map theory.input).leg_commutes step))))

def oldOperations : Diagram.Cone (past.before.map theory.input) past.accumulated where
  leg a := (past.stages a).operation.thenDo (past.after.leg a)
  law step := Subtype.ext
    ((congrArg (fun map => map.thenMap (past.after.leg _).val) (past.advance step).operationSquare).symm.trans
      (congrArg (past.stages _).operation.val.thenMap (congrArg Subtype.val (past.after.leg_commutes step))))

private abbrev newFace := (theory.includeGuard past.accumulated).val
private abbrev oldInputs := past.evaluatedInputs.factor.val
private abbrev onFace := past.evaluatedGuards.factor.val
private abbrev onOld := past.guardedInput.factor.val
private abbrev boundary := (theory.boundary past.accumulated).val
private abbrev previous := past.oldOperations.factor.val

theorem overlap_square : past.onFace.thenMap past.newFace = past.onOld.thenMap past.oldInputs := by
  apply (past.before.map theory.guard).chain.ext
  intro n
  exact (congrArg (fun map => map.thenMap past.newFace) (past.evaluatedGuards.reads n)).trans
    ((theory.guard_natural (past.retained.leg n)).trans
      (((congrArg (fun map => map.thenMap past.oldInputs) (past.guardedInput.reads n)).trans
        (congrArg (theory.includeGuard (past.stages n).before).val.thenMap (past.evaluatedInputs.reads n))).symm))

theorem complete_overlap : ExactOverlap past.newFace past.oldInputs past.onFace past.onOld := by
  intro d guarded earlier agrees
  obtain ⟨n, input, rfl⟩ := (past.before.map theory.input).chain.represented earlier
  have now := agrees.trans (congrArg (fun map => map.apply input) (past.evaluatedInputs.reads n))
  obtain ⟨witness, guardEq, inputEq⟩ := theory.overlap (past.retained.leg n) (past.retained_mono n) guarded input now
  exact ⟨((past.before.map theory.guard).leg n).val.apply witness,
    (congrArg (fun map => map.apply witness) (past.evaluatedGuards.reads n)).trans guardEq,
    (congrArg (fun map => map.apply witness) (past.guardedInput.reads n)).trans
      (congrArg ((past.before.map theory.input).leg n).val.apply inputEq)⟩

theorem operations_agree : past.onFace.thenMap past.boundary = past.onOld.thenMap past.previous := by
  apply (past.before.map theory.guard).chain.ext
  intro n
  have guard := theory.boundary_natural (past.retained.leg n)
  have earlier := (congrArg (fun map => map.thenMap past.previous) (past.guardedInput.reads n)).trans
    (congrArg (theory.includeGuard (past.stages n).before).val.thenMap (past.oldOperations.reads n))
  exact (congrArg (fun map => map.thenMap past.boundary) (past.evaluatedGuards.reads n)).trans
    (guard.trans ((congrArg (fun map => map.thenMap (past.after.leg n).val) (past.stages n).boundary_eq).symm.trans earlier.symm))

private abbrev includeBoth :=
  SignatureNativePrefixRecursiveCellStep.inclusion past.newFace past.oldInputs past.onFace past.onOld past.overlap_square

private abbrev assigned :=
  SignatureNativePrefixRecursiveCellStep.assigned past.onFace past.onOld past.boundary past.previous past.operations_agree

private theorem assigned_over :
    past.assigned.thenMap past.accumulated.project = past.includeBoth.thenMap (theory.input.obj past.accumulated).project :=
  SignatureNativePrefixCellAttachment.ext past.onOld past.onFace
    ((theory.boundary past.accumulated).property.trans (theory.includeGuard past.accumulated).property.symm)
    (past.oldOperations.factor.property.trans past.evaluatedInputs.factor.property.symm)

/-- Complete the next attachment after any directed prefix, including
    those for which the input functor is discontinuous at this cut. -/
def attach : Stage theory where
  before := past.accumulated
  after := ⟨pushout past.includeBoth past.assigned,
    over past.includeBoth past.assigned past.accumulated.project (theory.input.obj past.accumulated).project past.assigned_over⟩
  inclusion := ⟨seed past.includeBoth past.assigned, rfl⟩
  preserves := SignatureNativePrefixRecursiveCellStep.original_mono past.newFace past.oldInputs
    past.onFace past.onOld past.overlap_square (theory.guard_mono past.accumulated)
    (past.evaluatedInputs.factor_mono (fun a => theory.input_mono _ (past.retained_mono a))) past.complete_overlap
    past.boundary past.previous past.operations_agree
  operation := ⟨cell past.includeBoth past.assigned, rfl⟩
  boundary_eq := SignatureNativePrefixRecursiveCellStep.operation_boundary past.newFace past.oldInputs
    past.onFace past.onOld past.overlap_square past.boundary past.previous past.operations_agree

theorem reads_earlier (a : I.Stage) :
    (theory.input.map (past.retained.leg a)).val.thenMap past.attach.operation.val =
      ((past.stages a).operation.val.thenMap (past.after.leg a).val).thenMap past.attach.inclusion.val := by
  have whole := SignatureNativePrefixRecursiveCellStep.operation_previous past.newFace past.oldInputs
    past.onFace past.onOld past.overlap_square past.boundary past.previous past.operations_agree
  exact (congrArg (fun map => map.thenMap past.attach.operation.val) (past.evaluatedInputs.reads a)).symm.trans
    ((congrArg ((past.before.map theory.input).leg a).val.thenMap whole).trans
      (congrArg (fun map => map.thenMap past.attach.inclusion.val) (past.oldOperations.reads a)))

/-- Each old operation has its determined inclusion into the actual
    new stage, preserving the complete cell and carrier maps. -/
def includeStage (a : I.Stage) : StageArrow (past.stages a) past.attach where
  before := past.retained.leg a
  after := (past.after.leg a).thenDo past.attach.inclusion
  monoBefore := past.retained_mono a
  monoAfter d _ _ same := past.after.chain.inclusion_mono (fun step => (past.advance step).monoAfter) a d
    (past.attach.preserves d same)
  seedSquare := rfl
  operationSquare := (past.reads_earlier a).symm

theorem include_commutes {a b : I.Stage} (step : I.reaches a b) :
    (past.advance step).thenDo (past.includeStage b) = past.includeStage a :=
  StageArrow.ext (congrArg Subtype.val (past.retained.law step))
    (congrArg (fun move => move.val.thenMap past.attach.inclusion.val) (past.after.leg_commutes step))

/-- A map out of the new attachment is determined by the carrier
    colimit and the newly interpreted full arity. -/
theorem attach_ext {R : Context.{u}} {first next : Map past.attach.after.total R}
    (old : past.attach.inclusion.val.thenMap first = past.attach.inclusion.val.thenMap next)
    (new : past.attach.operation.val.thenMap first = past.attach.operation.val.thenMap next) : first = next :=
  SignatureNativePrefixCellAttachment.ext past.includeBoth past.assigned old new

/-- A compatible choice of ordinary target maps on the given history. -/
structure TargetCone (target : Algebra theory) where
  stages : ∀ a, StageMap theory (past.stages a) target
  compatible : ∀ {a b} (step : I.reaches a b),
    (past.advance step).after.thenDo (stages b).after = (stages a).after

namespace TargetCone

variable {target : Algebra theory} (data : TargetCone past target)

def carrierCone : Diagram.Cone past.after target.carrier :=
  ⟨fun a => (data.stages a).after, data.compatible⟩

abbrev baseMap := data.carrierCone.factor

theorem before_reads (a : I.Stage) :
    (past.retained.leg a).val.thenMap data.baseMap.val = (data.stages a).before.val :=
  (congrArg (past.stages a).inclusion.val.thenMap (data.carrierCone.reads a)).trans (data.stages a).onSeed

theorem old_reads : past.previous.thenMap data.baseMap.val =
    past.oldInputs.thenMap (target.evaluate data.baseMap).val := by
  apply (past.before.map theory.input).chain.ext
  intro a
  have control : (past.retained.leg a).thenDo data.baseMap = (data.stages a).before :=
    Subtype.ext (before_reads past data a)
  have mapped := (theory.input.map_comp_val (past.retained.leg a) data.baseMap).symm.trans
    (congrArg (fun move => (theory.input.map move).val) control)
  exact (congrArg (fun map => map.thenMap data.baseMap.val) (past.oldOperations.reads a)).trans
    ((congrArg (past.stages a).operation.val.thenMap (data.carrierCone.reads a)).trans
      ((data.stages a).onOperations.trans
        (((congrArg (fun map => map.thenMap (target.evaluate data.baseMap).val) (past.evaluatedInputs.reads a)).trans
          (congrArg (fun map => map.thenMap target.operation.val) mapped)).symm)))

private abbrev nextMap :=
  SignatureNativePrefixRecursiveCellStep.extend past.newFace past.oldInputs past.onFace past.onOld past.overlap_square
    past.boundary past.previous past.operations_agree data.baseMap.val (target.evaluate data.baseMap).val
    (target.evaluates_guard data.baseMap).symm data.old_reads

/-- Every target cocone of partial operations extends through the next
    directed attachment by the target's complete operation. -/
def extend : StageMap theory past.attach target where
  before := data.baseMap
  after := ⟨data.nextMap, SignatureNativePrefixCellAttachment.ext past.includeBoth past.assigned
    data.baseMap.property (target.evaluate data.baseMap).property⟩
  onSeed := rfl
  onOperations := rfl

theorem extend_restrict (a : I.Stage) :
    (past.includeStage a).after.thenDo data.extend.after = (data.stages a).after :=
  Subtype.ext (data.carrierCone.reads a)

theorem extend_unique (other : StageMap theory past.attach target)
    (before : other.before = data.baseMap) : other.after = data.extend.after := by
  apply Subtype.ext
  apply past.attach_ext
  · exact other.onSeed.trans (congrArg Subtype.val before)
  · exact other.onOperations.trans (congrArg (fun move => (target.evaluate move).val) before)

end TargetCone

/-- At a sufficiently supported final limit, continuity must hold
    for the actual comparisons of the two accumulated domains. -/
structure Complete where
  inputIso : Iso (past.before.map theory.input).colimit.total (theory.input.obj past.accumulated).total
  input_reads : inputIso.forward = past.oldInputs
  guardIso : Iso (past.before.map theory.guard).colimit.total (theory.guard.obj past.accumulated).total
  guard_reads : guardIso.forward = past.onFace

def completeFromProbes (input : past.evaluatedInputs.Pointwise) (guard : past.evaluatedGuards.Pointwise) : Complete past :=
  ⟨Diagram.Cone.comparisonIso input, rfl, Diagram.Cone.comparisonIso guard, rfl⟩

namespace Complete

variable {past} (law : Complete past)

private theorem input_roundtrip : (past.oldInputs).thenMap law.inputIso.backward = Map.identityMap _ := by
  apply Map.equal_of_apply_eq
  intro d point
  have named : past.oldInputs.apply point = law.inputIso.forward.apply point :=
    congrArg (fun map => map.apply point) law.input_reads.symm
  exact (congrArg law.inputIso.backward.apply named).trans (law.inputIso.backward_forward point)

private def operation : Move (theory.input.obj past.accumulated) past.accumulated :=
  ⟨law.inputIso.backward.thenMap past.previous, by
    apply Map.equal_of_apply_eq
    intro d point
    let old := law.inputIso.backward.apply point
    have reads : past.oldInputs.apply old = point :=
      (congrArg (fun map => map.apply old) law.input_reads.symm).trans (law.inputIso.forward_backward point)
    exact (congrArg (fun map => map.apply old) past.oldOperations.factor.property).trans
      ((congrArg (fun map => map.apply old) past.evaluatedInputs.factor.property).symm.trans
        (congrArg (theory.input.obj past.accumulated).project.apply reads))⟩

theorem reads_operation : past.oldInputs.thenMap law.operation.val = past.previous :=
  congrArg (fun map => map.thenMap past.previous) law.input_roundtrip

private theorem boundary_agrees : past.newFace.thenMap law.operation.val = past.boundary := by
  have afterOld : past.onFace.thenMap (past.newFace.thenMap law.operation.val) =
      past.onFace.thenMap past.boundary :=
    (congrArg (fun map => map.thenMap law.operation.val) past.overlap_square).trans
      ((congrArg past.onOld.thenMap law.reads_operation).trans past.operations_agree.symm)
  apply Map.equal_of_apply_eq
  intro d point
  let old := law.guardIso.backward.apply point
  have reads : past.onFace.apply old = point :=
    (congrArg (fun map => map.apply old) law.guard_reads.symm).trans (law.guardIso.forward_backward point)
  exact (congrArg (past.newFace.thenMap law.operation.val).apply reads).symm.trans
    ((congrArg (fun map => map.apply old) afterOld).trans (congrArg past.boundary.apply reads))

/-- The directed colimit has the completed operation once both actual
    arity comparisons exhaust it. -/
def algebra : Algebra theory := ⟨past.accumulated, law.operation, law.boundary_agrees⟩

theorem stage_operation (a : I.Stage) :
    (theory.input.map (past.retained.leg a)).val.thenMap law.algebra.operation.val =
      (past.stages a).operation.val.thenMap (past.after.leg a).val :=
  (congrArg (fun map => map.thenMap law.operation.val) (past.evaluatedInputs.reads a)).symm.trans
    ((congrArg ((past.before.map theory.input).leg a).val.thenMap law.reads_operation).trans (past.oldOperations.reads a))

variable {target : Algebra theory} (data : TargetCone past target)

theorem target_preserves : Preserves theory law.algebra target data.baseMap := by
  have afterOld : past.oldInputs.thenMap (law.operation.val.thenMap data.baseMap.val) =
      past.oldInputs.thenMap (target.evaluate data.baseMap).val :=
    (congrArg (fun map => map.thenMap data.baseMap.val) law.reads_operation).trans data.old_reads
  change law.operation.val.thenMap data.baseMap.val = (target.evaluate data.baseMap).val
  apply Map.equal_of_apply_eq
  intro d point
  let old := law.inputIso.backward.apply point
  have reads : past.oldInputs.apply old = point :=
    (congrArg (fun map => map.apply old) law.input_reads.symm).trans (law.inputIso.forward_backward point)
  exact (congrArg (law.operation.val.thenMap data.baseMap.val).apply reads).symm.trans
    ((congrArg (fun map => map.apply old) afterOld).trans (congrArg (target.evaluate data.baseMap).val.apply reads))

end Complete
end History
end
end NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower.Directed
