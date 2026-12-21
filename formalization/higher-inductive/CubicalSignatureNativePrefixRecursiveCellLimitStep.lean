import CubicalSignatureNativePrefixSliceArityContinuity

namespace NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixCellAttachment (pushout seed cell over)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativePrefixRecursiveCellStep (ExactOverlap)

universe u

noncomputable section

variable {A : Context.{u}} (theory : Signature A) (start : Object A)

private abbrev chain := series theory start
private abbrev carrier := final theory start
private abbrev oldInputs := ((chain theory start).map theory.input).colimit
private abbrev oldGuards := ((chain theory start).map theory.guard).colimit
private abbrev newFace := (theory.includeGuard (carrier theory start)).val
private abbrev readOld := ((chain theory start).comparison theory.input).val
private abbrev readGuard := ((chain theory start).comparison theory.guard).val
private abbrev newBoundary := (theory.boundary (carrier theory start)).val
private abbrev oldOperation := (operationCone theory start).factor.val

private theorem each_mono (n : Nat) : Mono (includeStage theory start n).val :=
  (chain theory start).chain.inclusion_mono (step_mono theory start) n

private def retainedGuard : Sequence.Cone (original := (chain theory start).map theory.guard)
    (target := oldInputs theory start) where
  maps n := (theory.includeGuard (carrierAt theory start n)).thenDo (((chain theory start).map theory.input).leg n)
  successor n :=
    (congrArg (fun map => map.thenMap (((chain theory start).map theory.input).leg (n+1)).val)
      (theory.guard_natural (step theory start n))).trans
      (congrArg (theory.includeGuard (carrierAt theory start n)).val.thenMap
        (((chain theory start).map theory.input).chain.inclusion_next n))

private abbrev onOld := (retainedGuard theory start).factor.val

private theorem overlap_square :
    (readGuard theory start).thenMap (newFace theory start) =
      (onOld theory start).thenMap (readOld theory start) := by
  apply ((chain theory start).map theory.guard).chain.ext
  intro n
  exact (congrArg (fun map => map.thenMap (newFace theory start))
    (((chain theory start).comparisonCone theory.guard).reads n)).trans
      ((theory.guard_natural (includeStage theory start n)).trans
        (((congrArg (fun map => map.thenMap (readOld theory start)) ((retainedGuard theory start).reads n)).trans
          (congrArg (theory.includeGuard (carrierAt theory start n)).val.thenMap
            (((chain theory start).comparisonCone theory.input).reads n))).symm))

private theorem complete_overlap :
    ExactOverlap (newFace theory start) (readOld theory start) (readGuard theory start) (onOld theory start) := by
  intro d guarded earlier agrees
  obtain ⟨n, input, rfl⟩ := ((chain theory start).map theory.input).chain.represented earlier
  have now := agrees.trans (congrArg (fun map => map.apply input)
    (((chain theory start).comparisonCone theory.input).reads n))
  obtain ⟨witness, guardEq, inputEq⟩ := theory.overlap (includeStage theory start n) (each_mono theory start n)
    guarded input now
  refine ⟨(((chain theory start).map theory.guard).leg n).val.apply witness, ?_, ?_⟩
  · exact (congrArg (fun map => map.apply witness) (((chain theory start).comparisonCone theory.guard).reads n)).trans guardEq
  · exact (congrArg (fun map => map.apply witness) ((retainedGuard theory start).reads n)).trans
      (congrArg (((chain theory start).map theory.input).leg n).val.apply inputEq)

private theorem operations_agree :
    (readGuard theory start).thenMap (newBoundary theory start) =
      (onOld theory start).thenMap (oldOperation theory start) := by
  apply ((chain theory start).map theory.guard).chain.ext
  intro n
  have guard := theory.boundary_natural (includeStage theory start n)
  have previous := (congrArg (fun map => map.thenMap (oldOperation theory start)) ((retainedGuard theory start).reads n)).trans
    (congrArg (theory.includeGuard (carrierAt theory start n)).val.thenMap ((operationCone theory start).reads n))
  exact (congrArg (fun map => map.thenMap (newBoundary theory start))
    (((chain theory start).comparisonCone theory.guard).reads n)).trans
      (guard.trans (((congrArg (fun map => map.thenMap (includeStage theory start (n+1)).val)
        (installed_guard theory start n)).trans
        (congrArg (theory.boundary (carrierAt theory start n)).val.thenMap ((chain theory start).chain.inclusion_next n))).symm.trans
          previous.symm))

private abbrev includeBoth :=
  SignatureNativePrefixRecursiveCellStep.inclusion (newFace theory start) (readOld theory start)
    (readGuard theory start) (onOld theory start) (overlap_square theory start)

private abbrev assigned :=
  SignatureNativePrefixRecursiveCellStep.assigned (readGuard theory start) (onOld theory start)
    (newBoundary theory start) (oldOperation theory start) (operations_agree theory start)

private theorem assigned_over :
    (assigned theory start).thenMap (carrier theory start).project =
      (includeBoth theory start).thenMap (theory.input.obj (carrier theory start)).project :=
  SignatureNativePrefixCellAttachment.ext (onOld theory start) (readGuard theory start)
    ((theory.boundary (carrier theory start)).property.trans (theory.includeGuard (carrier theory start)).property.symm)
    ((operationCone theory start).factor.property.trans ((chain theory start).comparison theory.input).property.symm)

/-- All previous inputs give a monic domain in the evaluated limit arity.
    The limit may have new inputs, which this actual next pushout attaches. -/
def afterLimit : Stage theory where
  before := carrier theory start
  after := ⟨pushout (includeBoth theory start) (assigned theory start),
    over (includeBoth theory start) (assigned theory start) (carrier theory start).project
      (theory.input.obj (carrier theory start)).project (assigned_over theory start)⟩
  inclusion := ⟨seed (includeBoth theory start) (assigned theory start), rfl⟩
  preserves := SignatureNativePrefixRecursiveCellStep.original_mono (newFace theory start) (readOld theory start)
    (readGuard theory start) (onOld theory start) (overlap_square theory start)
    (theory.guard_mono (carrier theory start))
    ((chain theory start).comparison_mono theory.input (fun n => theory.input_mono _ (each_mono theory start n)))
    (complete_overlap theory start) (newBoundary theory start) (oldOperation theory start) (operations_agree theory start)
  operation := ⟨cell (includeBoth theory start) (assigned theory start), rfl⟩
  boundary_eq := SignatureNativePrefixRecursiveCellStep.operation_boundary (newFace theory start) (readOld theory start)
    (readGuard theory start) (onOld theory start) (overlap_square theory start)
    (newBoundary theory start) (oldOperation theory start) (operations_agree theory start)

theorem afterLimit_preserves (n : Nat) :
    (theory.input.map (includeStage theory start n)).val.thenMap (afterLimit theory start).operation.val =
      ((installed theory start n).val.thenMap (includeStage theory start (n+1)).val).thenMap (afterLimit theory start).inclusion.val := by
  have whole := SignatureNativePrefixRecursiveCellStep.operation_previous (newFace theory start) (readOld theory start)
    (readGuard theory start) (onOld theory start) (overlap_square theory start)
    (newBoundary theory start) (oldOperation theory start) (operations_agree theory start)
  let through := (((chain theory start).map theory.input).leg n).val
  exact (congrArg (fun map => map.thenMap (afterLimit theory start).operation.val)
    (((chain theory start).comparisonCone theory.input).reads n)).symm.trans
      ((congrArg through.thenMap whole).trans
        (congrArg (fun map => map.thenMap (afterLimit theory start).inclusion.val) ((operationCone theory start).reads n)))

section Extend

variable {target : Algebra theory} (incoming : Move start target.carrier)

private theorem target_old :
    (oldOperation theory start).thenMap (extend theory start incoming).val =
      (readOld theory start).thenMap (target.evaluate (extend theory start incoming)).val := by
  apply ((chain theory start).map theory.input).chain.ext
  intro n
  have prior : (includeStage theory start n).thenDo (extend theory start incoming) = evaluateAt incoming n :=
    Subtype.ext (extend_reads theory start incoming n)
  have interpreted := (theory.input.map_comp_val (includeStage theory start n) (extend theory start incoming)).symm.trans
    (congrArg (fun move => (theory.input.map move).val) prior)
  exact (congrArg (fun map => map.thenMap (extend theory start incoming).val) ((operationCone theory start).reads n)).trans
    ((congrArg (installed theory start n).val.thenMap (extend_reads theory start incoming (n+1))).trans
      ((evaluate_operation incoming n).trans
        (((congrArg (fun map => map.thenMap (target.evaluate (extend theory start incoming)).val)
          (((chain theory start).comparisonCone theory.input).reads n)).trans
          (congrArg (fun map => map.thenMap target.operation.val) interpreted)).symm)))

private abbrev nextMap :=
  SignatureNativePrefixRecursiveCellStep.extend (newFace theory start) (readOld theory start)
    (readGuard theory start) (onOld theory start) (overlap_square theory start)
    (newBoundary theory start) (oldOperation theory start) (operations_agree theory start)
    (extend theory start incoming).val (target.evaluate (extend theory start incoming)).val
    (target.evaluates_guard (extend theory start incoming)).symm (target_old theory start incoming)

/-- A target algebra supplies the centre of the next strict extension
    even when the finite-stage arities fail to exhaust the limit. -/
def afterLimitMap : StageMap theory (afterLimit theory start) target where
  before := extend theory start incoming
  after := ⟨nextMap theory start incoming,
    SignatureNativePrefixCellAttachment.ext (includeBoth theory start) (assigned theory start)
      (extend theory start incoming).property (target.evaluate (extend theory start incoming)).property⟩
  onSeed := rfl
  onOperations := rfl

/-- The distinct new arguments at the limit and the old carrier still
    determine every extension uniquely. -/
theorem afterLimitMap_unique (candidate : Move (afterLimit theory start).after target.carrier)
    (seedEq : (afterLimit theory start).inclusion.val.thenMap candidate.val = (extend theory start incoming).val)
    (operationEq : (afterLimit theory start).operation.val.thenMap candidate.val =
      (target.evaluate (extend theory start incoming)).val) :
    candidate = (afterLimitMap theory start incoming).after :=
  Subtype.ext (SignatureNativePrefixCellAttachment.ext (includeBoth theory start) (assigned theory start) seedEq operationEq)

end Extend
end
end NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower
