import CubicalSignatureNativePrefixOrdinalAttachmentWeak
import CubicalSignatureNativeRelativeKanCompletion
import CubicalSignatureNativeRelativeKanBoxWeak

namespace NatCubical.Glue.Sections.SignatureNativeRelativeKanCompletion

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object)
open SignatureNativePrefixRecursiveCellTower.Directed (History WeakLaws)
open SignatureNativePrefixRecursiveCellTower.Ordinal
open SignatureNativePrefixRecursiveCellAcyclic (WeakClass)
open SignatureNativeRelativeKanBoxSignature (signature firstStage Boundary)
open SignatureNativeRelativeKanBoxContinuity (BoxSupport)
open SignatureNativeRelativeKanBoxWeak (cap cylinder cylinder_boundary cylinder_change
  cylinder_lower cylinder_upper inverseOfStable)
open SignatureNativePrefixRecursiveCellStep (Domain inclusion inclusion_mono includeFace includeOld assigned)
open SignatureNativePrefixCellAttachment (seed)
open SignatureNativePrefixRecursiveCellAcyclic (IsPushout)
open SignatureNativePrefixSliceTestHomotopies (Laws inverse_weak)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixLoopPairLifting (Mono)
open PrincipalMatching

universe u

noncomputable section

variable {A : Context.{u}} {weak : WeakClass.{u}}

/-- Test the actual first box attachment and each actual subsequent
    attachment. The completed relative Kan extension then has a weak seed map. -/
theorem seedUnit_weak_of_attachment (laws : WeakLaws weak) (seed : Object A)
    (firstWeak : weak (firstStage seed).inclusion.val)
    (attachWeak : FromStage.AttachmentWeak weak (firstStage seed) (SupportOrdinal.shape BoxSupport.{u})) :
    weak (seedUnit seed).val :=
  unit_weak_of_attachment laws seed (SupportOrdinal.least (Support := BoxSupport.{u}))
    firstWeak attachWeak (completed seed)

section HistoryAttachment

variable {A : Context.{u}} {I : DirectedStages.{u}} (past : History (signature A) I)

private abbrev newFace := ((signature A).includeGuard past.accumulated).val
private abbrev oldInputs := past.evaluatedInputs.factor.val
private abbrev onFace := past.evaluatedGuards.factor.val
private abbrev onOld := past.guardedInput.factor.val
private abbrev attachDomain := Domain (onFace past) (onOld past)
private abbrev attachMap := inclusion (newFace past) (oldInputs past) (onFace past) (onOld past) past.overlap_square

private theorem attaches_mono : Mono (attachMap past) :=
  inclusion_mono _ _ _ _ _ ((signature A).guard_mono _)
    (past.evaluatedInputs.factor_mono (fun a => (signature A).input_mono _ (past.retained_mono a)))
    past.complete_overlap

private theorem old_inputs_stable {d : Nat} (old : ((past.before.map (signature A).input).colimit.total).At d) :
    ∃ moved : ((past.before.map (signature A).input).colimit.total).At (d+1),
      (oldInputs past).apply moved = (cylinder past.accumulated).line ((oldInputs past).apply old) := by
  obtain ⟨stage, prior, rfl⟩ := (past.before.map (signature A).input).chain.represented old
  let atStage := cylinder (past.stages stage).before
  let leg := (past.before.map (signature A).input).leg stage
  refine ⟨leg.val.apply (atStage.line prior), ?_⟩
  exact (congrArg (fun map => map.apply (atStage.line prior)) (past.evaluatedInputs.reads stage)).trans
    ((cylinder_change (past.retained.leg stage) prior).trans
      (congrArg (cylinder past.accumulated).line
        (congrArg (fun map => map.apply prior) (past.evaluatedInputs.reads stage)).symm))

private theorem attach_stable {d : Nat} (point : (attachDomain past).At d) :
    ∃ moved : (attachDomain past).At (d+1),
      (attachMap past).apply moved = (cylinder past.accumulated).line ((attachMap past).apply point) := by
  induction point using Quot.ind with
  | mk point =>
    cases point with
    | inl face =>
      let moved : (Boundary past.accumulated).At (d+1) :=
        ⟨(cylinder past.accumulated).line face.val, cylinder_boundary past.accumulated face.val face.property⟩
      exact ⟨(includeFace (onFace past) (onOld past)).apply moved, rfl⟩
    | inr old =>
      obtain ⟨moved, reads⟩ := old_inputs_stable past old
      exact ⟨(includeOld (onFace past) (onOld past)).apply moved, reads⟩

theorem historyAttachWeak {test : Tests.{u}} (clock : Laws test)
    (pushouts : SignatureNativePrefixRecursiveCellAcyclic.Laws (fun {_ _} map => test.weak map)) :
    test.weak past.attach.inclusion.val := by
  let hom := inverseOfStable (attachMap past) (attaches_mono past) (cylinder past.accumulated)
    ((cap past.accumulated).thenMap (includeFace (onFace past) (onOld past)))
    (cylinder_lower past.accumulated) (cylinder_upper past.accumulated) (attach_stable past)
  let glue := assigned (onFace past) (onOld past) ((signature A).boundary past.accumulated).val
    past.oldOperations.factor.val past.operations_agree
  change test.weak (seed (attachMap past) glue)
  exact pushouts.pushout (IsPushout.literal (attachMap past) glue) (attaches_mono past) (inverse_weak clock hom)

end HistoryAttachment

/-- The complete relative Kan replacement has a weak seed map under the
    ambient test laws. Clock contraction preserves each original guarded
    point and the image of every previously attached box. -/
theorem seedUnit_weak {test : Tests.{u}} (clock : Laws test)
    (laws : WeakLaws (fun {_ _} map => test.weak map)) (seed : Object A) :
    test.weak (seedUnit seed).val :=
  seedUnit_weak_of_attachment laws seed
    (SignatureNativeRelativeKanBoxWeak.firstWeak seed clock laws.step)
    (fun cut available =>
      historyAttachWeak (FromStage.strictPredecessors (O := SupportOrdinal.shape BoxSupport.{u})
        (signature A) (firstStage seed) cut available) clock laws.step)

end
end NatCubical.Glue.Sections.SignatureNativeRelativeKanCompletion
