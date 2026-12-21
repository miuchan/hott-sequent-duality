import CubicalSignatureNativeDirectedMappingFamilies
import CubicalSignatureNativePrefixOrdinalCellAssembly

namespace NatCubical.Glue.Sections.SignatureNativeOrdinalAttachmentMapping

open BoundSides (CubeSub)
open PrincipalMatching (DirectedStages OrdinalShape)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixDirectedSlice (Cocone)
open SignatureNativePrefixRecursiveCellTower (Signature Stage)
open SignatureNativePrefixRecursiveCellTower.Directed (History)
open SignatureNativeDirectedMappingFamilies
  (Cube mapping compatibleMapping reindexCube stageLeg tensor nameProduct readProduct pullParameter pullParameter_name
    nameProduct_stage readProduct_name nameProduct_read)
open SignatureNativeGuardedCellCorners (precompose)
open SignatureNativeAttachmentMappingFamilies (joinCube joinCube_seed joinCube_cell joinCube_ext)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {A E : Context.{u}} {I : DirectedStages.{u}} {theory : Signature A}
variable (past : History theory I)

/-- The old input cubes are read on their original domains, before
    the relevant constructor was attached. -/
def operationStages {d : Nat} (cones : (compatibleMapping past.after.chain E).At d) :
    (compatibleMapping (past.before.map theory.input).chain E).At d where
  maps a := (precompose (past.stages a).operation.val E).apply (cones.maps a)
  compatible {a b} step := by
    let before := (theory.input.map (past.advance step).before).val
    let after := (past.advance step).after.val
    let old := (past.stages a).operation.val
    let fresh := (past.stages b).operation.val
    have agrees : before.thenMap fresh = old.thenMap after := (past.advance step).operationSquare.symm
    exact (congrArg (fun move => (precompose move E).apply (cones.maps b)) agrees).trans
      (congrArg (precompose old E).apply (cones.compatible step))

theorem operationStages_reindex {d e : Nat} (cones : (compatibleMapping past.after.chain E).At d)
    (sub : CubeSub d e) :
    operationStages past ((compatibleMapping past.after.chain E).restrict cones sub) =
      (compatibleMapping (past.before.map theory.input).chain E).restrict (operationStages past cones) sub :=
  Cocone.ext rfl

variable (complete : past.Complete)

/-- The completed carrier uses exactly the original directed
    attachment history. The operation is not needed for this carrier comparison. -/
def completionIso : Iso (mapping complete.algebra.carrier.total E) (compatibleMapping past.after.chain E) :=
  SignatureNativeDirectedMappingFamilies.iso past.after.chain E

/-- Name the whole operation cube from the actual older operations,
    using the verified exhaustion of the final input domain. -/
def nameOperation {d : Nat} (cones : (compatibleMapping past.after.chain E).At d) :
    Cube (theory.input.obj complete.algebra.carrier).total E d :=
  (precompose complete.inputIso.backward E).apply (nameProduct (operationStages past cones))

theorem nameOperation_read {d : Nat} (cones : (compatibleMapping past.after.chain E).At d) (a : I.Stage) :
    (precompose (theory.input.map (past.retained.leg a)).val E).apply (nameOperation past complete cones) =
      (operationStages past cones).maps a := by
  let inputChain := (past.before.map theory.input).chain
  have read : (inputChain.inclusion a).thenMap complete.inputIso.forward = (theory.input.map (past.retained.leg a)).val :=
    (congrArg (inputChain.inclusion a).thenMap complete.input_reads).trans (past.evaluatedInputs.reads a)
  have cancel : ((theory.input.map (past.retained.leg a)).val).thenMap complete.inputIso.backward = inputChain.inclusion a :=
    (congrArg (fun move => move.thenMap complete.inputIso.backward) read.symm).trans
      (Map.equal_of_apply_eq fun point => complete.inputIso.backward_forward ((inputChain.inclusion a).apply point))
  exact (congrArg (fun move => (precompose move E).apply (nameProduct (operationStages past cones))) cancel).trans
    (nameProduct_stage (operationStages past cones) a)

theorem nameOperation_natural {d e : Nat} (cones : (compatibleMapping past.after.chain E).At d)
    (sub : CubeSub d e) :
    nameOperation past complete ((compatibleMapping past.after.chain E).restrict cones sub) =
      (mapping (theory.input.obj complete.algebra.carrier).total E).restrict (nameOperation past complete cones) sub := by
  unfold nameOperation
  rw [operationStages_reindex]
  exact congrArg (precompose complete.inputIso.backward E).apply
    (pullParameter_name (cubeMap sub) (operationStages past cones))

/-- The operation read from all original stages is the actual
    completed operation followed by the entire named carrier map. -/
theorem nameOperation_is_completed {d : Nat} (cones : (compatibleMapping past.after.chain E).At d) :
    nameOperation past complete cones =
      (precompose complete.algebra.operation.val E).apply ((completionIso past complete).backward.apply cones) := by
  let inputs := (past.before.map theory.input).chain
  have equal : (precompose complete.inputIso.forward E).apply (nameOperation past complete cones) =
      (precompose (complete.inputIso.forward.thenMap complete.algebra.operation.val) E).apply (nameProduct cones) := by
    apply SignatureNativeDirectedMappingFamilies.product_ext inputs (representable d)
    intro a
    have atInput : (inputs.inclusion a).thenMap complete.inputIso.forward = (theory.input.map (past.retained.leg a)).val :=
      (congrArg (inputs.inclusion a).thenMap complete.input_reads).trans (past.evaluatedInputs.reads a)
    have fromCompleted :
        (precompose (((inputs.inclusion a).thenMap complete.inputIso.forward).thenMap complete.algebra.operation.val) E).apply
          (nameProduct cones) = (operationStages past cones).maps a :=
      (congrArg (fun move => (precompose (move.thenMap complete.algebra.operation.val) E).apply (nameProduct cones))
        atInput).trans ((congrArg (fun move => (precompose move E).apply (nameProduct cones))
          (complete.stage_operation a)).trans
          (congrArg (precompose (past.stages a).operation.val E).apply (nameProduct_stage cones a)))
    exact ((congrArg (fun move => (precompose move E).apply (nameOperation past complete cones)) atInput).trans
      (nameOperation_read past complete cones a)).trans fromCompleted.symm
  apply Map.equal_of_apply_eq
  intro e point
  have cancel := complete.inputIso.forward_backward point.1
  exact (congrArg (fun site => (nameOperation past complete cones).apply (site, point.2)) cancel.symm).trans
    ((congrArg (fun map => map.apply (complete.inputIso.backward.apply point.1, point.2)) equal).trans
      (congrArg (fun site => (nameProduct cones).apply (complete.algebra.operation.val.apply site, point.2)) cancel))

section Attachment

open SignatureNativePrefixRecursiveCellStep (inclusion assigned includeFace includeOld)

private abbrev newFace := (theory.includeGuard past.accumulated).val
private abbrev oldInputs := past.evaluatedInputs.factor.val
private abbrev onFace := past.evaluatedGuards.factor.val
private abbrev onOld := past.guardedInput.factor.val
private abbrev boundary := (theory.boundary past.accumulated).val
private abbrev previous := past.oldOperations.factor.val

private abbrev fullGuard := inclusion (newFace past) (oldInputs past) (onFace past) (onOld past) past.overlap_square
private abbrev fullBoundary := assigned (onFace past) (onOld past) (boundary past) (previous past) past.operations_agree

/-- Maps from an actual next attachment retain the prior carrier map
    and the entire new arity, including probes not represented at an
    earlier stage. Only guard fit and earlier operation fit are required. -/
structure CutCube (d : Nat) where
  earlier : (compatibleMapping past.after.chain E).At d
  fresh : Cube (theory.input.obj past.accumulated).total E d
  guard : (precompose (boundary past) E).apply (nameProduct earlier) = (precompose (newFace past) E).apply fresh
  retained : ∀ a, (precompose (theory.input.map (past.retained.leg a)).val E).apply fresh =
    (operationStages past earlier).maps a

namespace CutCube

variable {past} {d : Nat} (data : CutCube (E := E) past d)

theorem ext {first next : CutCube (E := E) past d} (earlier : first.earlier = next.earlier)
    (fresh : first.fresh = next.fresh) : first = next := by
  cases first
  cases next
  cases earlier
  cases fresh
  rfl

private theorem old_fit :
    (precompose (previous past) E).apply (nameProduct data.earlier) = (precompose (oldInputs past) E).apply data.fresh := by
  let inputs := (past.before.map theory.input).chain
  apply SignatureNativeDirectedMappingFamilies.product_ext inputs (representable d)
  intro a
  have onPrior :
      (precompose ((inputs.inclusion a).thenMap (previous past)) E).apply (nameProduct data.earlier) =
        (operationStages past data.earlier).maps a :=
    (congrArg (fun move => (precompose move E).apply (nameProduct data.earlier)) (past.oldOperations.reads a)).trans
      (congrArg (precompose (past.stages a).operation.val E).apply (nameProduct_stage data.earlier a))
  have onFresh : (precompose ((inputs.inclusion a).thenMap (oldInputs past)) E).apply data.fresh =
      (operationStages past data.earlier).maps a :=
    (congrArg (fun move => (precompose move E).apply data.fresh) (past.evaluatedInputs.reads a)).trans (data.retained a)
  exact onPrior.trans onFresh.symm

private theorem fit :
    (precompose (fullBoundary past) E).apply (nameProduct data.earlier) =
      (precompose (fullGuard past) E).apply data.fresh :=
  joinCube_ext (onOld past) (onFace past) data.guard data.old_fit

def name : Cube past.attach.after.total E d :=
  joinCube (fullGuard past) (fullBoundary past) (nameProduct data.earlier) data.fresh data.fit

theorem name_earlier : (precompose past.attach.inclusion.val E).apply data.name = nameProduct data.earlier :=
  joinCube_seed (fullGuard past) (fullBoundary past) _ _ data.fit

theorem name_fresh : (precompose past.attach.operation.val E).apply data.name = data.fresh :=
  joinCube_cell (fullGuard past) (fullBoundary past) _ _ data.fit

theorem name_earlier_stage (a : I.Stage) :
    (precompose (past.includeStage a).after.val E).apply data.name = data.earlier.maps a :=
  (congrArg (precompose (past.after.leg a).val E).apply data.name_earlier).trans (nameProduct_stage data.earlier a)

def read (cube : Cube past.attach.after.total E d) : CutCube (E := E) past d where
  earlier := readProduct ((precompose past.attach.inclusion.val E).apply cube)
  fresh := (precompose past.attach.operation.val E).apply cube
  guard := (congrArg (precompose (boundary past) E).apply (nameProduct_read
    ((precompose past.attach.inclusion.val E).apply cube))).trans
      (congrArg (fun move => (precompose move E).apply cube) past.attach.boundary_eq.symm)
  retained a := congrArg (fun move => (precompose move E).apply cube) (past.reads_earlier a)

theorem read_name : read data.name = data :=
  ext ((congrArg readProduct data.name_earlier).trans (readProduct_name data.earlier)) data.name_fresh

theorem name_read (cube : Cube past.attach.after.total E d) : (read cube).name = cube :=
  joinCube_ext (fullGuard past) (fullBoundary past)
    (((read cube).name_earlier).trans (nameProduct_read ((precompose past.attach.inclusion.val E).apply cube)))
    (read cube).name_fresh

def restrict {e : Nat} (sub : CubeSub d e) : CutCube (E := E) past e where
  earlier := (compatibleMapping past.after.chain E).restrict data.earlier sub
  fresh := reindexCube data.fresh sub
  guard := (congrArg (precompose (boundary past) E).apply (pullParameter_name (cubeMap sub) data.earlier)).trans
      (congrArg (fun cube => reindexCube cube sub) data.guard)
  retained a := congrArg (fun cube => reindexCube cube sub) (data.retained a)

theorem name_restrict {e : Nat} (sub : CubeSub d e) :
    (data.restrict sub).name = reindexCube data.name sub :=
  joinCube_ext (fullGuard past) (fullBoundary past)
    ((data.restrict sub).name_earlier.trans ((pullParameter_name (cubeMap sub) data.earlier).trans
      (congrArg (fun cube => reindexCube cube sub) data.name_earlier).symm))
    ((data.restrict sub).name_fresh.trans (congrArg (fun cube => reindexCube cube sub) data.name_fresh).symm)

end CutCube

def cutMapping : Presheaf.{u+1} where
  At := CutCube (E := E) past
  restrict data sub := data.restrict sub
  identity data := by
    apply CutCube.ext
    · exact (compatibleMapping past.after.chain E).identity data.earlier
    · exact (mapping (theory.input.obj past.accumulated).total E).identity data.fresh
  compose data first next := by
    apply CutCube.ext
    · exact (compatibleMapping past.after.chain E).compose data.earlier first next
    · exact (mapping (theory.input.obj past.accumulated).total E).compose data.fresh first next
  congruent := by
    intro d e data first next same
    apply CutCube.ext
    · exact (compatibleMapping past.after.chain E).congruent data.earlier same
    · exact (mapping (theory.input.obj past.accumulated).total E).congruent data.fresh same

/-- Independent natural data for every cube of an actual ordinal cut. -/
def cutIso : Iso (mapping past.attach.after.total E) (cutMapping (E := E) past) where
  forward := ⟨CutCube.read, fun _ _ => CutCube.ext rfl rfl⟩
  backward := ⟨CutCube.name, fun data sub => (data.name_restrict sub).symm⟩
  backward_forward := CutCube.name_read
  forward_backward := CutCube.read_name

end Attachment

section Ordinal

variable {O : OrdinalShape.{u}} (base : Stage theory) (start : O.Index)

open SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage (stage stage_from_predecessors strictPredecessors first_stage)

abbrev originalHistory := SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.history (O := O) theory base start

/-- The actual `FromStage` final carrier map consists of a compatible
    map cube on each of its original well-founded cuts. -/
abbrev fromStageIso (complete : (originalHistory (theory := theory) base start).Complete) :
    Iso (mapping complete.algebra.carrier.total E) (compatibleMapping (originalHistory (theory := theory) base start).after.chain E) :=
  completionIso (originalHistory (theory := theory) base start) complete

/-- At each nonempty ordinal cut the independent data is read on the
    actual attachment of all strict predecessors, using the same
    arity and guard as the original construction. -/
def fromStageCutIso (cut : O.Index) (hasEarlier : Nonempty {a : O.Index // O.before a cut}) :
    Iso (mapping (stage (O := O) (theory := theory) (base := base) cut).after.total E)
      (cutMapping (E := E) (strictPredecessors (O := O) (theory := theory) (base := base) cut hasEarlier)) := by
  rw [stage_from_predecessors (O := O) (theory := theory) (base := base) cut hasEarlier]
  exact cutIso _

/-- Each cut records either the map on the actual initial attachment
    or the guarded arity map and all compatible predecessor reads. -/
def cutDescription (cut : O.Index) : Presheaf.{u+1} := by
  classical
  exact if hasEarlier : Nonempty {a : O.Index // O.before a cut} then
    cutMapping (E := E) (strictPredecessors (O := O) (theory := theory) (base := base) cut hasEarlier)
  else mapping base.after.total E

def cutDescriptionIso (cut : O.Index) :
    Iso (mapping (stage (O := O) (theory := theory) (base := base) cut).after.total E)
      (cutDescription (E := E) base cut) := by
  unfold cutDescription
  split
  · exact fromStageCutIso base cut ‹_›
  · rw [first_stage (O := O) (theory := theory) (base := base) ‹_›]
    exact ⟨Map.identityMap _, Map.identityMap _, fun _ => rfl, fun _ => rfl⟩

variable (E)

/-- These are the independent attachment charts at all original
    cuts, required to agree under the actual stage transitions. -/
structure AllCutCubes (d : Nat) where
  atCut : ∀ cut : O.Index, (cutDescription (E := E) base cut).At d
  agrees : ∀ {a b : O.Index} (step : O.atOrBefore a b),
    (precompose ((originalHistory (theory := theory) base start).advance step).after.val E).apply
        ((cutDescriptionIso (E := E) base b).backward.apply (atCut b)) =
      (cutDescriptionIso (E := E) base a).backward.apply (atCut a)

namespace AllCutCubes

variable {base E start} {d : Nat} (data : AllCutCubes (theory := theory) (E := E) base start d)

theorem ext {first next : AllCutCubes (theory := theory) (E := E) base start d} (same : first.atCut = next.atCut) :
    first = next := by
  cases first
  cases next
  cases same
  rfl

def restrict {e : Nat} (sub : CubeSub d e) : AllCutCubes (theory := theory) (E := E) base start e where
  atCut a := (cutDescription (E := E) base a).restrict (data.atCut a) sub
  agrees {a b} step := by
    have before := (cutDescriptionIso (E := E) base a).backward.natural (data.atCut a) sub
    have after := (cutDescriptionIso (E := E) base b).backward.natural (data.atCut b) sub
    exact (congrArg (precompose ((originalHistory (theory := theory) base start).advance step).after.val E).apply after.symm).trans
      ((congrArg (fun cube => reindexCube cube sub) (data.agrees step)).trans before)

def name : (compatibleMapping (originalHistory (theory := theory) base start).after.chain E).At d :=
  ⟨fun a => (cutDescriptionIso (E := E) base a).backward.apply (data.atCut a), data.agrees⟩

def read (stageMaps : (compatibleMapping (originalHistory (theory := theory) base start).after.chain E).At d) :
    AllCutCubes (theory := theory) (E := E) base start d where
  atCut a := (cutDescriptionIso (E := E) base a).forward.apply (stageMaps.maps a)
  agrees {a b} step := by
    have before := (cutDescriptionIso (E := E) base a).backward_forward (stageMaps.maps a)
    have after := (cutDescriptionIso (E := E) base b).backward_forward (stageMaps.maps b)
    exact (congrArg (precompose ((originalHistory (theory := theory) base start).advance step).after.val E).apply after).trans
      ((stageMaps.compatible step).trans before.symm)

theorem read_name : read data.name = data :=
  ext (funext fun a => (cutDescriptionIso (E := E) base a).forward_backward (data.atCut a))

theorem name_read (stageMaps : (compatibleMapping (originalHistory (theory := theory) base start).after.chain E).At d) :
    (read stageMaps).name = stageMaps :=
  Cocone.ext (funext fun a => (cutDescriptionIso (E := E) base a).backward_forward (stageMaps.maps a))

end AllCutCubes

def allCutMapping : Presheaf.{u+1} where
  At := AllCutCubes (theory := theory) (E := E) base start
  restrict data sub := data.restrict sub
  identity data := AllCutCubes.ext (funext fun a => (cutDescription (E := E) base a).identity (data.atCut a))
  compose data first next :=
    AllCutCubes.ext (funext fun a => (cutDescription (E := E) base a).compose (data.atCut a) first next)
  congruent := by
    intro d e data first next same
    exact AllCutCubes.ext (funext fun a => (cutDescription (E := E) base a).congruent (data.atCut a) same)

def allCutIso : Iso (compatibleMapping (originalHistory (theory := theory) base start).after.chain E) (allCutMapping (E := E) base start) where
  forward := ⟨AllCutCubes.read, fun stageMaps sub =>
    AllCutCubes.ext (funext fun a => (cutDescriptionIso (E := E) base a).forward.natural (stageMaps.maps a) sub)⟩
  backward := ⟨AllCutCubes.name, fun data sub =>
    Cocone.ext (funext fun a => (cutDescriptionIso (E := E) base a).backward.natural (data.atCut a) sub)⟩
  backward_forward := AllCutCubes.name_read
  forward_backward := AllCutCubes.read_name

/-- Read a whole map on the completed ordinal attachment tower as
    compatible original cut charts, at every exterior degree. -/
def completedCutsIso (complete : (originalHistory (theory := theory) base start).Complete) :
    Iso (mapping complete.algebra.carrier.total E) (allCutMapping (E := E) base start) where
  forward := (fromStageIso (E := E) base start complete).forward.thenMap (allCutIso (E := E) base start).forward
  backward := (allCutIso (E := E) base start).backward.thenMap (fromStageIso (E := E) base start complete).backward
  backward_forward cube :=
    (congrArg (fromStageIso (E := E) base start complete).backward.apply
      ((allCutIso (E := E) base start).backward_forward _)).trans ((fromStageIso (E := E) base start complete).backward_forward cube)
  forward_backward cuts :=
    (congrArg (allCutIso (E := E) base start).forward.apply
      ((fromStageIso (E := E) base start complete).forward_backward _)).trans ((allCutIso (E := E) base start).forward_backward cuts)

end Ordinal
end
end NatCubical.Glue.Sections.SignatureNativeOrdinalAttachmentMapping
