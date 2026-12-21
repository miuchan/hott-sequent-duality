import CubicalSignatureNativeAttachmentCylinder

namespace NatCubical.Glue.Sections.SignatureNativeAttachmentCylinder

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRelativeMapSpaces (Space restrict fst Product)
open SignatureNativePathInputRule (Clock evaluateCube evaluateCube_natural evaluateCube_map evaluateCube_constant evaluateCube_endpoint)
open SignatureNativePrefixCellAttachment (over ext)
open SignatureNativePrefixLoopPairLifting (Mono LiftsMonos)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixTestEndpointCorner (TestLifting)
open SignatureNativePrefixAttachmentTestMaps (CartesianUnion restriction_lifts pullback_lifts contraction_weak)
open SignatureNativePrefixRecursiveCellAcyclic (Laws)
open SignatureNativePrefixCoherentLoopLifting (contractedOfLifts)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators (ContractedFibres)

universe u

noncomputable section

section NativeMotion

variable {K S A : Context.{u}} {overK : Map K A} {overS : Map S A}
  (motion : RelativeMapHomotopy overK overS)

/-- Interpret a whole native relative path as its actual cylinder map,
    retaining the original parameter across all generalized probes. -/
def fromMotion : Map (Product K Clock.{u}) S where
  apply point := evaluateCube S (motion.line point.1) point.2.down
  natural point sub := (evaluateCube_natural S (motion.line point.1) point.2.down sub).trans
    (congrArg (fun path => evaluateCube S path ((representable 1).restrict point.2.down sub)) (motion.natural point.1 sub))

theorem fromMotion_over : (fromMotion motion).thenMap overS = (fst K Clock).thenMap overK :=
  Map.equal_of_apply_eq fun point => (evaluateCube_map overS (motion.line point.1) point.2.down).trans
    ((congrArg (fun path => evaluateCube A path point.2.down) (motion.lineAt point.1)).trans
      (evaluateCube_constant A (overK.apply point.1) point.2.down))

theorem fromMotion_end (side : Bool) : endpoint (fromMotion motion) side = (motion.atEnd side).value :=
  Map.equal_of_apply_eq fun point => evaluateCube_endpoint S (motion.line point) side

end NativeMotion

variable {K D S A : Context.{u}} (guard : Map K D) (hom : Map (Product K Clock.{u}) S)
  (overD : Map D A) (overS : Map S A)
  (stationary : hom.thenMap overS = (cellFamily guard).thenMap ((fst D Clock).thenMap overD))

abbrev cylinderOver : Map (Cylinder guard hom) A :=
  over (cellFamily guard) hom overS ((fst D Clock).thenMap overD) stationary

include stationary in
private theorem endFits (side : Bool) : (endpoint hom side).thenMap overS = guard.thenMap overD :=
  congrArg (atClock K side).thenMap stationary

abbrev endOver (side : Bool) : Map (End guard hom side) A :=
  over guard (endpoint hom side) overS overD (endFits guard hom overD overS stationary side)

theorem enter_over (side : Bool) : (enter guard hom side).thenMap (cylinderOver guard hom overD overS stationary) =
    endOver guard hom overD overS stationary side :=
  ext guard (endpoint hom side) rfl rfl

section Maps

variable {E P : Context.{u}} (overE : Map E A) (old : Map P (Space overS overE))

private abbrev prior := restrict overS overE (cylinderOver guard hom overD overS stationary) (cylinderSeed guard hom) rfl

private abbrev facePrior (side : Bool) :=
  restrict overS overE (endOver guard hom overD overS stationary side) (endSeed guard hom side) rfl

private abbrev leg (side : Bool) :=
  restrict (endOver guard hom overD overS stationary side) overE (cylinderOver guard hom overD overS stationary)
    (enter guard hom side) (enter_over guard hom overD overS stationary side)

abbrev CylinderMaps := (prior guard hom overD overS stationary overE).pullback old
abbrev EndMaps (side : Bool) := (facePrior guard hom overD overS stationary overE side).pullback old

private theorem leg_reads (side : Bool) :
    (leg guard hom overD overS stationary overE side).thenMap (facePrior guard hom overD overS stationary overE side) =
      prior guard hom overD overS stationary overE := rfl

/-- Restrict a whole map from the cylinder to one original attachment,
    keeping the named seed and parameter strictly fixed. -/
def atEnd (side : Bool) : Map (CylinderMaps guard hom overD overS stationary overE old)
    (EndMaps guard hom overD overS stationary overE old side) where
  apply point := ⟨(point.val.1, (leg guard hom overD overS stationary overE side).apply point.val.2),
    (congrArg (fun f => f.apply point.val.2) (leg_reads guard hom overD overS stationary overE side)).trans point.property⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((leg guard hom overD overS stationary overE side).natural point.val.2 sub))

variable (side : Bool)

private abbrev endForget := (facePrior guard hom overD overS stationary overE side).pullbackForget old

private abbrev liftChart := (leg guard hom overD overS stationary overE side).pullback
  (endForget guard hom overD overS stationary overE old side)

private def pack : Map (CylinderMaps guard hom overD overS stationary overE old)
    (liftChart guard hom overD overS stationary overE old side) where
  apply point := ⟨((atEnd guard hom overD overS stationary overE old side).apply point, point.val.2), rfl⟩
  natural point sub := Subtype.ext (Prod.ext ((atEnd guard hom overD overS stationary overE old side).natural point sub) rfl)

private def unpack : Map (liftChart guard hom overD overS stationary overE old side)
    (CylinderMaps guard hom overD overS stationary overE old) where
  apply point := ⟨(point.val.1.val.1, point.val.2),
    ((congrArg (fun f => f.apply point.val.2) (leg_reads guard hom overD overS stationary overE side)).symm.trans
      (congrArg (facePrior guard hom overD overS stationary overE side).apply point.property)).trans point.val.1.property⟩
  natural _ _ := Subtype.ext rfl

private theorem unpack_reads (data : (liftChart guard hom overD overS stationary overE old side).At d) :
    (atEnd guard hom overD overS stationary overE old side).apply
      ((unpack guard hom overD overS stationary overE old side).apply data) = data.val.1 :=
  Subtype.ext (Prod.ext rfl data.property)

private theorem unpack_pack (data : (CylinderMaps guard hom overD overS stationary overE old).At d) :
    (unpack guard hom overD overS stationary overE old side).apply
      ((pack guard hom overD overS stationary overE old side).apply data) = data := rfl

/-- Fixing the old seed is literal base change of the whole mapping
    restriction along the endpoint attachment. -/
def chart : Iso (CylinderMaps guard hom overD overS stationary overE old)
    (liftChart guard hom overD overS stationary overE old side) where
  forward := pack guard hom overD overS stationary overE old side
  backward := unpack guard hom overD overS stationary overE old side
  backward_forward := unpack_pack guard hom overD overS stationary overE old side
  forward_backward data := Subtype.ext (Prod.ext (unpack_reads guard hom overD overS stationary overE old side data) rfl)

theorem atEnd_lifts {test : Tests.{u}} (laws : Laws test.weak) (cartesian : CartesianUnion test)
    (lifting : TestLifting test) (mono : Mono guard) (endWeak : test.weak (clockEnd.{u} side))
    (fibrant : test.relative overE) : LiftsMonos (atEnd guard hom overD overS stationary overE old side) := by
  let full := leg guard hom overD overS stationary overE side
  let earlier := endForget guard hom overD overS stationary overE old side
  have ordinary : LiftsMonos full := restriction_lifts (endOver guard hom overD overS stationary side)
    (cylinderOver guard hom overD overS stationary) overE (enter guard hom side)
    (enter_over guard hom overD overS stationary side) lifting cartesian
    (enter_mono guard hom side mono) (enter_weak guard hom side mono laws cartesian endWeak) fibrant
  have pull : LiftsMonos (full.pullbackProjection earlier) := pullback_lifts full earlier ordinary
  intro K L name nameMono prescribed goal correct
  let presentation := chart guard hom overD overS stationary overE old side
  have lower : (prescribed.thenMap presentation.forward).thenMap (full.pullbackProjection earlier) = name.thenMap goal := correct
  obtain ⟨lift, read, coordinate⟩ := pull name nameMono (prescribed.thenMap presentation.forward) goal lower
  have fixed : name.thenMap (lift.thenMap presentation.backward) = prescribed := by
    apply Map.equal_of_apply_eq
    intro d point
    have same : lift.apply (name.apply point) = presentation.forward.apply (prescribed.apply point) :=
      congrArg (fun f => f.apply point) read
    exact (congrArg presentation.backward.apply same).trans (presentation.backward_forward (prescribed.apply point))
  have projection : presentation.backward.thenMap (atEnd guard hom overD overS stationary overE old side) =
      (full.pullbackProjection earlier) :=
    Map.equal_of_apply_eq fun point => unpack_reads guard hom overD overS stationary overE old side point
  exact ⟨lift.thenMap presentation.backward, fixed, (congrArg lift.thenMap projection).trans coordinate⟩

/-- The whole relative map spaces for the endpoint attachments receive
    a common lift space with natural vertical contractions on both legs. -/
def atEnd_contract {test : Tests.{u}} (laws : Laws test.weak) (cartesian : CartesianUnion test)
    (lifting : TestLifting test) (mono : Mono guard) (endWeak : test.weak (clockEnd.{u} side))
    (fibrant : test.relative overE) : ContractedFibres (atEnd guard hom overD overS stationary overE old side) :=
  contractedOfLifts _ (atEnd_lifts guard hom overD overS stationary overE old side laws cartesian lifting mono endWeak fibrant)

theorem atEnd_weak {test : Tests.{u}} (homotopy : SignatureNativePrefixSliceTestHomotopies.Laws test)
    (laws : Laws test.weak) (cartesian : CartesianUnion test) (lifting : TestLifting test) (mono : Mono guard)
    (endWeak : test.weak (clockEnd.{u} side)) (fibrant : test.relative overE) :
    test.weak (atEnd guard hom overD overS stationary overE old side) :=
  contraction_weak homotopy _ (atEnd_contract guard hom overD overS stationary overE old side laws cartesian lifting mono endWeak fibrant)

section Targets

variable {F : Context.{u}} (overF : Map F A) (map : Map E F) (onBase : map.thenMap overF = overE)

private def postCube {T : Context.{u}} (source : Map T A) : Map (Space source overE) (Space source overF) where
  apply cube := ⟨cube.val.thenMap map, (congrArg cube.val.thenMap onBase).trans cube.property⟩
  natural _ _ := Subtype.ext rfl

abbrev movedOld := old.thenMap (postCube overE overF map onBase overS)

def mapCylinder : Map (CylinderMaps guard hom overD overS stationary overE old)
    (CylinderMaps guard hom overD overS stationary overF (movedOld overS overE old overF map onBase)) where
  apply value := ⟨(value.val.1,
    (postCube overE overF map onBase (cylinderOver guard hom overD overS stationary)).apply value.val.2),
    congrArg (postCube overE overF map onBase overS).apply value.property⟩
  natural _ _ := Subtype.ext rfl

def mapEnd : Map (EndMaps guard hom overD overS stationary overE old side)
    (EndMaps guard hom overD overS stationary overF (movedOld overS overE old overF map onBase) side) where
  apply value := ⟨(value.val.1,
    (postCube overE overF map onBase (endOver guard hom overD overS stationary side)).apply value.val.2),
    congrArg (postCube overE overF map onBase overS).apply value.property⟩
  natural _ _ := Subtype.ext rfl

/-- Both legs of the comparison are strictly natural in maps of target
    displays, with each named seed map postcomposed by the same arrow. -/
theorem atEnd_target_natural :
    (mapCylinder guard hom overD overS stationary overE old overF map onBase).thenMap
      (atEnd guard hom overD overS stationary overF (movedOld overS overE old overF map onBase) side) =
    (atEnd guard hom overD overS stationary overE old side).thenMap
      (mapEnd guard hom overD overS stationary overE old side overF map onBase) :=
  Map.equal_of_apply_eq fun _ => Subtype.ext rfl

end Targets

end Maps
end
end NatCubical.Glue.Sections.SignatureNativeAttachmentCylinder
