import CubicalSignatureNativePrefixCodeLineUnitPullbacks
import CubicalSignatureNativePrefixCodeLinePairPath
import CubicalSignatureNativePrefixCodeLinePathLegs

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLineUnitPaths

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths Diagram)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixUniversePaths
  (apex apex_ext sourceFamily line lowerCap lowerCap_over left trajectory trajectory_projects)
open SignatureNativePrefixCodeLineModels (Model Arrow)
open SignatureNativePrefixCodeLineLimits (SignedArrow extendedCarrier)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativePrefixCodeLinePairPath (endpointArrow apex_at_signed)
open SignatureNativePrefixCylinders (signed cylinder)
open SignatureNativePrefixCodeLineUnitPullbacks (unitEnds unit_ext preserves_thin isomorphic_to_unit_thin)
open SignatureNativePointedRoofs (unitFamily)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open CubicalMaps (Iso)
open BrownMappingPaths (endpoint)
open BrownDenominators (UniformFillers)

universe u x y

noncomputable section

abbrev UnitIso {A : Context.{u}} (family : Fibrant.{u+1,u} A) :=
  { iso : Iso family.family.total (unitFamily A).family.total //
    iso.forward.thenMap (unitFamily A).family.projection = family.family.projection }

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  (S : Shape P)

section UnitApex

local notation "UniverseModel" => SignatureNativePrefixUniverseModels.Model
local notation "UniverseArrow" => SignatureNativePrefixUniverseModels.Arrow

variable {X Y : C.Obj}
  (f : UniverseArrow (⟨X, unitFamily (S.space X)⟩ : UniverseModel S) (⟨Y, unitFamily (S.space Y)⟩ : UniverseModel S))

private abbrev ApexBase := S.space (P f.old).apex

private theorem apex_thin {d : Nat} {before after : (apex f).total.At d} (same : before.1 = after.1) : before = after := by
  apply apex_ext f same
  · exact unit_ext (((left f).value.over before).trans
      ((congrArg (S.change (P f.old).left).apply same).trans ((left f).value.over after).symm))
  · apply unit_ext
    exact (congrArg (fun map => map.apply before) (trajectory_projects f)).trans
      ((congrArg (S.motion f.old).apply same).trans (congrArg (fun map => map.apply after) (trajectory_projects f)).symm)

private def apexPoint {d : Nat} (site : (ApexBase S f).At d) : (apex f).total.At d := by
  let first : (sourceFamily f).family.total.At d := ⟨site, PUnit.unit⟩
  let whole : (unitFamily (S.space Y)).family.total.At (d+1) := ⟨(line f).line first, PUnit.unit⟩
  let cap := (lowerCap f).apply first
  have fits : (endpoint (unitFamily (S.space Y)).family.total false).apply whole =
      ((line f).endInclude (unitFamily (S.space Y)) false).value.apply cap := by
    apply unit_ext
    exact (((line f).endInclude (unitFamily (S.space Y)) false).over cap).trans
      (congrArg ((line f).endMap false).apply (congrArg (fun map => map.apply first) (lowerCap_over f))) |>.symm
  let lifted := SignatureNativeMovingLowerPaths.name (line f) (unitFamily (S.space Y)) (lowerCap f) (lowerCap_over f)
    first whole rfl fits
  exact ⟨site, ⟨first.2, lifted.2⟩⟩

/-- The actual canonical mapping path of a family map between units has a unique
    member over every old apex arity parameter. -/
def unitApexIso : UnitIso (apex f).family :=
  ⟨{
    forward := ⟨fun value => ⟨value.1, PUnit.unit⟩, fun _ _ => Sigma.ext rfl HEq.rfl⟩
    backward := ⟨fun value => apexPoint S f value.1, fun _ _ => apex_thin S f rfl⟩
    backward_forward _ := apex_thin S f rfl
    forward_backward _ := unit_ext rfl }, rfl⟩

end UnitApex

variable {X Y : Model (unitEnds S)} (f : Arrow X Y)

private abbrev whole := (apex f.native).family
private abbrev prescribed := fun _ : Bool => unitFamily (S.space (P f.native.old).apex)

private def signedUnit (side : Bool) : UnitIso ((whole S f).reindex ((signed S side).map (P f.native.old).apex)) :=
  (apex_at_signed f side).symm ▸ unitApexIso S (endpointArrow f side)

/-- At either sign the complete actual mapping path is isomorphic to the selected unit. -/
def comparison (side : Bool) : SignatureNativeSignedDisplayRealignment.EndpointIso
    (whole S f).family (fun tag => (prescribed S f tag).family) side :=
  ⟨(signedUnit S f side).val, (signedUnit S f side).property⟩

/-- The rigidified mapping path retains both original unit displays including their chosen Kan operations. -/
def realigned : Model (unitEnds S) where
  native := ⟨(P f.native.old).apex, SignatureNativeSignedDisplayRealignment.fibrant
    (whole S f) (fun tag => (prescribed S f tag).family) (comparison S f)⟩
  atEnd side := by
    let entry := comparison S f side
    let source := prescribed S f side
    let target := (whole S f).reindex ((signed S side).map (P f.native.old).apex)
    apply SignatureNativeSignedDisplayRealignment.fibrant_atEnd (whole S f) (prescribed S f) (comparison S f) side
    intro d box allowed
    exact @preserves_thin _ _ source target _ entry.backwardFamily
      (fun {_ _ _} same => isomorphic_to_unit_thin entry.iso entry.over same) d box allowed

abbrev displayIso : Iso (apex f.native).total (realigned S f).native.total :=
  SignatureNativeSignedDisplayRealignment.wholeIso (whole S f).family (fun tag => (prescribed S f tag).family) (comparison S f)

private theorem thin_on_sign (target : Model (unitEnds S)) (side : Bool) {d : Nat}
    (parameter : (S.space target.old).At d) {first next : target.native.total.At d}
    (firstAt : first.1 = ((signed S side).map target.old).apply parameter)
    (nextAt : next.1 = ((signed S side).map target.old).apply parameter) : first = next := by
  let lift := target.includeEnd_lift side
  let original := lift.lift parameter first firstAt
  let nextName := lift.lift parameter next nextAt
  have equal : original = nextName := unit_ext
    ((lift.lift_parameter parameter first firstAt).trans (lift.lift_parameter parameter next nextAt).symm)
  exact (lift.lift_value parameter first firstAt).symm.trans
    ((congrArg (target.includeEnd side).value.apply equal).trans (lift.lift_value parameter next nextAt))

/-- For fixed unit endpoints a strict whole-family map already commutes with both signed inclusions. -/
theorem signed_of_unit {fromModel toModel : Model (unitEnds S)}
    (move : SignatureNativePrefixUniverseModels.Arrow fromModel.native toModel.native) : SignedArrow fromModel toModel move := by
  intro side
  apply Map.equal_of_apply_eq
  intro d point
  let current := (fromModel.includeEnd side).value.apply point
  let endpointMap := ((unitEnds S side).change move.old).value
  let landed := endpointMap.apply point
  let parameter := (S.change move.old).apply point.1
  apply thin_on_sign S toModel side parameter
  · exact (move.value.over current).trans
      ((congrArg ((cylinder S).change move.old).apply ((fromModel.includeEnd side).over point)).trans
        (congrArg (fun map => map.apply point.1) ((signed S side).natural move.old)))
  · exact (toModel.includeEnd side).over landed

private def outLeg {T : Model (unitEnds S)}
    (move : SignatureNativePrefixUniverseModels.Arrow (apex f.native) T.native) : Arrow (realigned S f) T := by
  let transported : SignatureNativePrefixUniverseModels.Arrow (realigned S f).native T.native :=
    ⟨move.old, ⟨(displayIso S f).backward.thenMap move.value.value, fun point =>
      move.value.over ((displayIso S f).backward.apply point)⟩⟩
  exact ⟨transported, signed_of_unit S transported⟩

def lower : Arrow (realigned S f) X := outLeg S f (left f.native)

def upper : Arrow (realigned S f) Y := outLeg S f (SignatureNativePrefixUniversePaths.right f.native)

def graph : Arrow X (realigned S f) := by
  let original := SignatureNativePrefixUniversePaths.graph f.native
  let transported : SignatureNativePrefixUniverseModels.Arrow X.native (realigned S f).native :=
    ⟨original.old, ⟨original.value.value.thenMap (displayIso S f).forward, original.value.over⟩⟩
  exact ⟨transported, signed_of_unit S transported⟩

theorem graph_lower : (graph S f).thenMap (lower S f) = Arrow.id X := by
  apply Arrow.ext
  have original := SignatureNativePrefixUniversePaths.graph_left f.native
  refine SignatureNativePrefixUniverseModels.Arrow.ext (first := ((graph S f).thenMap (lower S f)).native)
    (next := (Arrow.id X).native) ?_ ?_
  · have previous := congrArg (fun arrow : SignatureNativePrefixUniverseModels.Arrow X.native X.native => arrow.old) original
    exact previous
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (left f.native).value.value.apply
    ((displayIso S f).backward_forward ((SignatureNativePrefixUniversePaths.graph f.native).value.value.apply point))).trans
    (congrArg (fun arrow : SignatureNativePrefixUniverseModels.Arrow X.native X.native => arrow.value.value.apply point) original)

theorem graph_upper : (graph S f).thenMap (upper S f) = f := by
  apply Arrow.ext
  have original := SignatureNativePrefixUniversePaths.graph_right f.native
  refine SignatureNativePrefixUniverseModels.Arrow.ext (first := ((graph S f).thenMap (upper S f)).native)
    (next := f.native) ?_ ?_
  · have previous := congrArg (fun arrow : SignatureNativePrefixUniverseModels.Arrow X.native Y.native => arrow.old) original
    exact previous
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (SignatureNativePrefixUniversePaths.right f.native).value.value.apply
    ((displayIso S f).backward_forward ((SignatureNativePrefixUniversePaths.graph f.native).value.value.apply point))).trans
    (congrArg (fun arrow : SignatureNativePrefixUniverseModels.Arrow X.native Y.native => arrow.value.value.apply point) original)

abbrev prior := P f.native.old

/-- The strict graph and both strict legs are the native ones with a realigned added family. -/
def diagram : Diagram (extendedCarrier (unitEnds S)) f where
  apex := realigned S f
  left := lower S f
  right := upper S f
  graph := graph S f
  graph_left := graph_lower S f
  graph_right := graph_upper S f
  marked := (prior S f).marked
  jointKan := (prior S f).jointKan
  indexLine := (prior S f).indexLine
  totalLine := (prior S f).totalLine
  index_lower := (prior S f).index_lower
  index_upper := (prior S f).index_upper
  index_graph := (prior S f).index_graph
  total_lower := (prior S f).total_lower
  total_upper := (prior S f).total_upper
  total_graph := (prior S f).total_graph
  projects := (prior S f).projects
  read := (prior S f).read
  read_index := (prior S f).read_index
  read_left := (prior S f).read_left
  read_line := (prior S f).read_line
  ext := (prior S f).ext

def rightKan : Kan Cofibrations.original (matchingMap (upper S f).native) := by
  let original := matchingMap (SignatureNativePrefixUniversePaths.right f.native)
  let adjusted := matchingMap (upper S f).native
  let iso := displayIso S f
  have reads : iso.symm.over adjusted = original :=
    Map.equal_of_apply_eq fun point => congrArg original.apply (iso.backward_forward point)
  exact iso.symm.readKan adjusted (reads.symm ▸ SignatureNativePrefixUniversePaths.rightKan f.native)

def leftUniform : UniformFillers (over := matchingMap (lower S f).native) Cofibrations.original :=
  let iso := displayIso S f
  let original := matchingMap (left f.native)
  UniformFillers.retract (larger := original) {
    intoDomain := iso.backward
    backDomain := iso.forward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare point := congrArg original.apply (iso.backward_forward point)
    domainCancel := iso.forward_backward
    baseCancel _ := rfl }
    (SignatureNativePrefixUniversePaths.leftUniform f.native)

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLineUnitPaths
