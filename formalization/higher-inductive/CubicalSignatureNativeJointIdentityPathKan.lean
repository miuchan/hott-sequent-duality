import CubicalSignatureNativeJointRoofReplacement
import CubicalSignatureNativeDependentPathSquares
import CubicalSignatureBrownMappingPathFibration

namespace NatCubical.Glue.Sections.SignatureNativeJointIdentityPathKan

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeDependentSorts (Model Arrow matchingMap matchingTarget)
open SignatureNativeDependentMappingPaths (model index left right indexTrajectory indexTrajectory_lower indexTrajectory_upper jointKan)
open SignatureNativeJointRoofReplacement (product pair pair_left pair_right identityJoint)
open SignatureNativePointedMappingPaths (factor factor_first factor_trajectory)
open SignatureNativeUniverseMappingPaths (readTriples trajectory)
open SignatureNativeDependentPathSquares (index_ext_at)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPathFibration (RelativeEnds relativeEnds relativeEndsMap relativeEndsKan pullbackKan)
open CubicalMaps (Iso)
open RoofLocalization (Functor)
open OperationalHypercovers (Cocycle)
open BrownDenominators (UniformFillers)
open SignatureNativeGuardedCellRoofRectification (JointPoint jointTarget jointMap)

universe u

noncomputable section

variable {B : Context.{u}} (Y : Model B)

private abbrev N := Prefix.native B
private abbrev I := Y.index.family.total
private abbrev f := Arrow.id Y
private abbrev productCone := ((N (B := B)).pullback ((N (B := B)).terminal.arrow Y)
  ((N (B := B)).terminal.arrow Y) ((N (B := B)).terminalFib Y)).1
private abbrev E := (product (N (B := B)) Y Y).apex
private abbrev projectEnd (side : Bool) : Arrow (E Y) Y := if side then (product (N (B := B)) Y Y).right
  else (product (N (B := B)) Y Y).left
private abbrev combine : Arrow (model (f Y)) (E Y) := identityJoint (N (B := B)) Y

private theorem combine_end (side : Bool) :
    (combine Y).thenMap (projectEnd Y side) = if side then right (f Y) else left (f Y) := by
  cases side
  · exact pair_left (P := N (B := B)) (left (f Y)) (right (f Y))
  · exact pair_right (P := N (B := B)) (left (f Y)) (right (f Y))

private def request : Map (E Y).index.family.total (relativeEnds Y.index.family.projection) where
  apply point := ⟨B.restrict point.1 CubeSub.weaken, fun side => (projectEnd Y side).index.value.apply point,
    fun side => ((projectEnd Y side).index.over point).trans (restrict_weaken_close B point.1 side).symm⟩
  natural point sub := RelativeEnds.ext _ (restrict_weaken_lift B point.1 sub)
    (funext fun side => (projectEnd Y side).index.value.natural point sub)

private abbrev both := relativeEndsMap Y.index.family.projection
private abbrev Literal := (both Y).pullback (request Y)

private theorem full_over {d : Nat} (point : (index (f Y)).family.total.At d) :
    Y.index.family.projection.apply ((indexTrajectory (f Y)).apply point) = B.restrict point.1 CubeSub.weaken :=
  ((trajectory (f Y).index).lineAt ((readTriples (f Y).index).value.apply point)).trans
    (congrArg (B.restrict · CubeSub.weaken) ((readTriples (f Y).index).over point))

private theorem full_at (side : Bool) {d : Nat} (point : (index (f Y)).family.total.At d) :
    (I Y).restrict ((indexTrajectory (f Y)).apply point) (CubeSub.close side) =
      (projectEnd Y side).index.value.apply ((combine Y).index.value.apply point) := by
  cases side
  · exact (congrArg (fun names => names.apply point) (indexTrajectory_lower (f Y))).trans
      (congrArg (fun arrow => arrow.index.value.apply point) (combine_end Y false)).symm
  · exact (congrArg (fun names => names.apply point) (indexTrajectory_upper (f Y))).trans
      (congrArg (fun arrow => arrow.index.value.apply point) (combine_end Y true)).symm

private def packIndex : Map (index (f Y)).family.total (Literal Y) where
  apply point := ⟨((combine Y).index.value.apply point, (indexTrajectory (f Y)).apply point),
    RelativeEnds.ext _ ((full_over Y point).trans
      (congrArg (B.restrict · CubeSub.weaken) ((combine Y).index.over point)).symm)
      (funext fun side => full_at Y side point)⟩
  natural point sub := Subtype.ext (Prod.ext ((combine Y).index.value.natural point sub)
    ((indexTrajectory (f Y)).natural point sub))

private def base : Map (Literal Y) B := ⟨fun p => p.val.1.1, fun _ _ => rfl⟩

private def lowerRead : Map (Literal Y) (I Y) :=
  ((both Y).pullbackProjection (request Y)).thenMap (projectEnd Y false).index.value

private theorem lower_fit : (lowerRead Y).thenMap Y.index.family.projection = base Y :=
  Map.equal_of_apply_eq fun p => (projectEnd Y false).index.over p.val.1

private def wholeLine : RelativeMapHomotopy (base Y) Y.index.family.projection where
  line p := p.val.2
  lineAt p := congrArg RelativeEnds.named p.property
  natural _ _ := rfl

private theorem line_start : ((wholeLine Y).atEnd false).value = (lowerRead Y).thenMap (f Y).index.value :=
  Map.equal_of_apply_eq fun p => congrArg (fun req => req.point false) p.property

private def unpackIndex : Map (Literal Y) (index (f Y)).family.total :=
  factor (f Y).index (base Y) (lowerRead Y) (lower_fit Y) (wholeLine Y) (line_start Y)

private theorem unpack_full {d : Nat} (point : (Literal Y).At d) :
    (indexTrajectory (f Y)).apply ((unpackIndex Y).apply point) = point.val.2 :=
  factor_trajectory (f Y).index (base Y) (lowerRead Y) (lower_fit Y) (wholeLine Y) (line_start Y) point

private theorem unpack_joint {d : Nat} (point : (Literal Y).At d) :
    (combine Y).index.value.apply ((unpackIndex Y).apply point) = point.val.1 := by
  have reading (side : Bool) : (projectEnd Y side).index.value.apply
      ((combine Y).index.value.apply ((unpackIndex Y).apply point)) = (projectEnd Y side).index.value.apply point.val.1 :=
    (full_at Y side ((unpackIndex Y).apply point)).symm.trans
      ((congrArg (fun value => (I Y).restrict value (CubeSub.close side)) (unpack_full Y point)).trans
        (congrArg (fun value => value.point side) point.property))
  exact (productCone Y).atIndex.ext_at (reading false) (reading true)

private def indexChart : Iso (index (f Y)).family.total (Literal Y) where
  forward := packIndex Y
  backward := unpackIndex Y
  backward_forward point := index_ext_at (f Y)
    (congrArg (fun name => name.apply ((packIndex Y).apply point))
      (factor_first (f Y).index (base Y) (lowerRead Y) (lower_fit Y) (wholeLine Y) (line_start Y)) |>.trans
        (congrArg (fun arrow => arrow.index.value.apply point) (combine_end Y false)))
    (unpack_full Y _)
  forward_backward point := Subtype.ext (Prod.ext (unpack_joint Y point) (unpack_full Y point))

/-- Joint native index evaluation is the base change of the original
    two-ended Kan map along the actual selected product request. -/
def indexKan : Kan Cofibrations.original (combine Y).index.value :=
  let reads : (indexChart Y).over (combine Y).index.value = (both Y).pullbackProjection (request Y) :=
    Map.equal_of_apply_eq (unpack_joint Y)
  (indexChart Y).readKan _ (reads.symm ▸
    pullbackKan (both Y) (request Y) (relativeEndsKan Y.index.family.projection Y.index.kan))

private abbrev leftMap := left (f Y)
private abbrev rightMap := right (f Y)
private abbrev Joined := jointTarget (leftMap Y) (rightMap Y)
private abbrev Matching := matchingTarget (combine Y)

private theorem reads_end (side : Bool) {d : Nat} (point : (Matching Y).At d) :
    ((if side then rightMap Y else leftMap Y).index.value.apply point.val.2) =
      Y.projection.value.apply ((projectEnd Y side).total.value.apply point.val.1) :=
  (congrArg (fun arrow => arrow.index.value.apply point.val.2) (combine_end Y side)).symm.trans
    ((congrArg (projectEnd Y side).index.value.apply point.property).trans
      ((projectEnd Y side).commutes_at point.val.1))

private def toJoint : Map (Matching Y) (Joined Y) where
  apply point := ⟨point.val.2, (projectEnd Y false).total.value.apply point.val.1,
    (projectEnd Y true).total.value.apply point.val.1, reads_end Y false point, reads_end Y true point⟩
  natural point sub := JointPoint.ext (w := leftMap Y) (f := rightMap Y) rfl ((projectEnd Y false).total.value.natural point.val.1 sub)
    ((projectEnd Y true).total.value.natural point.val.1 sub)

private abbrev terminalArrow := (N (B := B)).terminal.arrow Y

private theorem terminal_agrees {d : Nat} (point : (Joined Y).At d) :
    (terminalArrow Y).total.value.apply point.right = (terminalArrow Y).total.value.apply point.left := by
  have leftBase : point.left.1 = point.index.1 :=
    (Y.projection.over point.left).symm.trans
      ((congrArg Sigma.fst point.leftAt).symm.trans ((leftMap Y).index.over point.index))
  have rightBase : point.right.1 = point.index.1 :=
    (Y.projection.over point.right).symm.trans
      ((congrArg Sigma.fst point.rightAt).symm.trans ((rightMap Y).index.over point.index))
  exact Sigma.ext (((terminalArrow Y).total.over point.right).trans
    ((rightBase.trans leftBase.symm).trans ((terminalArrow Y).total.over point.left).symm)) HEq.rfl

private def literalPair : Map (Joined Y) ((terminalArrow Y).total.value.pullback (terminalArrow Y).total.value) where
  apply point := ⟨(point.left, point.right), terminal_agrees Y point⟩
  natural _ _ := rfl

private abbrev joinedTotal := (literalPair Y).thenMap (productCone Y).atTotal.unpack

private theorem joined_left {d : Nat} (point : (Joined Y).At d) :
    (projectEnd Y false).total.value.apply ((joinedTotal Y).apply point) = point.left :=
  congrArg (fun map => map.apply ((literalPair Y).apply point)) (productCone Y).atTotal.unpack_left

private theorem joined_right {d : Nat} (point : (Joined Y).At d) :
    (projectEnd Y true).total.value.apply ((joinedTotal Y).apply point) = point.right :=
  congrArg (fun map => map.apply ((literalPair Y).apply point)) (productCone Y).atTotal.unpack_right

private theorem joined_over {d : Nat} (point : (Joined Y).At d) :
    (combine Y).index.value.apply point.index = (E Y).projection.value.apply ((joinedTotal Y).apply point) := by
  apply (productCone Y).atIndex.ext_at
  · exact (congrArg (fun arrow => arrow.index.value.apply point.index) (combine_end Y false)).trans
      (point.leftAt.trans ((congrArg Y.projection.value.apply (joined_left Y point)).symm.trans
        ((projectEnd Y false).commutes_at ((joinedTotal Y).apply point)).symm))
  · exact (congrArg (fun arrow => arrow.index.value.apply point.index) (combine_end Y true)).trans
      (point.rightAt.trans ((congrArg Y.projection.value.apply (joined_right Y point)).symm.trans
        ((projectEnd Y true).commutes_at ((joinedTotal Y).apply point)).symm))

private def fromJoint : Map (Joined Y) (Matching Y) where
  apply point := ⟨((joinedTotal Y).apply point, point.index), joined_over Y point⟩
  natural point sub := Subtype.ext (Prod.ext ((joinedTotal Y).natural point sub) rfl)

private def matchingChart : Iso (Joined Y) (Matching Y) where
  forward := fromJoint Y
  backward := toJoint Y
  backward_forward point := JointPoint.ext (w := leftMap Y) (f := rightMap Y) rfl (joined_left Y point) (joined_right Y point)
  forward_backward point := Subtype.ext (Prod.ext ((productCone Y).atTotal.ext_at
    (joined_left Y ((toJoint Y).apply point)) (joined_right Y ((toJoint Y).apply point))) rfl)

private def targetKan : Kan Cofibrations.original (fromJoint Y) :=
  (UniformFillers.retract (larger := Map.identityMap (Matching Y))
    { intoDomain := fromJoint Y
      backDomain := toJoint Y
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare := fun _ => rfl
      backSquare := (matchingChart Y).forward_backward
      domainCancel := (matchingChart Y).backward_forward
      baseCancel := fun _ => rfl }
    (UniformFillers.identity _ _)).kan

private theorem matching_read :
    (jointMap (leftMap Y) (rightMap Y)).thenMap (fromJoint Y) = matchingMap (combine Y) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply Subtype.ext
  apply Prod.ext
  · apply (productCone Y).atTotal.ext_at
    · exact (joined_left Y _).trans
        (congrArg (fun arrow => arrow.total.value.apply point) (combine_end Y false)).symm
    · exact (joined_right Y _).trans
        (congrArg (fun arrow => arrow.total.value.apply point) (combine_end Y true)).symm
  · rfl

/-- The simultaneous native total request is exactly the original
    joint matching request, with its supplied full Kan operation. -/
def matchingKan : Kan Cofibrations.original (matchingMap (combine Y)) :=
  (matching_read Y) ▸ DependentSum.composedKan (targetKan Y) (jointKan (f Y))

/-- The actual native identity path is jointly fibrant in both
    original matching coordinates. -/
def identityFibration : (N (B := B)).Fibration (identityJoint (N (B := B)) Y) :=
  ⟨indexKan Y, matchingKan Y⟩

/-- Every native roof is naturally replaced by a jointly fibrant old
    roof through the same strict stationary construction. -/
def replacement (source : Model B) :
    Functor (Cocycle.category (D := (N (B := B)).models) (N (B := B)).Marked source Y)
      (SignatureNativeJointRoofReplacement.reedyCategory (N (B := B)) source Y) :=
  SignatureNativeJointRoofReplacement.replace (P := N (B := B)) (identityFibration Y)

end
end NatCubical.Glue.Sections.SignatureNativeJointIdentityPathKan
