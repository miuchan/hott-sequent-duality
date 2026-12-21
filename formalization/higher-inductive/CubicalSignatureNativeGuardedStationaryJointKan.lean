import CubicalSignatureNativeGuardedFixedTargetCompletion
import CubicalSignatureNativeEndpointJointAfterMark

namespace NatCubical.Glue.Sections.SignatureNativeGuardedStationaryJointKan

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixCodeLinePairMarkedPullback (markedSupport)
open SignatureNativePrefixGuardedEndpoints (Rule Model EarlierRoof JointTarget jointMap legMap liftModel)
open SignatureNativeEndpointNamedJointKan (pathRoof)
open SignatureNativeEndpointJointAfterMark (withLeft)
open SignatureNativePrefixGuardedRoofComma (ReachMonic)
open SignatureNativeGuardedFixedTargetCompletion (stationary)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPathFibration (pullbackKan)
open BrownDenominators (UniformFillers ContractedFibres)
open CubicalMaps (Iso)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} (middle target : Model rule) (f : old.models.Hom middle.old target.old)

private abbrev reflexivity := old.models.id target.old
private abbrev path := old.paths (reflexivity target)
private abbrev marked := old.leftMarked (reflexivity target)
private abbrev cone := (old.markedPullback f (path target).left (marked target)).val.cone
private abbrev supported := (old.markedPullback f (path target).left (marked target)).property

def rightRoof : EarlierRoof middle target :=
  ⟨(cone middle target f).apex, (cone middle target f).left,
    old.models.thenDo (cone middle target f).right (path target).right, supported middle target f⟩

private abbrev J := JointTarget middle target (rightRoof middle target f)
private abbrev PathJ := JointTarget target target (pathRoof target target (reflexivity target))
private abbrev pathJoint := jointMap target target (pathRoof target target (reflexivity target))

private theorem indexSquare {d : Nat} (point : (J middle target f).At d) :
    (D.change (path target).left).apply ((D.change (cone middle target f).right).apply point.val.1.val.2) =
      (D.change f).apply ((D.change (cone middle target f).left).apply point.val.1.val.2) :=
  congrArg (fun map => map.apply point.val.1.val.2)
    ((D.change_comp (cone middle target f).right (path target).left).symm.trans
      ((congrArg (fun g => D.change g) (cone middle target f).square.symm).trans
        (D.change_comp (cone middle target f).left f)))

private theorem indexRight {d : Nat} (point : (J middle target f).At d) :
    (D.change (path target).right).apply ((D.change (cone middle target f).right).apply point.val.1.val.2) =
      (entry.family target.old).family.projection.apply point.val.2.val.1 :=
  (congrArg (fun map => map.apply point.val.1.val.2)
    (D.change_comp (cone middle target f).right (path target).right)).symm.trans
    ((congrArg (D.change (rightRoof middle target f).right).apply point.property.symm).trans point.val.2.property)

private def request : Map (J middle target f) (PathJ target) where
  apply point :=
    let atPath := (D.change (cone middle target f).right).apply point.val.1.val.2
    ⟨(⟨((entry.change f).value.apply point.val.1.val.1, atPath),
      (indexSquare middle target f point).trans ((congrArg (D.change f).apply point.val.1.property).trans
        ((entry.change f).over point.val.1.val.1).symm)⟩,
      ⟨(point.val.2.val.1, atPath), indexRight middle target f point⟩), rfl⟩
  natural point sub := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ((entry.change f).value.natural point.val.1.val.1 sub)
    ((D.change (cone middle target f).right).natural point.val.1.val.2 sub)))
    (Subtype.ext (Prod.ext rfl ((D.change (cone middle target f).right).natural point.val.1.val.2 sub))))

private abbrev actual := jointMap middle target (rightRoof middle target f)
private abbrev rightValue := (entry.change (cone middle target f).right).value
private abbrev Literal := (pathJoint target).pullback (request middle target f)

private theorem request_reads : (rightValue middle target f).thenMap (pathJoint target) =
    (actual middle target f).thenMap (request middle target f) := by
  apply Map.equal_of_apply_eq
  intro d point
  have low := (congrArg (fun map => map.apply point) (entry.map_comp (cone middle target f).right (path target).left)).symm.trans
    ((congrArg (fun g => (entry.change g).value.apply point) (cone middle target f).square.symm).trans
      (congrArg (fun map => map.apply point) (entry.map_comp (cone middle target f).left f)))
  have high := (congrArg (fun map => map.apply point) (entry.map_comp (cone middle target f).right (path target).right)).symm
  have index := (entry.change (cone middle target f).right).over point
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext low index)) (Subtype.ext (Prod.ext high index)))

private def pack : Map (entry.family (cone middle target f).apex).family.total (Literal middle target f) where
  apply point := ⟨((actual middle target f).apply point, (rightValue middle target f).apply point),
    congrArg (fun map => map.apply point) (request_reads middle target f)⟩
  natural point sub := Subtype.ext (Prod.ext ((actual middle target f).natural point sub)
    ((rightValue middle target f).natural point sub))

private def toMiddle : Map (Literal middle target f) (entry.family middle.old).family.total :=
  ⟨fun point => point.val.1.val.1.val.1, fun _ _ => rfl⟩

private def toPath : Map (Literal middle target f) (entry.family (path target).apex).family.total :=
  ⟨fun point => point.val.2, fun _ _ => rfl⟩

private theorem values_agree : (toMiddle middle target f).thenMap (entry.change f).value =
    (toPath middle target f).thenMap (entry.change (path target).left).value :=
  Map.equal_of_apply_eq fun point => (congrArg (fun requested => requested.val.1.val.1) point.property).symm

variable (base : old.Supported D) (support : EndpointSupport old entry)

private abbrev indexCone := markedSupport old D base f (path target).left (marked target)
private abbrev valueCone := EndpointSupport.marked old support f (path target).left (marked target)

private def unpack : Map (Literal middle target f) (entry.family (cone middle target f).apex).family.total :=
  (valueCone middle target f support).lift (toMiddle middle target f) (toPath middle target f) (values_agree middle target f)

private theorem unpack_left : (unpack middle target f support).thenMap (entry.change (cone middle target f).left).value =
    toMiddle middle target f :=
  (valueCone middle target f support).lift_left _ _ _

private theorem unpack_right : (unpack middle target f support).thenMap (rightValue middle target f) = toPath middle target f :=
  (valueCone middle target f support).lift_right _ _ _

include base in
private theorem unpack_index (point : (Literal middle target f).At d) :
    (entry.family (cone middle target f).apex).family.projection.apply ((unpack middle target f support).apply point) =
      point.val.1.val.1.val.2 := by
  apply (indexCone middle target f base).jointlyMonic
  · have reads : (entry.change (cone middle target f).left).value.apply ((unpack middle target f support).apply point) =
        point.val.1.val.1.val.1 := congrArg (fun map => map.apply point) (unpack_left middle target f support)
    exact ((entry.change (cone middle target f).left).over ((unpack middle target f support).apply point)).symm.trans
      ((congrArg (entry.family middle.old).family.projection.apply reads).trans point.val.1.val.1.property.symm)
  · refine ((entry.change (cone middle target f).right).over ((unpack middle target f support).apply point)).symm.trans ?_
    exact (congrArg (entry.family (path target).apex).family.projection.apply
      (congrArg (fun map => map.apply point) (unpack_right middle target f support))).trans
      (congrArg (fun requested => requested.val.1.val.2) point.property)

include base in
private theorem unpack_joint (point : (Literal middle target f).At d) :
    (actual middle target f).apply ((unpack middle target f support).apply point) = point.val.1 := by
  let index := unpack_index middle target f base support point
  let right := congrArg (fun map => map.apply point) (unpack_right middle target f support)
  refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (congrArg (fun map => map.apply point) (unpack_left middle target f support)) index))
    (Subtype.ext (Prod.ext ?_ (index.trans point.val.1.property.symm))))
  exact (congrArg (fun map => map.apply ((unpack middle target f support).apply point)) (entry.map_comp (cone middle target f).right (path target).right)).trans
    ((congrArg (entry.change (path target).right).value.apply right).trans (congrArg (fun requested => requested.val.2.val.1) point.property))

/-- Over the old right pullback, the whole relative matching problem is
    just the stationary path joint problem with its exact requested ends.
    Both retained pullback coordinates recover the actual result value. -/
def chart : Iso (entry.family (cone middle target f).apex).family.total (Literal middle target f) where
  forward := pack middle target f
  backward := unpack middle target f support
  backward_forward point := (valueCone middle target f support).jointlyMonic
    (congrArg (fun map => map.apply ((pack middle target f).apply point)) (unpack_left middle target f support))
    (congrArg (fun map => map.apply ((pack middle target f).apply point)) (unpack_right middle target f support))
  forward_backward point := Subtype.ext (Prod.ext (unpack_joint middle target f base support point)
    (congrArg (fun map => map.apply point) (unpack_right middle target f support)))

def rightKan (names : Naming entry motion) : Kan Cofibrations.original (actual middle target f) := by
  let iso := chart middle target f base support
  have reads : iso.over (actual middle target f) = (pathJoint target).pullbackProjection (request middle target f) :=
    Map.equal_of_apply_eq (unpack_joint middle target f base support)
  exact iso.readKan _ (reads.symm ▸ pullbackKan _ _ (SignatureNativeEndpointNamedJointKan.jointKan target target (reflexivity target) names))

section Completion

variable (source target : Model rule) (names : Naming entry motion)
  (markedOutput : ∀ {X : old.models.Obj} (left : old.models.Hom X source.old),
    old.Marked left → UniformFillers (over := legMap source left) Cofibrations.original)

private def apexValue (roof : EarlierRoof source target) : Model rule := liftModel source roof.left (markedOutput roof.left roof.cover)

/-- Stationary completion discharges the joint Kan hypothesis with the
    original support and original uniform marked output comparisons. -/
def completedKan (roof : EarlierRoof source target) :
    Kan Cofibrations.original (jointMap source target ((stationary source target).obj roof)) :=
  SignatureNativeEndpointJointAfterMark.jointKan (rightRoof (apexValue source target markedOutput roof) target roof.right)
    roof.left roof.cover (rightKan (apexValue source target markedOutput roof) target roof.right base support names)
    (markedOutput roof.left roof.cover)

/-- Stationary path completion supplies all its own geometric maps.
    Contracted target values and demanded uniqueness are the remaining
    conditions on the output fibres and the completed roofs. -/
def filling (result : ContractedFibres (entry.family target.old).family.projection)
    (unique : ∀ roof, ReachMonic source target ((stationary source target).obj roof)) :
    SignatureNativeGuardedCompletedRoofContraction.Filling source target where
  older := stationary source target
  cap roof := markedOutput ((stationary source target).obj roof).left ((stationary source target).obj roof).cover
  result := result
  joint := completedKan base support source target names markedOutput
  determines := unique

end Completion

end
end NatCubical.Glue.Sections.SignatureNativeGuardedStationaryJointKan
