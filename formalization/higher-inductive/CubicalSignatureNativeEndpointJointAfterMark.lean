import CubicalSignatureNativeEndpointNamedJointKan
import CubicalSignatureNativeGuardedCompletedRoofContraction

namespace NatCubical.Glue.Sections.SignatureNativeEndpointJointAfterMark

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixGuardedEndpoints (Rule Model EarlierRoof JointTarget jointMap legMap liftModel complete)
open SignatureNativePrefixUniverseModels (matchingTarget)
open SignatureNativePrefixCodeLineEndpointPaths (interpretedArrow)
open SignatureNativeEndpointNamedJointKan (pathRoof)
open SignatureNativeGuardedCompletedRoofContraction (Completion)
open SignatureNativePrefixGuardedRoofComma (ReachMonic)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers ContractedFibres)
open CubicalMaps (Iso)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} {source intermediate target : Model rule} (wing : EarlierRoof intermediate target)
  (leg : old.models.Hom intermediate.old source.old) (covered : old.Marked leg)

def withLeft : EarlierRoof source target :=
  ⟨wing.apex, old.models.thenDo wing.left leg, wing.right, old.composeMarked wing.cover covered⟩

private abbrev From := JointTarget intermediate target wing
private abbrev To := JointTarget source target (withLeft wing leg covered)

private theorem atLeft {d : Nat} (point : (From wing).At d) :
    (D.change (old.models.thenDo wing.left leg)).apply point.val.1.val.2 =
      (entry.family source.old).family.projection.apply ((entry.change leg).value.apply point.val.1.val.1) :=
  (congrArg (fun map => map.apply point.val.1.val.2) (D.change_comp wing.left leg)).trans
    ((congrArg (D.change leg).apply point.val.1.property).trans ((entry.change leg).over point.val.1.val.1).symm)

private def forget : Map (From wing) (To wing leg covered) where
  apply point := ⟨(⟨((entry.change leg).value.apply point.val.1.val.1, point.val.1.val.2), atLeft wing leg point⟩,
    point.val.2), point.property⟩
  natural point sub := Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext ((entry.change leg).value.natural point.val.1.val.1 sub) rfl)) rfl)

private def request : Map (To wing leg covered) (matchingTarget (interpretedArrow entry leg)) where
  apply point := ⟨(point.val.1.val.1, (D.change wing.left).apply point.val.1.val.2),
    (congrArg (fun map => map.apply point.val.1.val.2) (D.change_comp wing.left leg)).symm.trans point.val.1.property⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((D.change wing.left).natural point.val.1.val.2 sub))

private abbrev Literal := (legMap source leg).pullback (request wing leg covered)

private def pack : Map (From wing) (Literal wing leg covered) where
  apply point := ⟨((forget wing leg covered).apply point, point.val.1.val.1), Subtype.ext (Prod.ext rfl point.val.1.property.symm)⟩
  natural point sub := Subtype.ext (Prod.ext ((forget wing leg covered).natural point sub) rfl)

private def unpack : Map (Literal wing leg covered) (From wing) where
  apply point := ⟨(⟨(point.val.2, point.val.1.val.1.val.2),
    (congrArg (fun matchPoint => matchPoint.val.2) point.property).symm⟩, point.val.1.val.2), point.val.1.property⟩
  natural _ _ := Subtype.ext rfl

private theorem unpack_forget {d : Nat} (point : (Literal wing leg covered).At d) :
    (forget wing leg covered).apply ((unpack wing leg covered).apply point) = point.val.1 :=
  Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (congrArg (fun pair => pair.val.1) point.property) rfl)) rfl)

private def chart : Iso (From wing) (Literal wing leg covered) where
  forward := pack wing leg covered
  backward := unpack wing leg covered
  backward_forward _ := Subtype.ext rfl
  forward_backward point := Subtype.ext (Prod.ext (unpack_forget wing leg covered point) rfl)

/-- Postcomposition of the left output is the chosen pullback of the
    actual marked endpoint matching map at the old left index. -/
def forgetUniform (fills : UniformFillers (over := legMap source leg) Cofibrations.original) :
    UniformFillers (over := forget wing leg covered) Cofibrations.original :=
  UniformFillers.retract (larger := (legMap source leg).pullbackProjection (request wing leg covered)) {
    intoDomain := pack wing leg covered
    backDomain := unpack wing leg covered
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare := unpack_forget wing leg covered
    domainCancel := (chart wing leg covered).backward_forward
    baseCancel _ := rfl } (fills.pullback (request wing leg covered))

theorem joint_comp : (jointMap intermediate target wing).thenMap (forget wing leg covered) =
    jointMap source target (withLeft wing leg covered) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext (Subtype.ext (Prod.ext
    (congrArg (fun map => map.apply point) (entry.map_comp wing.left leg)).symm rfl)) rfl)

/-- Joint Kan lifts survive composing the actual left result with an
    original uniform marked comparison, without fibre thinness. -/
def jointKan (chosen : Kan Cofibrations.original (jointMap intermediate target wing))
    (fills : UniformFillers (over := legMap source leg) Cofibrations.original) :
    Kan Cofibrations.original (jointMap source target (withLeft wing leg covered)) :=
  joint_comp wing leg covered ▸ DependentSum.composedKan (forgetUniform wing leg covered fills).kan chosen

section Completion

variable (source target : Model rule) (names : Naming entry motion)
  (markedOutput : ∀ {X : old.models.Obj} (left : old.models.Hom X source.old),
    old.Marked left → UniformFillers (over := legMap source left) Cofibrations.original)

private def cap (roof : EarlierRoof source target) : Model rule :=
  liftModel source roof.left (markedOutput roof.left roof.cover)

/-- In the actual right mapping path completion, naming gives joint Kan
    before forgetting the left value and marked matching gives it after
    forgetting. This uses only the original endpoint comparisons. -/
def completedKan (roof : EarlierRoof source target) : Kan Cofibrations.original (jointMap source target (complete roof)) :=
  let wing := pathRoof (cap source target markedOutput roof) target roof.right
  jointKan wing roof.left roof.cover
    (SignatureNativeEndpointNamedJointKan.jointKan (cap source target markedOutput roof) target roof.right names)
    (markedOutput roof.left roof.cover)

/-- For the functorial original right mapping path, all completed left
    and joint fillers follow from naming and marked output coverage.
    Only demanded uniqueness and contracted target outputs remain. -/
def filling (completion : Completion source target) (reads : ∀ roof, completion.obj roof = complete roof)
    (result : ContractedFibres (entry.family target.old).family.projection)
    (unique : ∀ roof, ReachMonic source target (complete roof)) :
    SignatureNativeGuardedCompletedRoofContraction.Filling source target where
  older := completion
  cap roof := markedOutput (completion.obj roof).left (completion.obj roof).cover
  result := result
  joint roof := (reads roof).symm ▸ completedKan source target names markedOutput roof
  determines roof := (reads roof).symm ▸ unique roof

end Completion

end
end NatCubical.Glue.Sections.SignatureNativeEndpointJointAfterMark
