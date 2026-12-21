import CubicalSignatureNativeJointSpanMatching
import CubicalSignatureNativeMarkedTransportRowLifts
import CubicalSignatureNativeEndpointPairPullbacks
import CubicalSignatureNativePrefixMarkCancellation

namespace NatCubical.Glue.Sections.SignatureNativeJointSpanPullbackApex

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativeVaryingReedySpans (JointSpan)
open SignatureNativeVaryingSignedSpanCategory (Span Marked)
open SignatureNativeVaryingSpanFixedComparison (readSpan)
open SignatureNativeEndpointSpanReedyReplacement (endpointProjection endpointPair_ext joint joint_coordinate)
open SignatureNativeMarkedSpanReindexing
  (endpointPairArrow endpointPairArrow_coordinate endpointProjectionKan joint_map_read matchingKanOfVertical)
open SignatureNativePrefixUniverseModels (Arrow matchingMap)
open SignatureNativePrefixUniverseVerticalMaps (write hold)
open SignatureNativeJointSpanMatching (JointMarked category project)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixCodeLinePairMarkedPullback (markedSupport)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  (arity : P.Supported S) (endpoints : ∀ i, EndpointSupport P (ends i))
  {X Y Z : JointSpan ends} (a : category.Hom X Z) (b : category.Hom Y Z) (mark : JointMarked b)

abbrev prior := P.markedPullback a.middle.old b.middle.old mark.1.1
abbrev old := (prior a b mark).val.cone
abbrev oldArity := markedSupport P S arity a.middle.old b.middle.old mark.1.1
abbrev signedCone := fun i => EndpointSupport.marked P (endpoints i) a.middle.old b.middle.old mark.1.1

abbrev priorMark := (prior a b mark).property
private abbrev fill := Classical.choice mark.1.2
abbrev nativeCone :=
  SignatureNativePrefixUniversePullbacks.chosenPullback a.middle b.middle (old a b mark) (fill b mark).kan
abbrev totalCone :=
  SignatureNativePrefixUniversePullbacks.presheafTotal a.middle b.middle (old a b mark) (fill b mark).kan
    (oldArity arity a b mark)

abbrev profileCone := SignatureNativeEndpointPairPullbacks.totalPullback ends (old a b mark)
  (oldArity arity a b mark) (signedCone endpoints a b mark)

private abbrev leftProfile := (nativeCone a b mark).left.value.value.thenMap (project X).value
private abbrev rightProfile := (nativeCone a b mark).right.value.value.thenMap (project Y).value

private theorem profileAgrees :
    (leftProfile a b mark).thenMap (endpointPairArrow ends a.middle.old).value.value =
      (rightProfile a b mark).thenMap (endpointPairArrow ends b.middle.old).value.value :=
  (congrArg (nativeCone a b mark).left.value.value.thenMap (joint_map_read Z a).symm).trans
    ((congrArg (fun m : Arrow (nativeCone a b mark).apex Z.span.middle => m.value.value.thenMap (project Z).value)
      (nativeCone a b mark).square).trans
        (congrArg (nativeCone a b mark).right.value.value.thenMap (joint_map_read Z b)))

abbrev profileName :=
  (profileCone arity endpoints a b mark).lift (leftProfile a b mark) (rightProfile a b mark) (profileAgrees a b mark)

theorem profile_left :
    (profileName arity endpoints a b mark).thenMap (endpointPairArrow ends (old a b mark).left).value.value =
      leftProfile a b mark :=
  (profileCone arity endpoints a b mark).lift_left _ _ _

theorem profile_right :
    (profileName arity endpoints a b mark).thenMap (endpointPairArrow ends (old a b mark).right).value.value =
      rightProfile a b mark :=
  (profileCone arity endpoints a b mark).lift_right _ _ _

private theorem profile_arity {d : Nat} (point : (nativeCone a b mark).apex.total.At d) :
    ((profileName arity endpoints a b mark).apply point).1 = point.1 := by
  apply TotalPullback.ext_at (oldArity arity a b mark)
  · exact (((endpointPairArrow ends (old a b mark).left).value.over
      ((profileName arity endpoints a b mark).apply point)).symm.trans
        ((congrArg Sigma.fst (congrArg (fun m => m.apply point) (profile_left arity endpoints a b mark))).trans
          (((project X).over ((nativeCone a b mark).left.value.value.apply point)).trans
            ((nativeCone a b mark).left.value.over point))))
  · exact (((endpointPairArrow ends (old a b mark).right).value.over
      ((profileName arity endpoints a b mark).apply point)).symm.trans
        ((congrArg Sigma.fst (congrArg (fun m => m.apply point) (profile_right arity endpoints a b mark))).trans
          (((project Y).over ((nativeCone a b mark).right.value.value.apply point)).trans
            ((nativeCone a b mark).right.value.over point))))

abbrev name : FamilyMap (nativeCone a b mark).apex.projection
    (SignatureNativeJointSpanMatching.endpointProfile ends (old a b mark).apex).family.projection
    (Map.identityMap (S.space (old a b mark).apex)) :=
  ⟨profileName arity endpoints a b mark, profile_arity arity endpoints a b mark⟩

/-- The chosen original pullback carrier has a Kan map into the
    full simultaneous signed profile. -/
def nameKan : Kan Cofibrations.original (profileName arity endpoints a b mark) :=
  SignatureRelativeProfilePullbacks.jointKan (project X).value (project Y).value (project Z).value
    a.middle.value.value b.middle.value.value (endpointPairArrow ends a.middle.old).value.value
    (endpointPairArrow ends b.middle.old).value.value (joint_map_read Z a) (joint_map_read Z b)
    (totalCone arity a b mark) (profileCone arity endpoints a b mark) (profileName arity endpoints a b mark)
    (profile_left arity endpoints a b mark) (profile_right arity endpoints a b mark)
    X.kan (Classical.choice mark.2).kan

private abbrev oldEnd (side : Bool) :=
  (endpointProjection (ends := fun k => (ends k).family (old a b mark).apex) side)

abbrev endLeg (side : Bool) :=
  write (old a b mark).apex ((name arity endpoints a b mark).thenFamily (oldEnd a b mark side))

theorem endpoint_left (side : Bool) :
    (nativeCone a b mark).left.thenMap (X.span.leg side) =
      (endLeg arity endpoints a b mark side).thenMap ((ends side).asFunctor.map (old a b mark).left) := by
  apply Arrow.ext
  · exact (congrArg (P.models.thenDo (old a b mark).left) (X.span.overId side)).trans
      ((P.models.then_id _).trans (P.models.id_then _).symm)
  · apply Map.equal_of_apply_eq
    intro d point
    have agrees := congrArg (fun m => m.apply point) (profile_left arity endpoints a b mark)
    exact (congrArg (fun m => m.value.apply ((nativeCone a b mark).left.value.value.apply point))
      (joint_coordinate (readSpan ends X.span) side)).symm.trans
      ((congrArg (endpointProjection side).value.apply agrees).symm.trans
        (endpointPairArrow_coordinate ends (old a b mark).left side ((profileName arity endpoints a b mark).apply point)))

theorem endpoint_right (side : Bool) :
    (nativeCone a b mark).right.thenMap (Y.span.leg side) =
      (endLeg arity endpoints a b mark side).thenMap ((ends side).asFunctor.map (old a b mark).right) := by
  apply Arrow.ext
  · exact (congrArg (P.models.thenDo (old a b mark).right) (Y.span.overId side)).trans
      ((P.models.then_id _).trans (P.models.id_then _).symm)
  · apply Map.equal_of_apply_eq
    intro d point
    have agrees := congrArg (fun m => m.apply point) (profile_right arity endpoints a b mark)
    exact (congrArg (fun m => m.value.apply ((nativeCone a b mark).right.value.value.apply point))
      (joint_coordinate (readSpan ends Y.span) side)).symm.trans
      ((congrArg (endpointProjection side).value.apply agrees).symm.trans
        (endpointPairArrow_coordinate ends (old a b mark).right side ((profileName arity endpoints a b mark).apply point)))

theorem leftMarked : (P.adjoinUniverse S).Marked (nativeCone a b mark).left :=
  ⟨priorMark a b mark, ⟨SignatureNativePrefixUniversePullbacks.leftUniform a.middle b.middle
    (old a b mark) (fill b mark).kan (fill b mark)⟩⟩

variable (relative : RelativeEndpointFills ends)

include relative in
private theorem endMarked (side : Bool) : (P.adjoinUniverse S).Marked (endLeg arity endpoints a b mark side) := by
  let lower := endLeg arity endpoints a b mark side
  let next := (ends side).asFunctor.map (old a b mark).left
  let composite := (P.adjoinUniverse S).composeMarked (leftMarked a b mark) (X.span.legMarked side)
  have whole : (P.adjoinUniverse S).Marked (lower.thenMap next) :=
    (endpoint_left arity endpoints a b mark side) ▸ composite
  have lifting : Kan Cofibrations.original lower.value.value :=
    DependentSum.composedKan (endpointProjectionKan (fun i => (ends i).family (old a b mark).apex) side)
      (nameKan arity endpoints a b mark)
  have matching : Kan Cofibrations.original (matchingMap lower) :=
    matchingKanOfVertical lower rfl rfl HEq.rfl lifting
  exact ⟨P.identityMarked _, ⟨SignatureNativePrefixMarkCancellation.matching lower next (Classical.choice whole.2)
    (relative _ (priorMark a b mark) side) matching⟩⟩

private def apexSpan : Span ends where
  middle := (nativeCone a b mark).apex
  leg := endLeg arity endpoints a b mark
  overId _ := rfl
  legMarked := endMarked arity endpoints a b mark relative

theorem apex_profile :
    (joint (readSpan ends (apexSpan arity endpoints a b mark relative))).value =
      profileName arity endpoints a b mark :=
  Map.equal_of_apply_eq fun x => endpointPair_ext
    (congrArg (fun m => m.value.apply x) (joint_coordinate (readSpan ends (apexSpan arity endpoints a b mark relative)) false))
    (congrArg (fun m => m.value.apply x) (joint_coordinate (readSpan ends (apexSpan arity endpoints a b mark relative)) true))

/-- The actual strict pullback carrier supports a jointly fibrant span
    with both original marked endpoint legs and the stated strict
    endpoint reads. -/
def apex : JointSpan ends :=
  ⟨apexSpan arity endpoints a b mark relative, (apex_profile arity endpoints a b mark relative).symm ▸
    nameKan arity endpoints a b mark⟩

end
end NatCubical.Glue.Sections.SignatureNativeJointSpanPullbackApex
