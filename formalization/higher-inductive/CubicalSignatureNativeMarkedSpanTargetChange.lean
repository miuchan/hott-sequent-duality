import CubicalSignatureProfileMatchingBaseChange
import CubicalSignatureNativeMarkedTransportRowLifts
import CubicalSignatureNativeJointSpanMatching

namespace NatCubical.Glue.Sections.SignatureNativeMarkedSpanTargetChange

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativeVaryingReedySpans (JointSpan)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills)
open SignatureNativeMarkedSpanReindexing
  (object project project_jointPullback endpointPairArrow endpointPairArrow_coordinate joint_map_read)
open SignatureNativeJointSpanMatching (JointMarked markedOfEarlierIso)
open SignatureNativeEndpointSpanReedyReplacement (endpointProjection endpointPair_ext)
open SignatureNativePrefixUniverseVerticalMaps (read write_read write_marked)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureProfileMatchingBaseChange (uniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S)

private abbrev spans := SignatureNativeVaryingReedySpans.category ends

private abbrev profileMap {X Y : P.models.Obj} (f : P.models.Hom X Y) :=
  (endpointPairArrow ends f).value.value

private theorem profile_comp {X Y Z : P.models.Obj} (f : P.models.Hom X Y) (g : P.models.Hom Y Z) :
    profileMap ends (P.models.thenDo f g) = (profileMap ends f).thenMap (profileMap ends g) := by
  apply Map.equal_of_apply_eq
  intro d point
  have read (side : Bool) :
      (endpointProjection (ends := fun side => (ends side).family Z) side).value.apply
        ((profileMap ends (P.models.thenDo f g)).apply point) =
      (endpointProjection (ends := fun side => (ends side).family Z) side).value.apply
        (((profileMap ends f).thenMap (profileMap ends g)).apply point) :=
    (endpointPairArrow_coordinate ends _ side point).trans
      ((congrArg (fun map => map.apply ((endpointProjection side).value.apply point)) ((ends side).map_comp f g)).trans
        (((endpointPairArrow_coordinate ends g side ((profileMap ends f).apply point)).trans
          (congrArg ((ends side).change g).value.apply (endpointPairArrow_coordinate ends f side point))).symm))
  exact endpointPair_ext (read false) (read true)

theorem profile_id (X : P.models.Obj) :
    profileMap ends (P.models.id X) = Map.identityMap _ := by
  apply Map.equal_of_apply_eq
  intro d point
  apply endpointPair_ext
  · exact (endpointPairArrow_coordinate ends _ false point).trans
      (congrArg (fun map => map.apply ((endpointProjection false).value.apply point)) ((ends false).map_id X))
  · exact (endpointPairArrow_coordinate ends _ true point).trans
      (congrArg (fun map => map.apply ((endpointProjection true).value.apply point)) ((ends true).map_id X))

variable {X : P.models.Obj} {Y Z : JointSpan ends}
  (j : (spans ends).Hom Y Z) (a : P.models.Hom X Y.span.middle.old) (b : P.models.Hom X Z.span.middle.old)
  (compatible : b = P.models.thenDo a j.middle.old)
  (fills : RelativeEndpointFills ends) (ha : P.Marked a) (hb : P.Marked b)

abbrev before := object Y a (fills a ha) ha
abbrev after := object Z b (fills b hb) hb

variable (changed : (spans ends).Hom (before ends a fills ha) (after ends b fills hb))
  (identity : changed.middle.old = P.models.id X)
  (reads : (spans ends).thenDo changed (project Z b (fills b hb) hb) =
    (spans ends).thenDo (project Y a (fills a ha) ha) j)

private abbrev joint := @SignatureNativeJointSpanMatching.project

include compatible in
private theorem oldChange : profileMap ends b = (profileMap ends a).thenMap (profileMap ends j.middle.old) :=
  (congrArg (profileMap ends) compatible).trans (profile_comp ends a j.middle.old)

include identity in
private theorem readProfile :
    changed.middle.value.value.thenMap (joint (after ends b fills hb)).value = (joint (before ends a fills ha)).value :=
  (joint_map_read (after ends b fills hb) changed).trans
    (congrArg (joint (before ends a fills ha)).value.thenMap
      ((congrArg (profileMap ends) identity).trans (profile_id ends X)))

/-- Changing the target along a joint-marked arrow at the same earlier
    source has genuine original uniform fillers on the entire mixed
    endpoint pullback. The factor retains both the receiving cube and
    its complete fixed joint profile. -/
def uniformOfJointTarget (mark : JointMarked j) :
    UniformFillers (over := changed.middle.value.value) Cofibrations.original :=
  uniform (joint Y).value (joint Z).value j.middle.value.value (profileMap ends a) (profileMap ends j.middle.old)
    (joint_map_read Z j) (project_jointPullback Y a (fills a ha) ha)
    (oldChange ends j a b compatible ▸ project_jointPullback Z b (fills b hb) hb) changed.middle.value.value
    (congrArg (fun f => f.middle.value.value) reads) (readProfile ends a b fills ha hb changed identity)
    (Classical.choice mark.2)

include compatible identity reads in
theorem originalMarkedOfJointTarget (mark : JointMarked j) :
    SignatureNativeVaryingSignedSpanCategory.Marked ends changed := by
  let native := changed.middle
  let displayed := read X native identity
  have original := (write_marked X displayed).mpr
    ⟨uniformOfJointTarget ends j a b compatible fills ha hb changed identity reads mark⟩
  show (P.adjoinUniverse S).Marked native
  exact write_read X native identity ▸ original

include compatible identity reads in
/-- The same fixed-source action is itself joint-marked in the actual
    native category. -/
theorem jointMarkedOfJointTarget (mark : JointMarked j) : JointMarked changed := by
  have inv : RoofLocalization.Inverse (E := P.models) changed.middle.old :=
    identity.symm ▸ ⟨P.models.id X, P.models.id_then _, P.models.id_then _⟩
  exact markedOfEarlierIso changed inv (originalMarkedOfJointTarget ends j a b compatible fills ha hb changed identity reads mark)

end
end NatCubical.Glue.Sections.SignatureNativeMarkedSpanTargetChange
