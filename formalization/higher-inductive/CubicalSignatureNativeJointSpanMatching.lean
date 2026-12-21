import CubicalSignatureNativeMarkedSpanReindexing
import CubicalSignatureRelativeProfileMatchingComposition
import SyntacticCwFHammockWords

namespace NatCubical.Glue.Sections.SignatureNativeJointSpanMatching

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativeVaryingReedySpans (JointSpan)
open SignatureNativeEndpointSpanReedyReplacement (endpointPair joint endpointProjection endpointPair_ext)
open SignatureNativeVaryingSpanFixedComparison (readSpan)
open SignatureNativeMarkedSpanReindexing (endpointPairArrow endpointPairArrow_coordinate joint_map_read project_jointPullback project_marked)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open RoofLocalization (Inverse)
open CubicalMaps (Iso)
open SyntacticCwF.Hammock (Marking)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}

abbrev category := SignatureNativeVaryingReedySpans.category ends

abbrev endpointProfile (ends : Bool → Endpoint S) (old : P.models.Obj) :=
  endpointPair (fun side => (ends side).family old)

abbrev project (Z : JointSpan ends) :=
  joint (readSpan ends Z.span)

variable {X Y : JointSpan ends} (f : category.Hom X Y)

abbrev change := (endpointPairArrow ends f.middle.old).value

abbrev Target :=
  (change f).value.pullback (project Y).value

/-- An actual relative matching request prescribes the earlier span
    cube and both source endpoint values. -/
def matching : Map X.span.middle.total (Target f) :=
  SignatureRelativeProfilePullbacks.matching (project X).value (project Y).value
    f.middle.value.value (change f).value (joint_map_read Y f)

/-- This is a stronger mark than the original arity-relative mark,
    requiring chosen uniform lifts over the entire endpoint pair. -/
def JointMarked :=
  SignatureNativeVaryingSignedSpanCategory.Marked ends f ∧
    Nonempty (UniformFillers (over := matching f) Cofibrations.original)

section Algebra

private theorem paired_id (X : P.models.Obj) :
    (endpointPairArrow ends (P.models.id X)).value.value = Map.identityMap _ := by
  apply Map.equal_of_apply_eq
  intro d point
  apply endpointPair_ext
  · exact (endpointPairArrow_coordinate ends (P.models.id X) false point).trans
      (congrArg (fun m => m.apply ((endpointProjection false).value.apply point)) ((ends false).map_id X))
  · exact (endpointPairArrow_coordinate ends (P.models.id X) true point).trans
      (congrArg (fun m => m.apply ((endpointProjection true).value.apply point)) ((ends true).map_id X))

private theorem paired_comp {X Y Z : P.models.Obj} (f : P.models.Hom X Y) (g : P.models.Hom Y Z) :
    (endpointPairArrow ends (P.models.thenDo f g)).value.value =
      (endpointPairArrow ends f).value.value.thenMap (endpointPairArrow ends g).value.value := by
  apply Map.equal_of_apply_eq
  intro d point
  have coord (side : Bool) :
      (endpointProjection (ends := fun k => (ends k).family Z) side).value.apply
        ((endpointPairArrow ends (P.models.thenDo f g)).value.value.apply point) =
      (endpointProjection (ends := fun k => (ends k).family Z) side).value.apply
        (((endpointPairArrow ends f).value.value.thenMap (endpointPairArrow ends g).value.value).apply point) :=
    (endpointPairArrow_coordinate ends (P.models.thenDo f g) side point).trans
      ((congrArg (fun map => map.apply ((endpointProjection side).value.apply point)) ((ends side).map_comp f g)).trans
        (((endpointPairArrow_coordinate ends g side ((endpointPairArrow ends f).value.value.apply point)).trans
          (congrArg ((ends side).change g).value.apply (endpointPairArrow_coordinate ends f side point))).symm))
  exact endpointPair_ext (coord false) (coord true)

private def retype {X Y A B : Presheaf.{u}} (p : Map X A) (q : Map Y B) (a : Map X Y)
    {i j : Map A B} (same : i = j) (first : a.thenMap q = p.thenMap i) (next : a.thenMap q = p.thenMap j)
    (fills : UniformFillers (over := SignatureRelativeProfilePullbacks.matching p q a i first) Cofibrations.original) :
    UniformFillers (over := SignatureRelativeProfilePullbacks.matching p q a j next) Cofibrations.original := by
  cases same
  exact fills

variable {Z : JointSpan ends} (g : category.Hom Y Z)

/-- Stronger marks compose by retaining both original complete joint
    requests through the actual displayed matching composition. -/
theorem composeMarked (first : JointMarked f) (next : JointMarked g) :
    JointMarked (category.thenDo f g) := by
  refine ⟨(P.adjoinUniverse S).composeMarked first.1 next.1, ?_⟩
  have changed : (change (category.thenDo f g)).value = (change f).value.thenMap (change g).value :=
    paired_comp f.middle.old g.middle.old
  let chosen := SignatureRelativeProfileMatchingComposition.composeUniform
    (project X).value (project Y).value (project Z).value f.middle.value.value g.middle.value.value
    (change f).value (change g).value (joint_map_read Y f) (joint_map_read Z g)
    (Classical.choice first.2) (Classical.choice next.2)
  exact ⟨retype (project X).value (project Z).value _ changed.symm _ (joint_map_read Z (category.thenDo f g)) chosen⟩

private def profileIso (prior : Inverse (E := P.models) f.middle.old) :
    Iso (endpointProfile ends X.span.middle.old).family.total
      (endpointProfile ends Y.span.middle.old).family.total :=
  ⟨(change f).value, (endpointPairArrow ends prior.inv).value.value,
    fun x => congrArg (fun m => m.apply x)
      ((paired_comp f.middle.old prior.inv).symm.trans
        ((congrArg (fun k => (endpointPairArrow ends k).value.value) prior.forward_inv).trans (paired_id X.span.middle.old))),
    fun y => congrArg (fun m => m.apply y)
      ((paired_comp prior.inv f.middle.old).symm.trans
        ((congrArg (fun k => (endpointPairArrow ends k).value.value) prior.inv_forward).trans (paired_id Y.span.middle.old)))⟩

private def arityIso (prior : Inverse (E := P.models) f.middle.old) :
    Iso (S.space X.span.middle.old) (S.space Y.span.middle.old) :=
  ⟨S.change f.middle.old, S.change prior.inv,
    fun x => congrArg (fun m => m.apply x)
      ((S.change_comp f.middle.old prior.inv).symm.trans
        ((congrArg (fun k => S.change k) prior.forward_inv).trans (S.change_id X.span.middle.old))),
    fun y => congrArg (fun m => m.apply y)
      ((S.change_comp prior.inv f.middle.old).symm.trans
        ((congrArg (fun k => S.change k) prior.inv_forward).trans (S.change_id Y.span.middle.old)))⟩

/-- Over an earlier isomorphism the original span mark already
    supplies both prescribed endpoint values in relative matching. -/
theorem markedOfEarlierIso (prior : Inverse (E := P.models) f.middle.old)
    (mark : SignatureNativeVaryingSignedSpanCategory.Marked ends f) : JointMarked f := by
  have commutes : f.middle.value.value.thenMap Y.span.middle.projection =
      X.span.middle.projection.thenMap (S.change f.middle.old) :=
    Map.equal_of_apply_eq f.middle.value.over
  let absolute := SignatureRelativeProfileMatchingComposition.uniformToAbsolute commutes
    (arityIso f prior) rfl (Classical.choice mark.2)
  exact ⟨mark, ⟨SignatureRelativeProfileMatchingComposition.uniformFromAbsolute
    (joint_map_read Y f) (profileIso f prior) rfl absolute⟩⟩

theorem isoMarked (inverse : Inverse (E := category (ends := ends)) f) : JointMarked f := by
  let backward := inverse.inv
  have native : Inverse (E := (P.adjoinUniverse S).models) f.middle :=
    ⟨backward.middle, congrArg (fun m => m.middle) inverse.forward_inv, congrArg (fun m => m.middle) inverse.inv_forward⟩
  let total : Iso X.span.middle.total Y.span.middle.total :=
    ⟨f.middle.value.value, backward.middle.value.value,
      fun x => congrArg (fun m => m.middle.value.value.apply x) inverse.forward_inv,
      fun y => congrArg (fun m => m.middle.value.value.apply y) inverse.inv_forward⟩
  let earlier : Inverse (E := P.models) f.middle.old :=
    ⟨backward.middle.old, congrArg (fun m => m.middle.old) inverse.forward_inv,
      congrArg (fun m => m.middle.old) inverse.inv_forward⟩
  exact ⟨(P.adjoinUniverse S).isoMarked native,
    ⟨SignatureRelativeProfileMatchingComposition.inverseUniform (joint_map_read Y f) total (profileIso f earlier) rfl rfl⟩⟩

theorem identityMarked (X : JointSpan ends) : JointMarked ((category (ends := ends)).id X) :=
  isoMarked _ ⟨category.id X, category.id_then _, category.id_then _⟩

/-- The strengthened span maps form a marking on the actual native
    span category. They retain the original earlier and total marks. -/
def marks (ends : Bool → Endpoint S) : Marking (category (ends := ends)) where
  weak := JointMarked
  identity := identityMarked
  compose := composeMarked _ _

section Reindex

open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativePrefixCodeLineEndpointPaths (interpretedArrow)

variable {U : P.models.Obj} (old : P.models.Hom U Y.span.middle.old)
  (chosen : ∀ side, UniformFillers (over := matchingMap (interpretedArrow (ends side) old)) Cofibrations.original)
  (prior : P.Marked old)

/-- The mixed reindexing projection is a stronger joint mark: its
    relative joint comparison is the original strict total
    pullback chart, so the entire joint request has a unique lift. -/
theorem reindexMarked :
    JointMarked (SignatureNativeMarkedSpanReindexing.project Y old chosen prior) :=
  ⟨project_marked Y old chosen prior,
    ⟨SignatureRelativeProfileMatchingComposition.uniformOfPullback (project_jointPullback Y old chosen prior)⟩⟩

end Reindex

end Algebra

end
end NatCubical.Glue.Sections.SignatureNativeJointSpanMatching
