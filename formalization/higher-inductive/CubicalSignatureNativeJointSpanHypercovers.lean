import CubicalSignatureNativeJointSpanPullbackApex

namespace NatCubical.Glue.Sections.SignatureNativeJointSpanHypercovers

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativeVaryingReedySpans (JointSpan)
open SignatureNativeVaryingSignedSpanCategory (Move)
open SignatureNativePrefixUniverseModels (Arrow)
open SignatureNativeMarkedSpanReindexing (endpointPairArrow joint_map_read)
open SignatureNativeJointSpanMatching (category JointMarked project)
open SignatureNativeJointSpanPullbackApex
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Pullback HypercoverSystem)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  (arity : P.Supported S) (endpoints : ∀ i, EndpointSupport P (ends i)) (relative : RelativeEndpointFills ends)
  {X Y Z : JointSpan ends} (a : category.Hom X Z) (b : category.Hom Y Z) (mark : JointMarked b)

private abbrev next := apex arity endpoints a b mark relative
private abbrev middle := nativeCone a b mark

def left : category.Hom (next arity endpoints relative a b mark) X :=
  ⟨(middle a b mark).left, endpoint_left arity endpoints a b mark⟩

def right : category.Hom (next arity endpoints relative a b mark) Y :=
  ⟨(middle a b mark).right, endpoint_right arity endpoints a b mark⟩

section Lift

variable {W : JointSpan ends} (p : category.Hom W X) (q : category.Hom W Y)
  (fit : category.thenDo p a = category.thenDo q b)

private abbrev chosen :=
  (middle a b mark).lift p.middle q.middle (congrArg (fun f : category.Hom W Z => f.middle) fit)

private theorem leftRead :
    (chosen a b mark p q fit).thenMap (middle a b mark).left = p.middle :=
  (middle a b mark).lift_left p.middle q.middle (congrArg (fun f : category.Hom W Z => f.middle) fit)

private theorem rightRead :
    (chosen a b mark p q fit).thenMap (middle a b mark).right = q.middle :=
  (middle a b mark).lift_right p.middle q.middle (congrArg (fun f : category.Hom W Z => f.middle) fit)

private theorem value_square (side : Bool) :
    (chosen a b mark p q fit).value.value.thenMap (endLeg arity endpoints a b mark side).value.value =
      (W.span.leg side).value.value.thenMap ((ends side).change (chosen a b mark p q fit).old).value := by
  let f := chosen a b mark p q fit
  apply (signedCone endpoints a b mark side).hom_ext
  · have lower := congrArg f.value.value.thenMap (congrArg (fun m => m.value.value)
      (endpoint_left arity endpoints a b mark side)).symm
    have crossing := congrArg (fun m => m.value.value.thenMap (X.span.leg side).value.value)
      (leftRead a b mark p q fit)
    have middle := congrArg
      (fun m : Arrow W.span.middle ((ends side).asModel X.span.middle.old) => m.value.value) (p.signed side)
    have final := congrArg (W.span.leg side).value.value.thenMap
      ((congrArg (fun k => ((ends side).change k).value)
        (congrArg Arrow.old (leftRead a b mark p q fit)).symm).trans ((ends side).map_comp _ _))
    exact lower.trans (crossing.trans (middle.trans final))
  · have lower := congrArg f.value.value.thenMap (congrArg (fun m => m.value.value)
      (endpoint_right arity endpoints a b mark side)).symm
    have crossing := congrArg (fun m => m.value.value.thenMap (Y.span.leg side).value.value)
      (rightRead a b mark p q fit)
    have middle := congrArg
      (fun m : Arrow W.span.middle ((ends side).asModel Y.span.middle.old) => m.value.value) (q.signed side)
    have final := congrArg (W.span.leg side).value.value.thenMap
      ((congrArg (fun k => ((ends side).change k).value)
        (congrArg Arrow.old (rightRead a b mark p q fit)).symm).trans ((ends side).map_comp _ _))
    exact lower.trans (crossing.trans (middle.trans final))

private def lift : category.Hom W (next arity endpoints relative a b mark) where
  middle := chosen a b mark p q fit
  signed side := Arrow.ext
    ((P.models.then_id _).trans ((P.models.id_then _).symm.trans
      (congrArg (fun k => P.models.thenDo k (chosen a b mark p q fit).old) (W.span.overId side).symm)))
    (value_square arity endpoints a b mark p q fit side)

end Lift

/-- The literal total pullback is a categorical pullback of actual
    jointly fibrant spans under the stronger right mark. -/
def pullback : Pullback (D := category (ends := ends)) a b where
  apex := next arity endpoints relative a b mark
  left := left arity endpoints relative a b mark
  right := right arity endpoints relative a b mark
  square := Move.ext ends (middle a b mark).square
  lift p q fit := lift arity endpoints relative a b mark p q fit
  lift_left p q fit := Move.ext ends (leftRead a b mark p q fit)
  lift_right p q fit := Move.ext ends (rightRead a b mark p q fit)
  unique p q fit c read₀ read₁ :=
    Move.ext ends ((middle a b mark).unique p.middle q.middle (congrArg (fun f => f.middle) fit) c.middle
      (congrArg (fun f => f.middle) read₀) (congrArg (fun f => f.middle) read₁))

/-- The left leg of this actual pullback retains both its original
    arity-relative mark and its stronger joint mark. -/
theorem pullback_marked : JointMarked (left arity endpoints relative a b mark) := by
  refine ⟨leftMarked a b mark, ?_⟩
  let l := (middle a b mark).left
  let m := profileName arity endpoints a b mark
  let i := (endpointPairArrow ends (old a b mark).left).value.value
  have uniform := SignatureRelativeProfilePullbacks.matchingUniform (project X).value (project Y).value (project Z).value
    a.middle.value.value b.middle.value.value (endpointPairArrow ends a.middle.old).value.value
    (endpointPairArrow ends b.middle.old).value.value (joint_map_read Z a) (joint_map_read Z b)
    (totalCone arity a b mark) (profileCone arity endpoints a b mark) m
    (profile_left arity endpoints a b mark) (profile_right arity endpoints a b mark) (Classical.choice mark.2)
  let sourceMatch := SignatureRelativeProfilePullbacks.matching m (project X).value l.value.value i
    (profile_left arity endpoints a b mark).symm
  have exactMap : sourceMatch = SignatureNativeJointSpanMatching.matching (left arity endpoints relative a b mark) :=
    Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext rfl
      (congrArg (fun m => m.apply point) (apex_profile arity endpoints a b mark relative)).symm)
  exact ⟨exactMap ▸ uniform⟩

/-- Actual hypercovers on jointly fibrant span models with the
    strengthened relative joint marking. The only support is the
    original arity pullback, each signed endpoint pullback and the
    relative uniform endpoint comparison along old marks. -/
def hypercovers : HypercoverSystem (D := category (ends := ends)) JointMarked where
  identities := SignatureNativeJointSpanMatching.identityMarked
  composition := SignatureNativeJointSpanMatching.composeMarked _ _
  isomorphisms inverse := inverse.elim (SignatureNativeJointSpanMatching.isoMarked _)
  baseChange a b mark := ⟨pullback arity endpoints relative a b mark, pullback_marked arity endpoints relative a b mark⟩

end
end NatCubical.Glue.Sections.SignatureNativeJointSpanHypercovers
