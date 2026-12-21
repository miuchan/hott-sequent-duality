import CubicalSignatureNativeSpanCylinderRoutes
import CubicalSignatureNativeGuardedCellModelsPullbacks

namespace NatCubical.Glue.Sections.SignatureNativeVerticalPullbackPreservation

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixCylinders (cylinder)
open SignatureNativeVaryingReedySpans (JointSpan transport)
open SignatureNativeVaryingTransportRoutes (Way)
open SignatureNativeVaryingSpanCylinder (display signedArrow)
open SignatureNativeSpanCylinderRoutes
  (SignedCylinderMap render readCylinder render_read_value render_post render_injective)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Pullback)
open RoofLocalization (Inverse)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  {X Y V W : Model ends} (a : Arrow X V) (b : Arrow Y V)
  (left : Arrow W X) (right : Arrow W Y)

private abbrev spans := SignatureNativeVaryingReedySpans.category ends
private abbrev T := transport ends

/-- The raw pullback must retain its complete total cone. Only the
    old components of the two projections on the vertical side
    need be invertible. -/
structure Chart where
  commutes : left.thenMap a = right.thenMap b
  earlierLeft : Inverse (E := P.models) left.native.old
  earlierRight : Inverse (E := P.models) b.native.old
  total : TotalPullback a.native.value.value b.native.value.value left.native.value.value right.native.value.value

variable (chart : Chart a b left right)
variable {Z : JointSpan ends} (g : Way Z X) (h : Way Z Y)
  (agrees : spans.thenDo g (T.map a) = spans.thenDo h (T.map b))

private abbrev earlier :=
  P.models.thenDo g.middle.old chart.earlierLeft.inv

private theorem earlier_left :
    P.models.thenDo (earlier a b left right chart g) left.native.old = g.middle.old :=
  (P.models.assoc _ _ _).trans
    ((congrArg (P.models.thenDo g.middle.old) chart.earlierLeft.inv_forward).trans (P.models.then_id _))

include agrees in
private theorem earlier_right :
    P.models.thenDo (earlier a b left right chart g) right.native.old = h.middle.old := by
  apply Inverse.cancel_right chart.earlierRight
  calc
    _ = P.models.thenDo (earlier a b left right chart g) (P.models.thenDo right.native.old b.native.old) :=
      P.models.assoc _ _ _
    _ = P.models.thenDo (earlier a b left right chart g) (P.models.thenDo left.native.old a.native.old) :=
      congrArg (P.models.thenDo (earlier a b left right chart g))
        (congrArg (fun m => m.native.old) chart.commutes).symm
    _ = P.models.thenDo (P.models.thenDo (earlier a b left right chart g) left.native.old) a.native.old :=
      (P.models.assoc _ _ _).symm
    _ = P.models.thenDo g.middle.old a.native.old :=
      congrArg (fun k => P.models.thenDo k a.native.old) (earlier_left a b left right chart g)
    _ = P.models.thenDo h.middle.old b.native.old := congrArg (fun m : spans.Hom Z (T.obj V) => m.middle.old) agrees

private theorem clock_injective {M N : P.models.Obj} {f : P.models.Hom M N}
    (inv : Inverse (E := P.models) f) (d : Nat) :
    Function.Injective (@((cylinder S).change f).apply d) := by
  intro x y same
  have cancel (z : (SignatureNativeCodeLinePullbacks.Cylinder (S.space M)).At d) :
      ((cylinder S).change inv.inv).apply (((cylinder S).change f).apply z) = z :=
    congrArg (fun m => m.apply z) (((cylinder S).change_comp f inv.inv).symm.trans
      ((congrArg (fun m => (cylinder S).change m) inv.forward_inv).trans ((cylinder S).change_id M)))
  exact (cancel x).symm.trans ((congrArg ((cylinder S).change inv.inv).apply same).trans (cancel y))

include agrees in
private theorem raw_agrees :
    (render g).display.value.thenMap a.native.value.value =
      (render h).display.value.thenMap b.native.value.value :=
  (render_post g a).symm.trans
    ((congrArg (fun m : Way Z V => (render m).display.value) agrees).trans (render_post h b))

private def raw :=
  chart.total.lift (render g).display.value (render h).display.value (raw_agrees a b g h agrees)

private theorem raw_left :
    (raw a b left right chart g h agrees).thenMap left.native.value.value = (render g).display.value :=
  chart.total.lift_left _ _ _

private theorem raw_right :
    (raw a b left right chart g h agrees).thenMap right.native.value.value = (render h).display.value :=
  chart.total.lift_right _ _ _

private theorem raw_over {d : Nat} (point : (display ends Z.span).data.total.At d) :
    W.native.projection.apply ((raw a b left right chart g h agrees).apply point) =
      ((cylinder S).change (earlier a b left right chart g)).apply ((display ends Z.span).data.project.apply point) := by
  apply clock_injective (S := S) chart.earlierLeft d
  let cube := (display ends Z.span).data.project.apply point
  have first := (left.native.value.over ((raw a b left right chart g h agrees).apply point)).symm
  have second := congrArg X.native.projection.apply
    (congrArg (fun m => m.apply point) (raw_left a b left right chart g h agrees))
  have third := (render g).display.over point
  have fourth := congrArg (fun m => m.apply cube)
    ((congrArg (fun f => (cylinder S).change f) (earlier_left a b left right chart g)).symm.trans
      ((cylinder S).change_comp (earlier a b left right chart g) left.native.old))
  exact first.trans (second.trans (third.trans fourth))

private theorem sign_after {T : Model ends} (leg : Arrow W T) {M : P.models.Obj}
    (first : P.models.Hom M W.old) (side : Bool) :
    ((ends side).change (P.models.thenDo first leg.native.old)).value.thenMap (T.includeEnd side).value =
      (((ends side).change first).value.thenMap (W.includeEnd side).value).thenMap leg.native.value.value :=
  (congrArg (fun m => m.thenMap (T.includeEnd side).value) ((ends side).map_comp first leg.native.old)).trans
    (congrArg ((ends side).change first).value.thenMap (leg.atEnd side).symm)

private theorem raw_signs (side : Bool) :
    (signedArrow ends Z.span side).total.value.thenMap (raw a b left right chart g h agrees) =
      ((ends side).change (earlier a b left right chart g)).value.thenMap (W.includeEnd side).value := by
  apply chart.total.hom_ext
  · exact (congrArg (signedArrow ends Z.span side).total.value.thenMap (raw_left a b left right chart g h agrees)).trans
      (((render g).signs side).trans
        ((congrArg (fun f => ((ends side).change f).value.thenMap (X.includeEnd side).value)
          (earlier_left a b left right chart g).symm).trans (sign_after left (earlier a b left right chart g) side)))
  · exact (congrArg (signedArrow ends Z.span side).total.value.thenMap (raw_right a b left right chart g h agrees)).trans
      (((render h).signs side).trans
        ((congrArg (fun f => ((ends side).change f).value.thenMap (Y.includeEnd side).value)
          (earlier_right a b left right chart g h agrees).symm).trans (sign_after right (earlier a b left right chart g) side)))

private def named : SignedCylinderMap (Z := Z) (Y := W) (earlier a b left right chart g) where
  display := ⟨raw a b left right chart g h agrees, raw_over a b left right chart g h agrees⟩
  signs := raw_signs a b left right chart g h agrees

/-- Read the actual lifted full cylinder into the transported
    pullback, retaining its two original signed names. -/
def lift : Way Z W :=
  readCylinder (named a b left right chart g h agrees)

theorem lift_left :
    spans.thenDo (lift a b left right chart g h agrees) (T.map left) = g :=
  render_injective (earlier_left a b left right chart g)
    ((render_post (lift a b left right chart g h agrees) left).trans
      ((congrArg (fun m => m.thenMap left.native.value.value)
        (render_read_value (named a b left right chart g h agrees))).trans
        (raw_left a b left right chart g h agrees)))

theorem lift_right :
    spans.thenDo (lift a b left right chart g h agrees) (T.map right) = h :=
  render_injective (earlier_right a b left right chart g h agrees)
    ((render_post (lift a b left right chart g h agrees) right).trans
      ((congrArg (fun m => m.thenMap right.native.value.value)
        (render_read_value (named a b left right chart g h agrees))).trans
        (raw_right a b left right chart g h agrees)))

theorem lift_unique (candidate : Way Z W)
    (readsLeft : spans.thenDo candidate (T.map left) = g)
    (readsRight : spans.thenDo candidate (T.map right) = h) :
    candidate = lift a b left right chart g h agrees := by
  apply render_injective
  · apply Inverse.cancel_right chart.earlierLeft
    exact (congrArg (fun m => m.middle.old) readsLeft).trans (earlier_left a b left right chart g).symm
  · apply chart.total.hom_ext
    · exact (render_post candidate left).symm.trans
        ((congrArg (fun m => (render m).display.value) readsLeft).trans
          ((congrArg (fun m => (render m).display.value) (lift_left a b left right chart g h agrees).symm).trans
            (render_post (lift a b left right chart g h agrees) left)))
    · exact (render_post candidate right).symm.trans
        ((congrArg (fun m => (render m).display.value) readsRight).trans
          ((congrArg (fun m => (render m).display.value) (lift_right a b left right chart g h agrees).symm).trans
            (render_post (lift a b left right chart g h agrees) right)))

/-- Transport carries the given literal-total vertical pullback to
    a categorical pullback on the original jointly fibrant spans. -/
def pullback : Pullback (D := spans (ends := ends)) (T.map a) (T.map b) where
  apex := T.obj W
  left := T.map left
  right := T.map right
  square := ((T.map_comp left a).symm.trans
    ((congrArg T.map chart.commutes).trans (T.map_comp right b)))
  lift g h agrees := lift a b left right chart g h agrees
  lift_left g h agrees := lift_left a b left right chart g h agrees
  lift_right g h agrees := lift_right a b left right chart g h agrees
  unique g h agrees c readsLeft readsRight := lift_unique a b left right chart g h agrees c readsLeft readsRight

end
end NatCubical.Glue.Sections.SignatureNativeVerticalPullbackPreservation
