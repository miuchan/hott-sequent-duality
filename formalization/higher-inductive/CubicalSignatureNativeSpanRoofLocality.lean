import CubicalSignatureNativeCoarseSpanRoofReplacement
import CubicalSignatureNativeMarkedVerticalSpanPullback
import CubicalSignatureRoofPostSelectedPullbacks
import CubicalSignatureCartesianLiftPullback

namespace NatCubical.Glue.Sections.SignatureNativeSpanRoofLocality

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativeVaryingReedySpans (JointSpan)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills earlierSpan spanLift)
open SignatureNativeCoarseSpanDenominatorLifts (denominators reindex factorNaturally factor_projects)
open SignatureNativeCoarseSpanRoofReplacement
  (diagram backNatural forwardNatural graphNatural back_marked forward_marked graph_back graph_forward)
open SignatureNativeVaryingSignedSpanCategory (Marked)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle Pullback)
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection
open SignatureMarkedRoofTargetChange (post)
open SignatureSimplicialFibrantReduction (nativeRealization)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}

private abbrev spans := SignatureNativeVaryingReedySpans.category ends
private abbrev coarse := SignatureNativeVaryingMarkedTransportRows.spanMarks ends
private abbrev original := SignatureNativeMarkedTransportRowLifts.spanMarks ends

variable (fills : RelativeEndpointFills ends) {X Y : JointSpan ends}
  (arrow : spans.Hom X Y) (marked : coarse.weak arrow)

private abbrev denominator : (denominators Y).Obj := ⟨X, arrow, marked⟩

/-- The terminal leg is the actual Cartesian lift over the earlier mark. -/
abbrev last := spanLift ends Y arrow.middle.old (fills _ marked) marked

private abbrev corrected := (diagram Y fills).obj (denominator arrow marked)

private abbrev receive := (reindex Y fills).obj (denominator arrow marked)

private abbrev back := (backNatural Y fills).component (denominator arrow marked)
private abbrev forward := (forwardNatural Y fills).component (denominator arrow marked)
private abbrev graph := (graphNatural Y fills).component (denominator arrow marked)

private theorem back_covers : original.weak (back fills arrow marked) :=
  back_marked Y fills (denominator arrow marked)

private theorem forward_covers : original.weak (forward fills arrow marked) :=
  forward_marked Y fills (denominator arrow marked)

private theorem back_vert :
    HEq (back fills arrow marked).middle.old (P.models.id X.span.middle.old) :=
  HEq.rfl

private theorem forward_vert :
    HEq (forward fills arrow marked).middle.old (P.models.id (receive fills arrow marked).span.middle.old) :=
  HEq.rfl

private theorem graph_back_identity :
    spans.thenDo (graph fills arrow marked) (back fills arrow marked) = spans.id X :=
  graph_back Y fills (denominator arrow marked)

variable {U V : JointSpan ends} (vertical : spans.Hom U V)
  (same : U.span.middle.old = V.span.middle.old)
  (overId : HEq vertical.middle.old (P.models.id V.span.middle.old))
  (covered : original.weak vertical) (source : JointSpan ends)

/-- Pullbacks against an originally marked vertical arrow induce a selection
    on the original coarse roofs with all strict refinements. -/
def verticalChoices (roof : Cocycle coarse.weak source V) :
    {p : Pullback roof.right vertical // coarse.weak p.left} :=
  ⟨SignatureNativeMarkedVerticalSpanPullback.pullback roof.right vertical same overId covered,
    (SignatureNativeMarkedVerticalSpanPullback.left_marked roof.right vertical same overId covered).1⟩

/-- Postcomposition by a vertical original mark preserves the full realized coarse roof nerve. -/
def verticalInverse : Inverse (nativeRealization.nerveFunctor.map (post coarse.weak source vertical)) :=
  SignatureRoofPostSelectedPullbacks.realizedInverse coarse source vertical
    (verticalChoices vertical same overId covered source)

private def factorsThroughVertical (fills : RelativeEndpointFills ends) (source : JointSpan ends)
    (arrow : spans.Hom X Y) (marked : coarse.weak arrow) :
    Inverse (nativeRealization.nerveFunctor.map
      (post coarse.weak source ((factorNaturally Y fills).component (denominator arrow marked)))) :=
  SignatureRoofPostSelectedPullbacks.realizedFactorInverse coarse source _ (graph fills arrow marked)
    (back fills arrow marked) (forward fills arrow marked) (graph_back_identity fills arrow marked)
    (graph_forward Y fills (denominator arrow marked))
    (verticalInverse (back fills arrow marked) rfl (back_vert fills arrow marked) (back_covers fills arrow marked) source)
    (verticalInverse (forward fills arrow marked) rfl (forward_vert fills arrow marked) (forward_covers fills arrow marked) source)

private def appendCart (fills : RelativeEndpointFills ends) (source : JointSpan ends) (arrow : spans.Hom X Y)
    (marked : coarse.weak arrow) (inverted : Inverse (nativeRealization.nerveFunctor.map
      (post coarse.weak source (last fills arrow marked).project))) :
    Inverse (nativeRealization.nerveFunctor.map (post coarse.weak source arrow)) := by
  have factors : spans.thenDo ((factorNaturally Y fills).component (denominator arrow marked))
      (last fills arrow marked).project = arrow := factor_projects Y fills (denominator arrow marked)
  exact factors ▸ SignatureRoofPostSelectedPullbacks.realizedCompositeInverse coarse source
      ((factorNaturally Y fills).component (denominator arrow marked)) (last fills arrow marked).project
      (factorsThroughVertical fills source arrow marked) inverted

/-- The right leg may change the earlier model arbitrarily. Only the old pulled left arrow needs a mark. -/
def cartesianChoices (fills : RelativeEndpointFills ends) (source : JointSpan ends) (arrow : spans.Hom X Y)
    (marked : coarse.weak arrow) (roof : Cocycle coarse.weak source Y) :
    {p : Pullback roof.right (last fills arrow marked).project // coarse.weak p.left} :=
  let earlier := P.markedPullback roof.right.middle.old arrow.middle.old marked
  let lift := spanLift ends roof.apex earlier.val.cone.left (fills _ earlier.property) earlier.property
  ⟨SignatureCartesianLiftPullback.pullback (earlierSpan ends) roof.right (last fills arrow marked) earlier.val.cone lift,
    earlier.property⟩

/-- Every arrow over an earlier mark is inverted by postcomposition on the realized coarse span roofs. -/
def coarseInverse (fills : RelativeEndpointFills ends) (source : JointSpan ends) (arrow : spans.Hom X Y)
    (marked : coarse.weak arrow) : Inverse (nativeRealization.nerveFunctor.map (post coarse.weak source arrow)) :=
  appendCart fills source arrow marked
    (SignatureRoofPostSelectedPullbacks.realizedInverse coarse source (last fills arrow marked).project
      (cartesianChoices fills source arrow marked))

private abbrev widen (source target : JointSpan ends) :=
  SignatureMarkedRoofReplacement.includeOriginal (W := original (ends := ends)) (V := coarse (ends := ends))
    (X := source) target (fun _ mark => mark.1)

private theorem widen_post (source : JointSpan ends) (map : spans.Hom U V) :
    (post original.weak source map).comp (widen source V) = (widen source U).comp (post coarse.weak source map) :=
  Functor.ext_pointwise (fun _ => rfl) (fun _ => HEq.rfl)

private def transfer (fills : RelativeEndpointFills ends) (source : JointSpan ends) (map : spans.Hom U V)
    (inverted : Inverse (nativeRealization.nerveFunctor.map (post coarse.weak source map))) :
    Inverse (nativeRealization.nerveFunctor.map (post original.weak source map)) :=
  let R := nativeRealization.nerveFunctor
  InvertibleSquare.top ((R.map_comp (post original.weak source map) (widen source V)).symm.trans
    ((congrArg R.map (widen_post source map)).trans (R.map_comp (widen source U) (post coarse.weak source map))))
    (SignatureNativeCoarseSpanRoofReplacement.realizedInverse source fills U)
    (SignatureNativeCoarseSpanRoofReplacement.realizedInverse source fills V) inverted

/-- Postcomposition on the full original span roof nerves is local at every original mark. -/
def originalInverse (fills : RelativeEndpointFills ends) (source : JointSpan ends) (map : spans.Hom U V)
    (marked : original.weak map) : Inverse (nativeRealization.nerveFunctor.map (post original.weak source map)) :=
  transfer fills source map (coarseInverse fills source map marked.1)

end
end NatCubical.Glue.Sections.SignatureNativeSpanRoofLocality
