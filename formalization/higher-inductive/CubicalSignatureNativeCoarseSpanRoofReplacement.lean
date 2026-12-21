import CubicalSignatureNativeCoarseSpanDenominatorLifts
import CubicalSignatureNativeReedySpanFactorAction
import CubicalSignatureMarkedRoofReplacement

namespace NatCubical.Glue.Sections.SignatureNativeCoarseSpanRoofReplacement

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativeVaryingReedySpans (JointSpan includeFixed)
open SignatureNativeVaryingSpanFixedComparison (readSpan)
open SignatureNativePrefixUniverseVerticalMaps (read write write_marked)
open SignatureNativePrefixUniverseModels (Arrow)
open SignatureNativeMarkedSpanReindexing (endpointPairArrow joint_map_read)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan)
open SignatureNativeReedySpanMarkedFactor (markedFactor ambientLastUniform)
open SignatureNativeCoarseSpanDenominatorLifts
  (denominators oldApex reindex toTarget toTarget_marked factorNaturally factor_earlier factor_projects reindex_earlier)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills)
open SignatureNativeVaryingSignedSpanCategory (Move)
open SignatureNativeVaryingMarkedTransportRows
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open SignatureCocycleNerveInitiality (constant)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureMarkedRoofReplacement (Replacement)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  (X : JointSpan ends) (fills : RelativeEndpointFills ends)

private abbrev spans := SignatureNativeVaryingReedySpans.category ends
private abbrev previous (r : (denominators X).Obj) := r.apex.span.middle.old
private abbrev receive (r : (denominators X).Obj) := (reindex X fills).obj r
private abbrev previousArrow (r : (denominators X).Obj) := (factorNaturally X fills).component r
private abbrev endAt (x : P.models.Obj) := fun side => (ends side).family x

private def fixed (Z : JointSpan ends) : ReedySpan (endAt (ends := ends) Z.span.middle.old) :=
  ⟨readSpan ends Z.span, Z.kan⟩

private abbrev C (r : (denominators X).Obj) := SignatureNativeEndpointSpanReedyFunctor.category (endAt (ends := ends) (previous X r))

private def fixedVertical (r : (denominators X).Obj) :
    (C X r).Hom (fixed r.apex) (fixed (receive X fills r)) where
  value := read (previous X r) (previousArrow X fills r).middle (factor_earlier X fills r)
  commutes side := FamilyMap.equal_of_value_eq fun point =>
    (congrArg (fun m => m.value.value.apply point) ((previousArrow X fills r).signed side)).trans
      (congrArg (fun m => m.apply ((r.apex.span.leg side).value.value.apply point))
        ((congrArg (fun k => ((ends side).change k).value) (factor_earlier X fills r)).trans
          ((ends side).map_id (previous X r))))

private abbrev fixedFactor (r : (denominators X).Obj) :=
  markedFactor (fixedVertical X fills r) (ambientLastUniform (fixedVertical X fills r))

abbrev selected (r : (denominators X).Obj) :=
  (includeFixed ends (previous X r)).obj (fixedFactor X fills r).apex

private def withMiddle {U V : JointSpan ends} (map : Arrow U.span.middle V.span.middle)
    (side : ∀ i, map.value.value.thenMap (V.span.leg i).value.value =
      (U.span.leg i).value.value.thenMap ((ends i).change map.old).value) :
    spans.Hom U V where
  middle := map
  signed i := Arrow.ext
    ((congrArg (P.models.thenDo map.old) (V.span.overId i)).trans
      ((P.models.then_id _).trans ((P.models.id_then _).symm.trans
        (congrArg (fun old => P.models.thenDo old map.old) (U.span.overId i).symm))))
    (side i)

private def back (r : (denominators X).Obj) : spans.Hom (selected X fills r) r.apex :=
  withMiddle (write (previous X r) (fixedFactor X fills r).left.value) fun side =>
    (congrArg FamilyMap.value ((fixedFactor X fills r).left.commutes side)).trans
      (congrArg (fun m => ((fixedFactor X fills r).apex.span.leg side).value.thenMap m)
        ((ends side).map_id (previous X r)).symm)

private def forward (r : (denominators X).Obj) : spans.Hom (selected X fills r) (receive X fills r) :=
  withMiddle (write (previous X r) (fixedFactor X fills r).right.value) fun side =>
    (congrArg FamilyMap.value ((fixedFactor X fills r).right.commutes side)).trans
      (congrArg (fun m => ((fixedFactor X fills r).apex.span.leg side).value.thenMap m)
        ((ends side).map_id (previous X r)).symm)

private def graph (r : (denominators X).Obj) : spans.Hom r.apex (selected X fills r) :=
  withMiddle (write (previous X r) (fixedFactor X fills r).graph.value) fun side =>
    (congrArg FamilyMap.value ((fixedFactor X fills r).graph.commutes side)).trans
      (congrArg (r.apex.span.leg side).value.value.thenMap ((ends side).map_id (previous X r)).symm)

theorem back_marked (r : (denominators X).Obj) :
    SignatureNativeVaryingSignedSpanCategory.Marked ends (back X fills r) :=
  (write_marked (previous X r) (fixedFactor X fills r).left.value).mpr (fixedFactor X fills r).left_marked

theorem forward_marked (r : (denominators X).Obj) :
    SignatureNativeVaryingSignedSpanCategory.Marked ends (forward X fills r) :=
  (write_marked (previous X r) (fixedFactor X fills r).right.value).mpr (fixedFactor X fills r).right_marked

theorem graph_back (r : (denominators X).Obj) :
    spans.thenDo (graph X fills r) (back X fills r) = spans.id r.apex :=
  Move.ext ends (Arrow.ext (P.models.id_then _)
    (congrArg (fun m => m.value.value) (fixedFactor X fills r).graph_left))

theorem graph_forward (r : (denominators X).Obj) :
    spans.thenDo (graph X fills r) (forward X fills r) = previousArrow X fills r :=
  Move.ext ends (Arrow.ext ((P.models.id_then _).trans (factor_earlier X fills r).symm)
    (congrArg (fun m => m.value.value) (fixedFactor X fills r).graph_right))

section Action

variable {r s : (denominators X).Obj} (move : (denominators X).Hom r s)

private abbrev targetMove := (reindex X fills).map move

private def targetFamily :
    FamilyMap (receive X fills r).span.middle.projection (receive X fills s).span.middle.projection
      (S.change move.val.middle.old) :=
  ⟨(targetMove X fills move).middle.value.value,
    fun point => ((targetMove X fills move).middle.value.over point).trans
      (congrArg (fun k => (S.change k).apply point.1) (reindex_earlier X fills move))⟩

private def fixedAction : SignatureNativeReedySpanFactorAction.Move (fixedVertical X fills r)
    (fixedVertical X fills s) (S.change move.val.middle.old) where
  middle := ⟨move.val.middle.value, targetFamily X fills move,
    congrArg (fun m : spans.Hom r.apex (receive X fills s) => m.middle.value.value)
      ((factorNaturally X fills).natural move)⟩
  endpoints := (endpointPairArrow ends move.val.middle.old).value
  source_reads := joint_map_read s.apex move.val
  target_reads := (joint_map_read (receive X fills s) (targetMove X fills move)).trans
    (congrArg (fun k =>
      (SignatureNativeEndpointSpanReedyReplacement.joint (readSpan ends (receive X fills r).span)).value.thenMap
        (endpointPairArrow ends k).value.value) (reindex_earlier X fills move))

private abbrev action := SignatureNativeReedySpanFactorAction.action (fixedVertical X fills r)
  (fixedVertical X fills s) (fixedAction X fills move)

private theorem action_back :
    (action X fills move).value.thenMap (back X fills s).middle.value.value =
      (back X fills r).middle.value.value.thenMap move.val.middle.value.value :=
  SignatureNativeReedySpanFactorAction.back_reads (fixedVertical X fills r) (fixedVertical X fills s)
    (fixedAction X fills move) (ambientLastUniform (fixedVertical X fills r)) (ambientLastUniform (fixedVertical X fills s))

private def selectedMap : spans.Hom (selected X fills r) (selected X fills s) :=
  withMiddle ⟨move.val.middle.old, action X fills move⟩ fun side => by
    have triangle := congrArg (fun m : Arrow r.apex.span.middle ((ends side).asModel (previous X s)) =>
      m.value.value) (move.val.signed side)
    exact (congrArg (fun m => m.thenMap (s.apex.span.leg side).value.value) (action_back X fills move)).trans
      (congrArg (back X fills r).middle.value.value.thenMap triangle)

end Action

private theorem inputs_comp {r s t : (denominators X).Obj}
    (first : (denominators X).Hom r s) (next : (denominators X).Hom s t) :
    (fixedAction X fills ((denominators X).thenDo first next)).middle.source.value =
      (fixedAction X fills first).middle.source.value.thenMap (fixedAction X fills next).middle.source.value ∧
    (fixedAction X fills ((denominators X).thenDo first next)).middle.target.value =
      (fixedAction X fills first).middle.target.value.thenMap (fixedAction X fills next).middle.target.value :=
  ⟨rfl, congrArg (fun m : spans.Hom (receive X fills r) (receive X fills t) => m.middle.value.value)
    ((reindex X fills).map_comp first next)⟩

private theorem inputs_id (r : (denominators X).Obj) :
    (fixedAction X fills ((denominators X).id r)).middle.source.value = Map.identityMap _ ∧
    (fixedAction X fills ((denominators X).id r)).middle.target.value = Map.identityMap _ :=
  ⟨rfl, congrArg (fun m : spans.Hom (receive X fills r) (receive X fills r) => m.middle.value.value)
    ((reindex X fills).map_id r)⟩

section
attribute [local irreducible] fixedAction fixedVertical

private theorem maps_comp {r s t : (denominators X).Obj}
    (first : (denominators X).Hom r s) (next : (denominators X).Hom s t) :
    (action X fills ((denominators X).thenDo first next)).value =
      (action X fills first).value.thenMap (action X fills next).value :=
  SignatureNativeReedySpanFactorAction.action_comp (fixedVertical X fills r) (fixedVertical X fills s)
    (fixedAction X fills first) (fixedVertical X fills t) (fixedAction X fills next)
    (fixedAction X fills ((denominators X).thenDo first next))
    (inputs_comp X fills first next).1 (inputs_comp X fills first next).2

private theorem maps_id (r : (denominators X).Obj) :
    (action X fills ((denominators X).id r)).value = Map.identityMap _ :=
  SignatureNativeReedySpanFactorAction.action_id (fixedVertical X fills r) (fixedAction X fills _)
    (inputs_id X fills r).1 (inputs_id X fills r).2

end

private theorem span_map_id (r : (denominators X).Obj) :
    selectedMap X fills ((denominators X).id r) = spans.id (selected X fills r) := by
  apply Move.ext ends
  apply Arrow.ext
  · rfl
  · exact maps_id X fills r

private theorem selected_value {r s : (denominators X).Obj} (f : (denominators X).Hom r s) :
    (selectedMap X fills f).middle.value.value = (action X fills f).value := rfl

private theorem thenDo_values {U V W : JointSpan ends} (f : spans.Hom U V) (g : spans.Hom V W) :
    (spans.thenDo f g).middle.value.value = f.middle.value.value.thenMap g.middle.value.value := rfl

private theorem span_map_comp {r s t : (denominators X).Obj}
    (f : (denominators X).Hom r s) (g : (denominators X).Hom s t) :
    selectedMap X fills ((denominators X).thenDo f g) =
      spans.thenDo (selectedMap X fills f) (selectedMap X fills g) := by
  apply Move.ext ends
  apply Arrow.ext
  · rfl
  · have actual :=
      (thenDo_values (selectedMap X fills f) (selectedMap X fills g)).trans
        ((congrArg (fun m => m.thenMap (selectedMap X fills g).middle.value.value) (selected_value X fills f)).trans
          (congrArg (action X fills f).value.thenMap (selected_value X fills g)))
    exact (selected_value X fills ((denominators X).thenDo f g)).trans
      ((maps_comp X fills f g).trans actual.symm)

/-- The actual marked synchronized span replacement is functorial
    on every original coarse denominator refinement. -/
def diagram : Functor (denominators X) (spans (ends := ends)) where
  obj := selected X fills
  map := selectedMap X fills
  map_id := span_map_id X fills
  map_comp := span_map_comp X fills

def backNatural : Transformation (diagram X fills) (oldApex X) where
  component := back X fills
  natural move := Move.ext ends (Arrow.ext
    ((P.models.then_id _).trans (P.models.id_then _).symm) (action_back X fills move))

def forwardNatural : Transformation (diagram X fills) (reindex X fills) where
  component := forward X fills
  natural {r s} move := Move.ext ends (Arrow.ext
    ((P.models.then_id _).trans ((P.models.id_then _).symm.trans
      (congrArg (P.models.thenDo (P.models.id (previous X r))) (reindex_earlier X fills move).symm)))
    (SignatureNativeReedySpanFactorAction.forward_reads (fixedVertical X fills r) (fixedVertical X fills s)
      (fixedAction X fills move) (ambientLastUniform (fixedVertical X fills r)) (ambientLastUniform (fixedVertical X fills s))))

private theorem graph_value {r s : (denominators X).Obj} (move : (denominators X).Hom r s) :
    (graph X fills r).middle.value.value.thenMap (action X fills move).value =
      move.val.middle.value.value.thenMap (graph X fills s).middle.value.value :=
  SignatureNativeReedySpanFactorAction.graph_natural (fixedVertical X fills r) (fixedVertical X fills s)
    (fixedAction X fills move) (ambientLastUniform (fixedVertical X fills r))
    (ambientLastUniform (fixedVertical X fills s))

def graphNatural : Transformation (oldApex X) (diagram X fills) where
  component := graph X fills
  natural {r s} move := by
    apply Move.ext ends
    apply Arrow.ext
    · exact (P.models.then_id _).trans (P.models.id_then _).symm
    · change move.val.middle.value.value.thenMap (graph X fills s).middle.value.value =
        (graph X fills r).middle.value.value.thenMap (action X fills move).value
      exact (graph_value X fills move).symm

theorem back_earlier (r : (denominators X).Obj) :
    ((backNatural X fills).component r).middle.old = P.models.id r.apex.span.middle.old := rfl

theorem forward_earlier (r : (denominators X).Obj) :
    ((forwardNatural X fills).component r).middle.old = P.models.id r.apex.span.middle.old := rfl

open GuardedCarrierReflection.LocalizedEquivalence (compose)

private abbrev originalMarks := SignatureNativeMarkedTransportRowLifts.spanMarks ends
private abbrev coarseMarks := SignatureNativeVaryingMarkedTransportRows.spanMarks ends

/-- Replace each coarse marked span denominator by an original
    marked one, naturally in the entire original denominator. -/
def replacement : Replacement originalMarks coarseMarks X where
  selected := diagram X fills
  back := backNatural X fills
  graph := graphNatural X fills
  to := compose (forwardNatural X fills) (toTarget X fills)
  back_marked := back_marked X fills
  to_marked r := originalMarks.compose (forward_marked X fills r) (toTarget_marked X fills r)
  section_back := graph_back X fills
  section_to r := (spans.assoc _ _ _).symm.trans
    ((congrArg (fun m => spans.thenDo m ((toTarget X fills).component r)) (graph_forward X fills r)).trans
      (factor_projects X fills r))

variable (Y : JointSpan ends)

private theorem widen {U V : JointSpan ends} (f : spans.Hom U V) (mark : originalMarks.weak f) :
    coarseMarks.weak f :=
  mark.1

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The original span roofs and the coarse span roofs have equivalent
    realized nerves via the actual inclusion of denominators. -/
def realizedInverse : RoofLocalization.Inverse
    (nativeRealization.nerveFunctor.map (SignatureMarkedRoofReplacement.includeOriginal (W := originalMarks (ends := ends)) (V := coarseMarks (ends := ends)) (X := X) Y (widen (ends := ends)))) :=
  by
    have read := @SignatureMarkedRoofReplacement.realizedInverse
      (spans (ends := ends)) (originalMarks (ends := ends)) (coarseMarks (ends := ends)) X Y
      (replacement X fills) (widen (ends := ends)) _ nativeRealization
    exact read

end
end NatCubical.Glue.Sections.SignatureNativeCoarseSpanRoofReplacement
