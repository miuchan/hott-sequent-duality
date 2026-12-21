import CubicalSignatureNativeCoarseSpanArrowLifts
import CubicalSignatureNativeReedySpanFactorAction

namespace NatCubical.Glue.Sections.SignatureNativeCoarseSpanArrowReplacement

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
open SignatureNativeCoarseSpanArrowLifts
  (arrows source target reindex toTarget toTarget_jointMarked vertical vertical_earlier vertical_projects reindex_earlier)
open SignatureNativeJointSpanMatching (JointMarked markedOfEarlierIso composeMarked)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills)
open SignatureNativeVaryingSignedSpanCategory (Move)
open SignatureNativeVaryingMarkedTransportRows
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open SignatureCocycleNerveInitiality (constant)
open SignatureSimplicialFibrantReduction (nativeRealization)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S) (fills : RelativeEndpointFills ends)

private abbrev spans := SignatureNativeVaryingReedySpans.category ends
private abbrev previous (r : (arrows ends).Obj) := r.source.span.middle.old
private abbrev receive (r : (arrows ends).Obj) := (reindex ends fills).obj r
private abbrev previousArrow (r : (arrows ends).Obj) := (vertical ends fills).component r
private abbrev endAt (x : P.models.Obj) := fun side => (ends side).family x

private def fixed (Z : JointSpan ends) : ReedySpan (endAt ends Z.span.middle.old) :=
  ⟨readSpan ends Z.span, Z.kan⟩

private abbrev C (r : (arrows ends).Obj) := SignatureNativeEndpointSpanReedyFunctor.category (endAt ends (previous ends r))

private def fixedVertical (r : (arrows ends).Obj) :
    (C ends r).Hom (fixed ends r.source) (fixed ends (receive ends fills r)) where
  value := read (previous ends r) (previousArrow ends fills r).middle (vertical_earlier ends fills r)
  commutes side := FamilyMap.equal_of_value_eq fun point =>
    (congrArg (fun m => m.value.value.apply point) ((previousArrow ends fills r).signed side)).trans
      (congrArg (fun m => m.apply ((r.source.span.leg side).value.value.apply point))
        ((congrArg (fun k => ((ends side).change k).value) (vertical_earlier ends fills r)).trans
          ((ends side).map_id (previous ends r))))

private abbrev fixedFactor (r : (arrows ends).Obj) :=
  markedFactor (fixedVertical ends fills r) (ambientLastUniform (fixedVertical ends fills r))

abbrev selected (r : (arrows ends).Obj) :=
  (includeFixed ends (previous ends r)).obj (fixedFactor ends fills r).apex

private def withMiddle {U V : JointSpan ends} (map : Arrow U.span.middle V.span.middle)
    (side : ∀ i, map.value.value.thenMap (V.span.leg i).value.value =
      (U.span.leg i).value.value.thenMap ((ends i).change map.old).value) :
    (spans ends).Hom U V where
  middle := map
  signed i := Arrow.ext
    ((congrArg (P.models.thenDo map.old) (V.span.overId i)).trans
      ((P.models.then_id _).trans ((P.models.id_then _).symm.trans
        (congrArg (fun old => P.models.thenDo old map.old) (U.span.overId i).symm))))
    (side i)

private def back (r : (arrows ends).Obj) : (spans ends).Hom (selected ends fills r) r.source :=
  withMiddle ends (write (previous ends r) (fixedFactor ends fills r).left.value) fun side =>
    (congrArg FamilyMap.value ((fixedFactor ends fills r).left.commutes side)).trans
      (congrArg (fun m => ((fixedFactor ends fills r).apex.span.leg side).value.thenMap m)
        ((ends side).map_id (previous ends r)).symm)

private def forward (r : (arrows ends).Obj) : (spans ends).Hom (selected ends fills r) (receive ends fills r) :=
  withMiddle ends (write (previous ends r) (fixedFactor ends fills r).right.value) fun side =>
    (congrArg FamilyMap.value ((fixedFactor ends fills r).right.commutes side)).trans
      (congrArg (fun m => ((fixedFactor ends fills r).apex.span.leg side).value.thenMap m)
        ((ends side).map_id (previous ends r)).symm)

private def graph (r : (arrows ends).Obj) : (spans ends).Hom r.source (selected ends fills r) :=
  withMiddle ends (write (previous ends r) (fixedFactor ends fills r).graph.value) fun side =>
    (congrArg FamilyMap.value ((fixedFactor ends fills r).graph.commutes side)).trans
      (congrArg (r.source.span.leg side).value.value.thenMap ((ends side).map_id (previous ends r)).symm)

theorem back_marked (r : (arrows ends).Obj) :
    SignatureNativeVaryingSignedSpanCategory.Marked ends (back ends fills r) :=
  (write_marked (previous ends r) (fixedFactor ends fills r).left.value).mpr (fixedFactor ends fills r).left_marked

theorem forward_marked (r : (arrows ends).Obj) :
    SignatureNativeVaryingSignedSpanCategory.Marked ends (forward ends fills r) :=
  (write_marked (previous ends r) (fixedFactor ends fills r).right.value).mpr (fixedFactor ends fills r).right_marked

theorem graph_back (r : (arrows ends).Obj) :
    (spans ends).thenDo (graph ends fills r) (back ends fills r) = (spans ends).id r.source :=
  Move.ext ends (Arrow.ext (P.models.id_then _)
    (congrArg (fun m => m.value.value) (fixedFactor ends fills r).graph_left))

theorem graph_forward (r : (arrows ends).Obj) :
    (spans ends).thenDo (graph ends fills r) (forward ends fills r) = previousArrow ends fills r :=
  Move.ext ends (Arrow.ext ((P.models.id_then _).trans (vertical_earlier ends fills r).symm)
    (congrArg (fun m => m.value.value) (fixedFactor ends fills r).graph_right))

section Action

variable {r s : (arrows ends).Obj} (move : (arrows ends).Hom r s)

private abbrev targetMove := (reindex ends fills).map move

private def targetFamily :
    FamilyMap (receive ends fills r).span.middle.projection (receive ends fills s).span.middle.projection
      (S.change move.source.middle.old) :=
  ⟨(targetMove ends fills move).middle.value.value,
    fun point => ((targetMove ends fills move).middle.value.over point).trans
      (congrArg (fun k => (S.change k).apply point.1) (reindex_earlier ends fills move))⟩

private def fixedAction : SignatureNativeReedySpanFactorAction.Move (fixedVertical ends fills r)
    (fixedVertical ends fills s) (S.change move.source.middle.old) where
  middle := ⟨move.source.middle.value, targetFamily ends fills move,
    congrArg (fun m : (spans ends).Hom r.source (receive ends fills s) => m.middle.value.value)
      ((vertical ends fills).natural move)⟩
  endpoints := (endpointPairArrow ends move.source.middle.old).value
  source_reads := joint_map_read s.source move.source
  target_reads := (joint_map_read (receive ends fills s) (targetMove ends fills move)).trans
    (congrArg (fun k =>
      (SignatureNativeEndpointSpanReedyReplacement.joint (readSpan ends (receive ends fills r).span)).value.thenMap
        (endpointPairArrow ends k).value.value) (reindex_earlier ends fills move))

private abbrev action := SignatureNativeReedySpanFactorAction.action (fixedVertical ends fills r)
  (fixedVertical ends fills s) (fixedAction ends fills move)

private theorem action_back :
    (action ends fills move).value.thenMap (back ends fills s).middle.value.value =
      (back ends fills r).middle.value.value.thenMap move.source.middle.value.value :=
  SignatureNativeReedySpanFactorAction.back_reads (fixedVertical ends fills r) (fixedVertical ends fills s)
    (fixedAction ends fills move) (ambientLastUniform (fixedVertical ends fills r)) (ambientLastUniform (fixedVertical ends fills s))

private def selectedMap : (spans ends).Hom (selected ends fills r) (selected ends fills s) :=
  withMiddle ends ⟨move.source.middle.old, action ends fills move⟩ fun side => by
    have triangle := congrArg (fun m : Arrow r.source.span.middle ((ends side).asModel (previous ends s)) =>
      m.value.value) (move.source.signed side)
    exact (congrArg (fun m => m.thenMap (s.source.span.leg side).value.value) (action_back ends fills move)).trans
      (congrArg (back ends fills r).middle.value.value.thenMap triangle)

end Action

private theorem inputs_comp {r s t : (arrows ends).Obj}
    (first : (arrows ends).Hom r s) (next : (arrows ends).Hom s t) :
    (fixedAction ends fills ((arrows ends).thenDo first next)).middle.source.value =
      (fixedAction ends fills first).middle.source.value.thenMap (fixedAction ends fills next).middle.source.value ∧
    (fixedAction ends fills ((arrows ends).thenDo first next)).middle.target.value =
      (fixedAction ends fills first).middle.target.value.thenMap (fixedAction ends fills next).middle.target.value :=
  ⟨rfl, congrArg (fun m : (spans ends).Hom (receive ends fills r) (receive ends fills t) => m.middle.value.value)
    ((reindex ends fills).map_comp first next)⟩

private theorem inputs_id (r : (arrows ends).Obj) :
    (fixedAction ends fills ((arrows ends).id r)).middle.source.value = Map.identityMap _ ∧
    (fixedAction ends fills ((arrows ends).id r)).middle.target.value = Map.identityMap _ :=
  ⟨rfl, congrArg (fun m : (spans ends).Hom (receive ends fills r) (receive ends fills r) => m.middle.value.value)
    ((reindex ends fills).map_id r)⟩

section
attribute [local irreducible] fixedAction fixedVertical

private theorem maps_comp {r s t : (arrows ends).Obj}
    (first : (arrows ends).Hom r s) (next : (arrows ends).Hom s t) :
    (action ends fills ((arrows ends).thenDo first next)).value =
      (action ends fills first).value.thenMap (action ends fills next).value :=
  SignatureNativeReedySpanFactorAction.action_comp (fixedVertical ends fills r) (fixedVertical ends fills s)
    (fixedAction ends fills first) (fixedVertical ends fills t) (fixedAction ends fills next)
    (fixedAction ends fills ((arrows ends).thenDo first next))
    (inputs_comp ends fills first next).1 (inputs_comp ends fills first next).2

private theorem maps_id (r : (arrows ends).Obj) :
    (action ends fills ((arrows ends).id r)).value = Map.identityMap _ :=
  SignatureNativeReedySpanFactorAction.action_id (fixedVertical ends fills r) (fixedAction ends fills _)
    (inputs_id ends fills r).1 (inputs_id ends fills r).2

end

private theorem span_map_id (r : (arrows ends).Obj) :
    selectedMap ends fills ((arrows ends).id r) = (spans ends).id (selected ends fills r) := by
  apply Move.ext ends
  apply Arrow.ext
  · rfl
  · exact maps_id ends fills r

private theorem selected_value {r s : (arrows ends).Obj} (f : (arrows ends).Hom r s) :
    (selectedMap ends fills f).middle.value.value = (action ends fills f).value := rfl

private theorem thenDo_values {U V W : JointSpan ends} (f : (spans ends).Hom U V) (g : (spans ends).Hom V W) :
    ((spans ends).thenDo f g).middle.value.value = f.middle.value.value.thenMap g.middle.value.value := rfl

private theorem span_map_comp {r s t : (arrows ends).Obj}
    (f : (arrows ends).Hom r s) (g : (arrows ends).Hom s t) :
    selectedMap ends fills ((arrows ends).thenDo f g) =
      (spans ends).thenDo (selectedMap ends fills f) (selectedMap ends fills g) := by
  apply Move.ext ends
  apply Arrow.ext
  · rfl
  · have actual :=
      (thenDo_values ends (selectedMap ends fills f) (selectedMap ends fills g)).trans
        ((congrArg (fun m => m.thenMap (selectedMap ends fills g).middle.value.value) (selected_value ends fills f)).trans
          (congrArg (action ends fills f).value.thenMap (selected_value ends fills g)))
    exact (selected_value ends fills ((arrows ends).thenDo f g)).trans
      ((maps_comp ends fills f g).trans actual.symm)

/-- The actual marked synchronized span replacement is functorial
    on every original coarse denominator refinement. -/
def diagram : Functor (arrows ends) (spans ends) where
  obj := selected ends fills
  map := selectedMap ends fills
  map_id := span_map_id ends fills
  map_comp := span_map_comp ends fills

def backNatural : Transformation (diagram ends fills) (source ends) where
  component := back ends fills
  natural move := Move.ext ends (Arrow.ext
    ((P.models.then_id _).trans (P.models.id_then _).symm) (action_back ends fills move))

def forwardNatural : Transformation (diagram ends fills) (reindex ends fills) where
  component := forward ends fills
  natural {r s} move := Move.ext ends (Arrow.ext
    ((P.models.then_id _).trans ((P.models.id_then _).symm.trans
      (congrArg (P.models.thenDo (P.models.id (previous ends r))) (reindex_earlier ends fills move).symm)))
    (SignatureNativeReedySpanFactorAction.forward_reads (fixedVertical ends fills r) (fixedVertical ends fills s)
      (fixedAction ends fills move) (ambientLastUniform (fixedVertical ends fills r)) (ambientLastUniform (fixedVertical ends fills s))))

private theorem graph_value {r s : (arrows ends).Obj} (move : (arrows ends).Hom r s) :
    (graph ends fills r).middle.value.value.thenMap (action ends fills move).value =
      move.source.middle.value.value.thenMap (graph ends fills s).middle.value.value :=
  SignatureNativeReedySpanFactorAction.graph_natural (fixedVertical ends fills r) (fixedVertical ends fills s)
    (fixedAction ends fills move) (ambientLastUniform (fixedVertical ends fills r))
    (ambientLastUniform (fixedVertical ends fills s))

def graphNatural : Transformation (source ends) (diagram ends fills) where
  component := graph ends fills
  natural {r s} move := by
    apply Move.ext ends
    apply Arrow.ext
    · exact (P.models.then_id _).trans (P.models.id_then _).symm
    · change move.source.middle.value.value.thenMap (graph ends fills s).middle.value.value =
        (graph ends fills r).middle.value.value.thenMap (action ends fills move).value
      exact (graph_value ends fills move).symm

theorem back_earlier (r : (arrows ends).Obj) :
    ((backNatural ends fills).component r).middle.old = P.models.id r.source.span.middle.old := rfl

theorem forward_earlier (r : (arrows ends).Obj) :
    ((forwardNatural ends fills).component r).middle.old = P.models.id r.source.span.middle.old := rfl

open GuardedCarrierReflection.LocalizedEquivalence (compose)

/-- The full replacement into the original moving target. -/
def toNatural : Transformation (diagram ends fills) (target ends) :=
  compose (forwardNatural ends fills) (toTarget ends fills)

theorem graph_to (f : (arrows ends).Obj) :
    (spans ends).thenDo ((graphNatural ends fills).component f) ((toNatural ends fills).component f) = f.value :=
  ((spans ends).assoc _ _ _).symm.trans
    ((congrArg (fun m => (spans ends).thenDo m ((toTarget ends fills).component f)) (graph_forward ends fills f)).trans
      (vertical_projects ends fills f))

private def earlierIdentity (x : P.models.Obj) :
    RoofLocalization.Inverse (E := P.models) (P.models.id x) :=
  ⟨_, P.models.id_then _, P.models.id_then _⟩

theorem back_jointMarked (f : (arrows ends).Obj) :
    JointMarked ((backNatural ends fills).component f) :=
  markedOfEarlierIso _ ((back_earlier ends fills f).symm ▸ earlierIdentity f.source.span.middle.old)
    (back_marked ends fills f)

theorem to_jointMarked (f : (arrows ends).Obj) :
    JointMarked ((toNatural ends fills).component f) :=
  composeMarked _ _
    (markedOfEarlierIso _ ((forward_earlier ends fills f).symm ▸ earlierIdentity f.source.span.middle.old)
      (forward_marked ends fills f)) (toTarget_jointMarked ends fills f)

section Reversal

open SyntacticCwF.Hammock.Reversals

private abbrev coarse := SignatureNativeVaryingMarkedTransportRows.spanMarks ends

theorem diagram_coarse {first next : (arrows ends).Obj} (square : (arrows ends).Hom first next) :
    (coarse (ends := ends)).weak ((diagram ends fills).map square) :=
  square.sourceWeak

theorem graph_coarse (f : (arrows ends).Obj) :
    (coarse (ends := ends)).weak ((graphNatural ends fills).component f) :=
  P.identityMarked f.source.span.middle.old

/-- A coarse backward arrow has an actual reversal with both
    projections jointly marked. Here the extra property records
    the mark on the return projection. -/
def reversal (f : (arrows ends).Obj) :
    Reversal (fun {_ _} arrow => JointMarked arrow) (fun {_ _ _} _ exit => JointMarked exit) f :=
  ⟨(diagram ends fills).obj f, (toNatural ends fills).component f, to_jointMarked ends fills f,
    (backNatural ends fills).component f, back_jointMarked ends fills f,
    (graphNatural ends fills).component f, graph_coarse ends fills f,
    graph_to ends fills f, graph_back ends fills f⟩

/-- These reversals are natural along every original coarse square,
    reading both exterior changes exactly. -/
def reversalDiagram :
    RoofLocalization.Functor (arrows ends) (SyntacticCwF.Hammock.Reversals.category (coarse (ends := ends))
      (fun {_ _} arrow => JointMarked arrow) (fun {_ _ _} _ exit => JointMarked exit)) where
  obj f := ⟨f, reversal ends fills f⟩
  map square := ⟨square, (diagram ends fills).map square, (toNatural ends fills).natural square,
    (backNatural ends fills).natural square, (graphNatural ends fills).natural square |>.symm⟩
  map_id f := SyntacticCwF.Hammock.Reversals.Move.ext rfl ((diagram ends fills).map_id f)
  map_comp first next := SyntacticCwF.Hammock.Reversals.Move.ext rfl ((diagram ends fills).map_comp first next)

end Reversal

end
end NatCubical.Glue.Sections.SignatureNativeCoarseSpanArrowReplacement
