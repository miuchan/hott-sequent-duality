import CubicalSignatureNativeSpanToLineEvaluation
import CubicalSignatureNativeMarkedSpanCrossingDeformation
import CubicalSignatureNativeReedySpanVerticalPaths
import CubicalSignatureNativeReedySpanGlueComparison

namespace NatCubical.Glue.Sections.SignatureNativeSpanToLineCrossing

open BoundSides (CubeSub)
open SquareAxes (closeJ dropBoth dropBoth_swap swapFresh swap_close swap_close_lift swap_lift_lift)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow)
open SignatureNativeFixedCodeLineTransport (EndpointSpan SpanMove Line Move spans transportSpan transportMove include_trajectory)
open SignatureNativeCodeLineTransportSpans (clock)
open SignatureNativeLinePathSpans (trajectory name trajectory_name)
open SignatureNativeEndpointSpanReedyReplacement (endpointPair endpointProjection endpointPair_ext joint joint_coordinate)
open SignatureNativeSpanToLineEvaluation (sample sample_over sample_natural sample_signed sample_target toLine transport_toLine_trajectory)
open SignatureNativePathInputRule (evaluateCube evaluateCube_generic newestClock)
open SignatureNativeMarkedSpanCrossingDeformation
  (crossingSquare halfSquare crossingSquare_lower crossingSquare_upper halfSquare_lower halfSquare_upper
    crossingSquare_signed halfSquare_signed constant)
open SignatureNativeMarkedSpanGlueRealization (comparison compareApex)
open RelativeMapHomotopy (CoherenceSquare endPosition)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection.Localization (includeMaps)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A} {S : EndpointSpan ends} {Y : Line ends}
  (f : SpanMove ends S (transportSpan ends Y))

private abbrev W := S.apex.family.total
private abbrev T := transportSpan ends Y
private abbrev path := trajectory (clock A) Y.whole
private abbrev Over := S.apex.family.projection

private theorem clock_lift {d e : Nat} (sub : CubeSub d e) :
    (representable 1).restrict (newestClock d) sub.lift = newestClock e := rfl

private theorem clock_close (d : Nat) (side : Bool) :
    (representable 1).restrict (newestClock d) (CubeSub.close side) = endPosition side := by
  cases side <;> rfl

theorem constant_sample {d : Nat} (point : (W (S := S)).At d) :
    sample f ((W (S := S)).restrict point CubeSub.weaken) (newestClock d) = path.apply (f.value.value.apply point) := by
  have whole := (congrArg (fun apex : (T (ends := ends) (Y := Y)).apex.family.total.At (d+1) => path.apply apex)
    (f.value.value.natural point CubeSub.weaken)).symm.trans ((path (Y := Y)).natural (f.value.value.apply point) CubeSub.weaken).symm
  exact (congrArg (fun line => evaluateCube Y.whole.family.total line (newestClock d)) whole).trans
    (evaluateCube_generic Y.whole.family.total _)

section Square

variable (square : CoherenceSquare (Over (S := S)) (Over (S := S)))

private def rotated {d : Nat} (point : (W (S := S)).At d) := (W (S := S)).restrict (square.square point) (swapFresh d)

private theorem rotated_natural {d e : Nat} (point : (W (S := S)).At d) (sub : CubeSub d e) :
    (W (S := S)).restrict (rotated square point) sub.lift.lift = rotated square ((W (S := S)).restrict point sub) := by
  unfold rotated
  rw [(W (S := S)).compose, swap_lift_lift, ← (W (S := S)).compose, square.natural]

private theorem rotated_over {d : Nat} (point : (W (S := S)).At d) :
    (rotated square point).1 = A.restrict (A.restrict point.1 CubeSub.weaken) CubeSub.weaken := by
  change (Over (S := S)).apply ((W (S := S)).restrict (square.square point) (swapFresh d)) = _
  rw [← (Over (S := S)).natural, square.over, A.compose, dropBoth_swap]
  exact (A.compose point.1 CubeSub.weaken CubeSub.weaken).symm

private def readSquare {d : Nat} (point : (W (S := S)).At d) : Y.whole.family.total.At ((d+1)+1) :=
  sample f (rotated square point) (newestClock (d+1))

private theorem readSquare_natural {d e : Nat} (point : (W (S := S)).At d) (sub : CubeSub d e) :
    Y.whole.family.total.restrict (readSquare f square point) sub.lift.lift =
      readSquare f square ((W (S := S)).restrict point sub) :=
  (sample_natural f (rotated square point) (newestClock (d+1)) sub.lift.lift).trans
    (by rw [rotated_natural square point sub, clock_lift sub.lift]; rfl)

private theorem readSquare_over {d : Nat} (point : (W (S := S)).At d) :
    (readSquare f square point).1 = (clock A).line (A.restrict point.1 CubeSub.weaken) :=
  (sample_over f (rotated square point) (newestClock (d+1))).trans
    (Prod.ext (rotated_over square point) rfl)

private def named {d : Nat} (point : (W (S := S)).At d) : (T (ends := ends) (Y := Y)).apex.family.total.At (d+1) :=
  name (clock A) Y.whole (A.restrict point.1 CubeSub.weaken) (readSquare f square point) (readSquare_over f square point)

private theorem named_reads {d : Nat} (point : (W (S := S)).At d) :
    path.apply (named f square point) = readSquare f square point :=
  trajectory_name (clock A) Y.whole _ _ _

private theorem named_natural {d e : Nat} (point : (W (S := S)).At d) (sub : CubeSub d e) :
    (T (ends := ends) (Y := Y)).apex.family.total.restrict (named f square point) sub.lift =
      named f square ((W (S := S)).restrict point sub) := by
  apply SignatureNativeLinePathSpans.ext (clock A) Y.whole
  · exact restrict_weaken_lift A point.1 sub
  · exact ((path (Y := Y)).natural (named f square point) sub.lift).symm.trans
      ((congrArg (Y.whole.family.total.restrict · sub.lift.lift) (named_reads f square point)).trans
        ((readSquare_natural f square point sub).trans (named_reads f square _).symm))

private theorem rotated_lineEnd {d : Nat} (point : (W (S := S)).At d) (side : Bool) :
    (W (S := S)).restrict (rotated square point) (CubeSub.close side) =
       (W (S := S)).restrict (square.square point) (closeJ d side) := by
  unfold rotated
  rw [(W (S := S)).compose, swap_close]

private theorem rotated_motionEnd {d : Nat} (point : (W (S := S)).At d) (side : Bool) :
    (W (S := S)).restrict (rotated square point) (CubeSub.close side).lift = (square.atEnd side).line point := by
  unfold rotated
  rw [(W (S := S)).compose, swap_close_lift]
  rfl

abbrev KeepsLegs : Prop := ∀ {d} (side : Bool) (point : (W (S := S)).At d),
  (S.leg side).value.apply ((W (S := S)).restrict (square.square point) (closeJ d side)) =
    (ends side).family.total.restrict ((S.leg side).value.apply point) CubeSub.weaken

private theorem named_signed (keeps : KeepsLegs square) {d : Nat} (side : Bool) (point : (W (S := S)).At d) :
    ((T (ends := ends) (Y := Y)).leg side).value.apply (named f square point) =
      (ends side).family.total.restrict ((S.leg side).value.apply point) CubeSub.weaken := by
  apply Y.include_injective side
  refine (include_trajectory ends Y side (named f square point)).trans ?_
  rw [named_reads]
  refine (sample_natural f (rotated square point) (newestClock (d+1)) (CubeSub.close side)).trans ?_
  rw [clock_close, rotated_lineEnd, sample_signed, keeps side point]

/-- A whole square in the original span, with fixed leg images along
    the two line sides, induces a homotopy over the simultaneous endpoints. -/
def homotopy (keeps : KeepsLegs square) :
    RelativeMapHomotopy (joint S).value (joint (T (ends := ends) (Y := Y))).value where
  line := named f square
  natural := named_natural f square
  lineAt point := by
    have reads (side : Bool) :
        (endpointProjection side).value.apply ((joint (T (ends := ends) (Y := Y))).value.apply (named f square point)) =
          (endpointProjection side).value.apply ((endpointPair ends).family.total.restrict ((joint S).value.apply point) CubeSub.weaken) :=
      calc
        _ = ((T (ends := ends) (Y := Y)).leg side).value.apply (named f square point) :=
          congrArg (fun map : Arrow _ (ends side) => map.value.apply (named f square point)) (joint_coordinate _ side)
        _ = (ends side).family.total.restrict ((S.leg side).value.apply point) CubeSub.weaken :=
          named_signed f square keeps side point
        _ = (ends side).family.total.restrict
              ((endpointProjection (ends := ends) side).value.apply ((joint S).value.apply point)) CubeSub.weaken :=
          congrArg ((ends side).family.total.restrict · CubeSub.weaken)
            (congrArg (fun map : Arrow S.apex (ends side) => map.value.apply point) (joint_coordinate S side)).symm
        _ = _ := (endpointProjection (ends := ends) side).value.natural ((joint S).value.apply point) CubeSub.weaken
    exact endpointPair_ext (reads false) (reads true)

theorem homotopy_end_reads (keeps : KeepsLegs square) (side : Bool) {d : Nat} (point : (W (S := S)).At d) :
    path.apply (((homotopy f square keeps).atEnd side).value.apply point) =
      sample f ((square.atEnd side).line point) (newestClock d) := by
  refine ((path (Y := Y)).natural (named f square point) (CubeSub.close side)).symm.trans ?_
  rw [named_reads]
  exact (sample_natural f (rotated square point) (newestClock (d+1)) (CubeSub.close side).lift).trans
    (by rw [rotated_motionEnd square point side, clock_lift (CubeSub.close side)])

/-- The full induced homotopy commutes with every receiving line map.
    The equality concerns the whole extra-clock cube before evaluation
    at either end. -/
theorem homotopy_target (keeps : KeepsLegs square) {Z : Line ends} (move : Move ends Y Z)
    {d : Nat} (point : (W (S := S)).At d) :
    (transportMove ends move).value.value.apply ((homotopy f square keeps).line point) =
      (homotopy ((spans ends).thenDo f (transportMove ends move)) square keeps).line point := by
  apply SignatureNativeLinePathSpans.ext (clock A) Z.whole
  · rfl
  let old := named f square point
  let next := ((spans ends).thenDo f (transportMove ends move))
  exact (SignatureNativeLinePathSpans.map_trajectory (clock A) move.whole old).trans
    ((congrArg move.whole.value.apply (named_reads f square point)).trans
      ((sample_target f move (rotated square point) (newestClock (d+1))).symm.trans
        (named_reads next square point).symm))

end Square

section Compare

open SignatureNativeReedyEndpointSpans (marks transport)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan category)
open SignatureNativeReedySpanVerticalPaths (homotopy_equal)

private def asRefinement (move : FamilyMap (joint S).value (joint (T (ends := ends) (Y := Y))).value
    (Map.identityMap (endpointPair ends).family.total)) : SpanMove ends S (T (ends := ends) (Y := Y)) where
  value := ⟨move.value, fun point => ((joint (T (ends := ends) (Y := Y))).over (move.value.apply point)).symm.trans
    ((congrArg (endpointPair ends).family.projection.apply (move.over point)).trans ((joint S).over point))⟩
  commutes side := FamilyMap.equal_of_value_eq fun point =>
    (congrArg (fun map : Arrow _ (ends side) => map.value.apply (move.value.apply point)) (joint_coordinate _ side)).symm.trans
      ((congrArg (endpointProjection (ends := ends) side).value.apply (move.over point)).trans
        (congrArg (fun map : Arrow S.apex (ends side) => map.value.apply point) (joint_coordinate S side)))

private theorem crossingKeeps (S : EndpointSpan ends) : KeepsLegs (crossingSquare S) :=
  fun {_} side point => crossingSquare_signed S side point

private theorem halfKeeps (S : EndpointSpan ends) : KeepsLegs (halfSquare S) :=
  fun {_} side point => halfSquare_signed S side point

abbrev fromCrossing := homotopy f (crossingSquare S) (crossingKeeps S)
abbrev fromHalf := homotopy f (halfSquare S) (halfKeeps S)
abbrev alongHalf := asRefinement (Y := Y) ((fromCrossing f).atEnd false)
abbrev back := (spans ends).thenDo (comparison S) (transportMove ends (toLine f))

private theorem read_eq {left right : SpanMove ends S (T (ends := ends) (Y := Y))}
    (reads : ∀ {d} (point : (W (S := S)).At d), path.apply (left.value.value.apply point) = path.apply (right.value.value.apply point)) :
    left.value.value = right.value.value :=
  Map.equal_of_apply_eq fun point => SignatureNativeLinePathSpans.ext (clock A) Y.whole
    ((left.value.over point).trans (right.value.over point).symm) (reads point)

theorem crossing_eq : ((fromCrossing f).atEnd true).value = (back f).value.value := by
  change (asRefinement (Y := Y) ((fromCrossing f).atEnd true)).value.value = (back f).value.value
  apply read_eq (S := S) (Y := Y)
  intro d point
  exact (homotopy_end_reads f (crossingSquare S) (crossingKeeps S) true point).trans
    ((congrArg (fun motion : RelativeMapHomotopy (Over (S := S)) (Over (S := S)) =>
      sample f (motion.line point) (newestClock d)) (crossingSquare_upper S)).trans
        (transport_toLine_trajectory f point).symm)

theorem half_eq : ((fromHalf f).atEnd false).value = (alongHalf f).value.value := by
  change (asRefinement (Y := Y) ((fromHalf f).atEnd false)).value.value = (alongHalf f).value.value
  apply read_eq (S := S) (Y := Y)
  intro d point
  exact (homotopy_end_reads f (halfSquare S) (halfKeeps S) false point).trans
    ((congrArg (fun motion : RelativeMapHomotopy (Over (S := S)) (Over (S := S)) =>
      sample f (motion.line point) (newestClock d)) ((halfSquare_lower S).trans (crossingSquare_lower S).symm)).trans
        (homotopy_end_reads f (crossingSquare S) (crossingKeeps S) false point).symm)

theorem constant_eq : ((fromHalf f).atEnd true).value = f.value.value := by
  change (asRefinement (Y := Y) ((fromHalf f).atEnd true)).value.value = f.value.value
  apply read_eq (S := S) (Y := Y)
  intro d point
  exact (homotopy_end_reads f (halfSquare S) (halfKeeps S) true point).trans
    ((congrArg (fun motion : RelativeMapHomotopy (Over (S := S)) (Over (S := S)) =>
      sample f (motion.line point) (newestClock d)) (halfSquare_upper S)).trans (constant_sample f point))

theorem crossing_target {Z : Line ends} (move : Move ends Y Z) {d : Nat} (point : (W (S := S)).At d) :
    (transportMove ends move).value.value.apply ((fromCrossing f).line point) =
      (fromCrossing ((spans ends).thenDo f (transportMove ends move))).line point :=
  homotopy_target f (crossingSquare S) (crossingKeeps S) move point

theorem half_target {Z : Line ends} (move : Move ends Y Z) {d : Nat} (point : (W (S := S)).At d) :
    (transportMove ends move).value.value.apply ((fromHalf f).line point) =
      (fromHalf ((spans ends).thenDo f (transportMove ends move))).line point :=
  homotopy_target f (halfSquare S) (halfKeeps S) move point

/-- The apex unit followed by the transport of a realized refinement
    equals that refinement in the original marked Reedy localization. -/
theorem localized_readback (S₀ : ReedySpan ends)
    (f : (category ends).Hom S₀ ((transport ends).obj Y)) :
    let maps := includeMaps (D := category ends) (marks ends)
    maps.map (show (category ends).Hom S₀ ((transport ends).obj Y) from back f) = maps.map f := by
  intro maps
  let mid : (category ends).Hom S₀ ((transport ends).obj Y) := alongHalf f
  let roundtrip : (category ends).Hom S₀ ((transport ends).obj Y) := back f
  exact (homotopy_equal mid roundtrip (fromCrossing f) rfl (crossing_eq f)).symm.trans
    (homotopy_equal mid f (fromHalf f) (half_eq f) (constant_eq f))

end Compare

end
end NatCubical.Glue.Sections.SignatureNativeSpanToLineCrossing
