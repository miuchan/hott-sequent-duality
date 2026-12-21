import CubicalSignatureNativeTransportPathTranspose
import CubicalSignatureTransportCommaContraction
import CubicalSignatureNativeSpanToLineCrossing

namespace NatCubical.Glue.Sections.SignatureNativeTransportComma

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model)
open SignatureNativeFixedCodeLineTransport (SpanMove Line category)
open SignatureNativeReedyEndpointSpans (transport)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan)
open SignatureNativeReedySpanGlueComparison (realizeLine unit)
open SignatureNativeSpanToLineEvaluation (toLine toLine_natural)
open SignatureNativeSpanToLineCrossing (fromCrossing fromHalf crossing_eq half_eq constant_eq crossing_target half_target)
open SignatureNativeTransportPathTranspose (transpose transpose_target transpose_end)
open SignatureNativeSignedPathFunctor (paths lowerTransformation upperTransformation)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open SignatureCocycleNerveInitiality (Contraction)
open SignatureTransportCommaContraction (RouteLift CenterChoice TwoPaths)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A} (S : ReedySpan ends)

private abbrev F := transport ends

private def chosen : CenterChoice (F (ends := ends)) S where
  center := ⟨realizeLine S, unit S⟩
  choose X := toLine X.route
  natural move := (toLine_natural _ move.val).symm.trans
    (congrArg (fun route => toLine route) move.property)

private def first : RouteLift (F (ends := ends)) S (paths ends) where
  route X := transpose (fromCrossing X.route).reverse
  natural {X Y} move := by
    apply transpose_target
    intro d point
    let targetMove := ((F (ends := ends)).map move.val).value.value
    have named := (crossing_target X.route move.val point).trans
      (congrArg (fun route => (fromCrossing route).line point) move.property)
    exact (targetMove.natural ((fromCrossing X.route).line point) (reverseLineSub d)).symm.trans
      (congrArg (fun value => ((F (ends := ends)).obj Y.model).span.apex.family.total.restrict value (reverseLineSub d)) named)

private def next : RouteLift (F (ends := ends)) S (paths ends) where
  route X := transpose (fromHalf X.route)
  natural {X _} move :=
    transpose_target _ move.val _ (fun point => (half_target X.route move.val point).trans
      (congrArg (fun route => (fromHalf route).line point) move.property))

private theorem route_eq {X : Line ends} {first next : (SignatureNativeEndpointSpanReedyFunctor.category ends).Hom
    S ((F (ends := ends)).obj X)} (same : first.value.value = next.value.value) : first = next :=
  SpanMove.ext ends (FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) same)

private def twoPaths : TwoPaths (chosen S) (paths ends) (lowerTransformation ends) (upperTransformation ends) where
  first := first S
  next := next S
  start X := route_eq S ((transpose_end (fromCrossing X.route).reverse false).trans
    ((Map.equal_of_apply_eq fun point => (fromCrossing X.route).reverse_end point false).trans (crossing_eq X.route)))
  together X := route_eq S ((transpose_end (fromHalf X.route) false).trans
    ((half_eq X.route).trans (((transpose_end (fromCrossing X.route).reverse true).trans
      (Map.equal_of_apply_eq fun point => (fromCrossing X.route).reverse_end point true)).symm)))
  finish X := route_eq S ((transpose_end (fromHalf X.route) true).trans (constant_eq X.route))

/-- The original comma over a jointly fibrant span contracts by five
    strict natural transformations. Its arrows and all ordinal
    simplices are those of the actual transport functor. -/
def contraction : Contraction (SignatureTransportCommaContraction.Comma (F (ends := ends)) S) :=
  (twoPaths S).contraction

end
end NatCubical.Glue.Sections.SignatureNativeTransportComma
