import CubicalSignatureNativeMarkedTransportRowLifts
import CubicalSignatureMarkedRowFibreReduction

namespace NatCubical.Glue.Sections.SignatureNativeMarkedTransportRowReduction

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativeVaryingReedySpans (transport)
open SignatureNativeMarkedTransportRowLifts
open SignatureMarkedRowCartesianLifts (Lift pullbackMarking rowProjection rowLift)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection.MarkedComma
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFibrantReduction (nativeRealization)

universe u j

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S)
  (J : SortCategory.{j,j})

abbrev lineProjection := rowProjection (earlierLine ends) (earlierMarks (P := P)) J
abbrev spanProjection := rowProjection (earlierSpan ends) (earlierMarks (P := P)) J

private theorem preserveBaseMark {X Y : (lines ends).Obj} (f : (lines ends).Hom X Y)
    (marked : (pullbackMarking (earlierLine ends) (earlierMarks (P := P))).weak f) :
    (pullbackMarking (earlierSpan ends) (earlierMarks (P := P))).weak ((transport ends).map f) :=
  marked

/-- Act on actual horizontal diagrams, with vertical arrows marked
    by their images in the earlier prefix. -/
def onRows :=
  SignatureMarkedDiagramRows.map J (pullbackMarking (earlierLine ends) (earlierMarks (P := P)))
    (pullbackMarking (earlierSpan ends) (earlierMarks (P := P))) (transport ends) (preserveBaseMark ends)

theorem overEarlier :
    (onRows ends J).comp (spanProjection ends J) = lineProjection ends J :=
  Functor.ext_pointwise (fun _ => rfl) (fun _ => HEq.rfl)

variable (fills : RelativeEndpointFills ends)

private def earlierLineLift (base : (SignatureMarkedDiagramRows.category J (earlierMarks (P := P))).Obj)
    (X : (category (lineProjection ends J) base).Obj) : Lift (lineProjection ends J) X.model rfl X.route :=
  rowLift (earlierLine ends) (earlierMarks (P := P)) X.model base X.route
    (chooseLine ends fills base X.model X.route)

private def earlierSpanLift (base : (SignatureMarkedDiagramRows.category J (earlierMarks (P := P))).Obj)
    (X : (category (spanProjection ends J) base).Obj) : Lift (spanProjection ends J) X.model rfl X.route :=
  rowLift (earlierSpan ends) (earlierMarks (P := P)) X.model base X.route
    (chooseSpan ends fills base X.model X.route)

/-- Reduce global realized comparison of the base-saturated native
    classification row to comparison of the strict fibres over every
    actual earlier diagram of the same horizontal shape. The earlier
    arrows of those diagrams remain arbitrary. -/
def realizedRow
    (atFibre : ∀ base, Inverse (nativeRealization.nerveFunctor.map
      (SignatureMarkedRowFibreReduction.onStrictFibre (spanProjection ends J) (onRows ends J) base))) :
    Inverse (nativeRealization.nerveFunctor.map (onRows ends J)) := by
  have source : ∀ base (X : (category ((onRows ends J).comp (spanProjection ends J)) base).Obj),
      Lift ((onRows ends J).comp (spanProjection ends J)) X.model rfl X.route := by
    rw [overEarlier ends J]
    exact earlierLineLift ends J fills
  exact SignatureMarkedRowFibreReduction.realizedComparison nativeRealization (spanProjection ends J)
    (onRows ends J) source (earlierSpanLift ends J fills) atFibre

end
end NatCubical.Glue.Sections.SignatureNativeMarkedTransportRowReduction
