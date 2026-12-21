import CubicalSignatureNativeReedySpanMarkedFactor

namespace NatCubical.Glue.Sections.SignatureNativeReedySpanLocalization

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model)
open SignatureNativeFixedCodeLineTransport (spans EndpointSpan SpanMove)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan category replace forget unitTransformation)
open SignatureNativeEndpointSpanReedyReplacement (unit)
open SignatureNativeReedyEndpointSpans (marks)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open GuardedCarrierReflection.Localization (includeMaps inverts descend transformation)

universe u

noncomputable section

variable {A : Context.{u}} (ends : Bool → Model A)

/-- At the all-span level every strict endpoint refinement must be
    inverted in the corrected Reedy comparison. -/
def allRefinements {S T : EndpointSpan ends} (_ : SpanMove ends S T) : Prop := True

abbrev allLocalized := GuardedCarrierReflection.Localization.category (D := spans ends) (allRefinements ends)
abbrev reedyLocalized := GuardedCarrierReflection.Localization.category (D := category ends) (marks ends)

private abbrev allGraphs := includeMaps (D := spans ends) (allRefinements ends)
private abbrev reedyGraphs := includeMaps (D := category ends) (marks ends)

/-- Replacement carries every refinement into a map already inverted
    by the original Reedy marks. -/
def forward : Functor (allLocalized ends) (reedyLocalized ends) :=
  descend (allRefinements ends) ((replace ends).comp (reedyGraphs ends)) fun map _ =>
    SignatureNativeReedySpanMarkedFactor.refinementInverse ((replace ends).map map)

/-- Forgetting the chosen joint Kan data preserves all refinements. -/
def backward : Functor (reedyLocalized ends) (allLocalized ends) :=
  descend (marks ends) ((forget ends).comp (allGraphs ends)) fun map _ =>
    inverts (D := spans ends) (allRefinements ends) ((forget ends).map map) trivial

def localizedUnit :
    Transformation (RoofNerves.Nerve.identity (allLocalized ends)) ((forward ends).comp (backward ends)) :=
  transformation (C := spans ends) (E := allLocalized ends) (allRefinements ends)
    (F := RoofNerves.Nerve.identity (allLocalized ends)) (G := (forward ends).comp (backward ends))
    (fun (S : EndpointSpan ends) => (allGraphs ends).map (unit S)) fun map =>
    (((allGraphs ends).map_comp _ _).symm.trans
      (congrArg (allGraphs ends).map ((unitTransformation ends).natural map))).trans
      ((allGraphs ends).map_comp _ _)

private def reedyUnit :
    Transformation (RoofNerves.Nerve.identity (reedyLocalized ends)) ((backward ends).comp (forward ends)) :=
  transformation (C := category ends) (E := reedyLocalized ends) (marks ends)
    (F := RoofNerves.Nerve.identity (reedyLocalized ends)) (G := (backward ends).comp (forward ends))
    (fun (S : ReedySpan ends) => (reedyGraphs ends).map (unit S.span)) fun {S T} map =>
    (((reedyGraphs ends).map_comp _ _).symm.trans
      (congrArg (reedyGraphs ends).map ((unitTransformation ends).natural (show SpanMove ends S.span T.span from map)))).trans
      ((reedyGraphs ends).map_comp _ _)

/-- The ordinary corrected categories are equivalent. The source
    inverts every refinement, and the Reedy target only needs its
    original marks. -/
def equivalence : GuardedCarrierReflection.LocalizedEquivalence.Data (allLocalized ends) (reedyLocalized ends) where
  forward := forward ends
  backward := backward ends
  unit := localizedUnit ends
  counit := GuardedCarrierReflection.LocalizedEquivalence.reverse (reedyUnit ends) fun S =>
    SignatureNativeReedySpanMarkedFactor.refinementInverse
      (show (category ends).Hom S ((replace ends).obj S.span) from unit S.span)
  unitInverse S := inverts (D := spans ends) (allRefinements ends) (unit S) trivial
  counitInverse S :=
    let back := SignatureNativeReedySpanMarkedFactor.refinementInverse
      (show (category ends).Hom S ((replace ends).obj S.span) from unit S.span)
    ⟨(reedyGraphs ends).map (unit S.span), back.inv_forward, back.forward_inv⟩

end
end NatCubical.Glue.Sections.SignatureNativeReedySpanLocalization
