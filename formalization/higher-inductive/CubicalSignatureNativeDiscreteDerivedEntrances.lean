import CubicalSignatureNativeDiscreteLineHammocks
import CubicalSignatureNativeFixedDerivedEntrances

namespace NatCubical.Glue.Sections.SignatureNativeDiscreteDerivedEntrances

open SignatureIdentityCompiler (Context)
open SignatureNativeDiscreteTransportComponent (ends)
open SignatureNativeFixedCodeLineTransport (Line Move)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan)
open SignatureNativeReedyEndpointSpans (transport)
open SignatureNativeDiscreteSpanProfiles (Profile profile graph spanUnit spanUnit_marked)
open SignatureNativeDiscreteLineHammocks (profileLine line_profile)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open RoofNerves
open GuardedCarrierReflection
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SyntacticCwF.Hammock
open DerivedRoofEntrance (Entrance)
open SaturatedDerivedAgreement (saturationMap originalEntranceInverse)

universe u
noncomputable section

variable {A : Context.{u}}

private abbrev R := nativeRealization.functor
private abbrev K := SignatureSimplicialKanHomotopyCategory.category
private abbrev lines := SignatureNativeFixedLineHammockEntrance.originalMarks (ends A)
private abbrev spans := SignatureNativeFixedSpanHammockEntrance.originalMarks (ends A)

/-- The actual original coherent span entrance is inverted on
    every pair of fixed discrete Boolean endpoint spans. -/
def spanEntranceInverse (X Y : ReedySpan (ends A)) (d : Entrance (spans (A := A)) X) :
    Inverse (R.map ((d.maps spans X).component Y)) :=
  originalEntranceInverse spans X Y d
    (SignatureNativeFixedSpanHammockEntrance.entranceInverse (ends A) X Y)
    (SignatureNativeDiscreteSpanProfiles.saturationInverse X Y)

private theorem preserves {X Y : Line (ends A)} (f : Move (ends A) X Y) (marked : lines.weak f) :
    spans.weak ((transport (ends A)).map f) :=
  SignatureNativeFixedCodeLineTransportMarks.transportMove_marked f marked

/-- At fixed Boolean endpoints, saturation commutes with actual
    transport on the full reduced hammocks. -/
theorem saturationSquare (X Y : Line (ends A)) :
    (SignatureNativeDiscreteLineHammocks.originalTransport X Y).thenMap
        (saturationMap spans ((transport (ends A)).obj X) ((transport (ends A)).obj Y)) =
      (saturationMap lines X Y).thenMap
        (SignatureNativeFixedLineHammockEntrance.hammockTransport (ends A) X Y) := by
  let T := transport (ends A)
  let SL := SaturatedRoofs.marking (lines (A := A))
  let SR := SaturatedRoofs.marking (spans (A := A))
  have first := mapMappingSpace_comp spans T preserves SR
    (Nerve.identity _) (SaturatedRoofs.includesOriginal spans) X Y
  have next := mapMappingSpace_comp SL
    (Nerve.identity _) (SaturatedRoofs.includesOriginal lines) SR T
    (SaturatedRoofs.preservesSaturation lines spans T preserves) X Y
  exact first.trans next.symm

/-- Both original marking inclusions and original transport invert
    the last side of the saturated comparison square. -/
def saturatedTransportInverse (X Y : Line (ends A)) :
    Inverse (R.map (SignatureNativeFixedLineHammockEntrance.hammockTransport (ends A) X Y)) := by
  have square := (R.map_comp _ _).symm.trans
    ((congrArg R.map (saturationSquare X Y)).trans (R.map_comp _ _))
  exact InvertibleSquare.bottom square (SignatureNativeDiscreteLineHammocks.saturationInverse X Y)
    (SignatureNativeDiscreteSpanProfiles.saturationInverse
      ((transport (ends A)).obj X) ((transport (ends A)).obj Y))
    (SignatureNativeDiscreteLineHammocks.originalTransportInverse X Y)

/-- Every coherent original line entrance at fixed Boolean endpoints
    is inverted on the original completed hammock, on all components. -/
def lineEntranceInverse (X Y : Line (ends A)) (d : Entrance (lines (A := A)) X) :
    Inverse (R.map ((d.maps lines X).component Y)) :=
  originalEntranceInverse lines X Y d
    (SignatureNativeFixedLineHammockEntrance.entranceInverseOfTransport (ends A) X Y
      (saturatedTransportInverse X Y))
    (SignatureNativeDiscreteLineHammocks.saturationInverse X Y)

/-- Every fixed Boolean Reedy span and the transport of its
    canonical signed line have original marked maps to the same graph. -/
def markedGraphRoute (S : ReedySpan (ends A)) :
    let P := profile S.span
    let G := graph P
    { fromSpan : (SignatureNativeEndpointSpanReedyFunctor.category (ends A)).Hom S G // spans.weak fromSpan } ×
    { fromLine : (SignatureNativeEndpointSpanReedyFunctor.category (ends A)).Hom
        ((transport (ends A)).obj (profileLine P)) G // spans.weak fromLine } := by
  let P := profile S.span
  let T := (transport (ends A)).obj (profileLine P)
  have same : profile T.span = P := line_profile P
  let Leg (Q : Profile A) :=
    { leg : (SignatureNativeEndpointSpanReedyFunctor.category (ends A)).Hom T (graph Q) // spans.weak leg }
  let named : Leg (profile T.span) := ⟨spanUnit.component T, spanUnit_marked T⟩
  exact (⟨spanUnit.component S, spanUnit_marked S⟩, Eq.mp (congrArg Leg same) named)

/-- Fixed original Boolean transport is essentially surjective in
    the hammock component category by its actual marked graph route. -/
theorem essentiallySurjective (S : ReedySpan (ends A)) :
    ∃ X : Line (ends A),
      ∃ f : (Components.category spans).Hom ((transport (ends A)).obj X) S, Nonempty (Inverse f) := by
  let route := markedGraphRoute S
  let remembered := Components.marked_inverse spans route.1.val route.1.property
  let transported := Components.marked_inverse spans route.2.val route.2.property
  let included := Components.inclusion (spans (A := A))
  exact ⟨profileLine (profile S.span),
    (Components.category spans).thenDo (included.map route.2.val) remembered.inv,
    ⟨composeInverse transported ⟨included.map route.1.val, remembered.inv_forward, remembered.forward_inv⟩⟩⟩

end
end NatCubical.Glue.Sections.SignatureNativeDiscreteDerivedEntrances
