import CubicalSignatureNativeFixedSpanHammockEntrance
import CubicalSignatureNativeFixedTransportRoofEquivalence

namespace NatCubical.Glue.Sections.SignatureNativeFixedLineHammockEntrance

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model)
open SignatureNativeFixedCodeLineTransport (Line Move)
open SignatureNativeReedyEndpointSpans (transport transportRoofs)
open SignatureNativeFixedCodeLineTransportMarks (transportMove_marked)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open GuardedCarrierReflection
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SyntacticCwF.Hammock

universe u
noncomputable section

variable {A : Context.{u}} (ends : Bool → Model A)

private abbrev lines := SignatureNativeFixedCodeLineTransport.category ends

def originalMarks : Marking (lines ends) where
  weak := SignatureNativeFixedCodeLineHypercovers.marks
  identity := (SignatureNativeFixedCodeLineHypercovers.hypercovers ends).identities
  compose := (SignatureNativeFixedCodeLineHypercovers.hypercovers ends).composition

private abbrev spanMarks := SignatureNativeFixedSpanHammockEntrance.originalMarks ends

private theorem marksPreserved {X Y : Line ends} (f : Move ends X Y) (mark : (originalMarks ends).weak f) :
    (spanMarks ends).weak ((transport ends).map f) :=
  transportMove_marked f mark

variable (X Y : Line ends)

abbrev entrance := SaturatedRoofs.entrance (originalMarks ends) X Y

/-- Actual fixed signed transport acts on the reduced hammocks with
    both original saturated markings. -/
abbrev hammockTransport :=
  mapMappingSpace (SaturatedRoofs.marking (spanMarks ends)) (transport ends)
    (SaturatedRoofs.preservesSaturation (originalMarks ends) (spanMarks ends) (transport ends) (marksPreserved ends)) X Y

/-- The strict two-legged entrance commutes with actual fixed transport,
    including every original refinement and simplex restriction. -/
theorem entrance_reads :
    (entrance ends X Y).thenMap (hammockTransport ends X Y) =
      (Simplicial.nerveMap (transportRoofs ends X Y)).thenMap
        (SaturatedRoofs.entrance (spanMarks ends) ((transport ends).obj X) ((transport ends).obj Y)) :=
  SaturatedRoofs.entrance_natural (originalMarks ends) (spanMarks ends) (transport ends) (marksPreserved ends) X Y

/-- Strict native transport identifies the original line roof nerve
    with the full reduced saturated hammock of the corresponding spans. -/
def compositeInverse :
    Inverse (nativeRealization.functor.map ((entrance ends X Y).thenMap (hammockTransport ends X Y))) :=
  (entrance_reads ends X Y).symm ▸ nativeRealization.composed
    (SignatureNativeFixedTransportRoofEquivalence.roofInverse ends X Y)
    (SignatureNativeFixedSpanHammockEntrance.entranceInverse ends ((transport ends).obj X) ((transport ends).obj Y))

private abbrev K := SignatureSimplicialKanHomotopyCategory.category
private abbrev eval := nativeRealization.functor

private def factoredInverse :
    Inverse (K.thenDo (eval.map (entrance ends X Y)) (eval.map (hammockTransport ends X Y))) :=
  eval.map_comp (entrance ends X Y) (hammockTransport ends X Y) ▸ compositeInverse ends X Y

/-- A realized retraction of the actual fixed-line entrance. -/
def entranceRetraction :
    K.Hom (eval.obj (mappingSpace (SaturatedRoofs.marking (originalMarks ends)) X Y))
      (eval.obj (Simplicial.nerve (OperationalHypercovers.Cocycle.category (originalMarks ends).weak X Y))) :=
  K.thenDo (eval.map (hammockTransport ends X Y)) (factoredInverse ends X Y).inv

theorem entrance_then_retraction :
    K.thenDo (eval.map (entrance ends X Y)) (entranceRetraction ends X Y) = K.id _ :=
  (K.assoc _ _ _).symm.trans (factoredInverse ends X Y).forward_inv

/-- A realized section of transport on the full fixed saturated
    hammock, using the original roof comparison. -/
def transportSection :
    K.Hom (eval.obj (mappingSpace (SaturatedRoofs.marking (spanMarks ends))
      ((transport ends).obj X) ((transport ends).obj Y)))
      (eval.obj (mappingSpace (SaturatedRoofs.marking (originalMarks ends)) X Y)) :=
  K.thenDo (factoredInverse ends X Y).inv (eval.map (entrance ends X Y))

theorem section_then_transport :
    K.thenDo (transportSection ends X Y) (eval.map (hammockTransport ends X Y)) = K.id _ :=
  (K.assoc _ _ _).trans (factoredInverse ends X Y).inv_forward

/-- To finish the general fixed-line entrance, it suffices to invert the
    actual fixed saturated hammock transport; the other three sides of
    the exact comparison square are already verified. -/
def entranceInverseOfTransport (known : Inverse (eval.map (hammockTransport ends X Y))) :
    Inverse (eval.map (entrance ends X Y)) :=
  let compare := factoredInverse ends X Y
  InvertibleSquare.top ((K.id_then (K.thenDo (eval.map (entrance ends X Y))
    (eval.map (hammockTransport ends X Y)))).symm)
    ⟨_, K.id_then _, K.id_then _⟩ known compare

end
end NatCubical.Glue.Sections.SignatureNativeFixedLineHammockEntrance
