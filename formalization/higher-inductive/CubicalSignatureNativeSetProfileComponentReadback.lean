import CubicalSignatureNativeSetMatchingBijections
import CubicalSignatureNativeHammockComponentComparison

namespace NatCubical.Glue.Sections.SignatureNativeSetProfileComponentReadback

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Model)
open SignatureNativeVaryingReedySpans (JointSpan transport)
open SignatureNativeSetProfileModels (SetEndpoints evaluated fromSpans)
open SignatureNativeSetProfileLines (fromLines throughSpans)
open SignatureNativeSetProfileRows (LowerFills originalHammockInverse)
open SignatureNativeHammockComponentComparison (componentMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SyntacticCwF.Hammock

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (E : SetEndpoints S)

private abbrev ends := evaluated E
private abbrev line := SignatureNativeMarkedTransportRowLifts.lineMarks (ends E)
private abbrev span := SignatureNativeMarkedTransportRowLifts.spanMarks (ends E)
private abbrev profile := SignatureNativeSetProfileModels.marks E

def originalLineRead :=
  Components.mapComponents (line E) (profile E) (fromLines E) (fun _ mark => mark.1)

def originalSpanRead :=
  Components.mapComponents (span E) (profile E) (fromSpans E) (fun _ mark => mark.1)

/-- Reading the folded profiles after the existing native component
map agrees strictly with reading profiles directly from lines. -/
theorem original_read_commutes :
    (componentMap (ends E)).comp (originalSpanRead E) = originalLineRead E := by
  let L := line E
  let SMark := span E
  let W := profile E
  let T := transport (ends E)
  let F := fromLines E
  let G := fromSpans E
  let expected := F.comp (Components.inclusion W)
  let original := Components.inclusion L
  let rendered := originalSpanRead E
  have enter := Components.mapComponents_graph L SMark T
    (fun f mark => SignatureNativeVaryingSignedSpanCategory.transport_marked (ends E) f mark)
  have square := (congrArg (fun map => map.comp rendered) enter).trans
    ((congrArg (Functor.comp T) (Components.mapComponents_graph SMark W G (fun _ mark => mark.1))).trans
      (congrArg (fun map => map.comp (Components.inclusion W)) (throughSpans E)))
  obtain ⟨_, _, unique⟩ := Components.universal L expected
    (fun f mark => ⟨Components.marked_inverse W (F.map f) mark.1⟩)
  exact (unique ((componentMap (ends E)).comp (originalSpanRead E)) square).trans
    (unique (originalLineRead E) (Components.mapComponents_graph L W F (fun _ mark => mark.1))).symm

variable (fills : LowerFills E)

/-- The varying-set result in the notation of the general native
hammock comparison. The actual raw map and its existing component
functor are unchanged. -/
def nativeHammockInverse (X Y : Model (ends E)) :
    Inverse (nativeRealization.functor.map (SignatureNativeHammockComponentComparison.map (ends E) X Y)) :=
  originalHammockInverse E fills X Y

include fills in
/-- The original varying-set transport has both comparison
properties: an inverse on every realized mapping space and an
essentially surjective original component map. -/
theorem nativeComparison :
    (∀ X Y : Model (ends E), Nonempty
      (Inverse (nativeRealization.functor.map (SignatureNativeHammockComponentComparison.map (ends E) X Y)))) ∧
    (∀ X : JointSpan (ends E), ∃ Y : Model (ends E),
      ∃ f : (Components.category (span E)).Hom X ((componentMap (ends E)).obj Y), Nonempty (Inverse f)) :=
  ⟨fun X Y => ⟨nativeHammockInverse E fills X Y⟩,
    SignatureNativeHammockComponentComparison.essentiallySurjective (ends E)⟩

end
end NatCubical.Glue.Sections.SignatureNativeSetProfileComponentReadback
