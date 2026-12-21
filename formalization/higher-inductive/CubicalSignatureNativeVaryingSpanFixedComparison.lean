import CubicalSignatureNativeVaryingSignedSpanCategory
import CubicalSignatureNativeCodeLineFixedFibre

namespace NatCubical.Glue.Sections.SignatureNativeVaryingSpanFixedComparison

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixUniverseVerticalMaps (hold write read write_read write_marked)
open SignatureNativeVaryingSignedSpanCategory (Span Move Marked)
open SignatureNativeFixedCodeLineTransport (EndpointSpan SpanMove transportSpan)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths}
  (ends : Bool → Endpoint S) (old : P.models.Obj)

private abbrev fixedEnds (side : Bool) := (ends side).family old

/-- Regard the fixed signed span as a varying span over the specified
    earlier model, keeping its actual middle and signed maps. -/
def install (X : EndpointSpan (fixedEnds ends old)) : Span ends where
  middle := hold old X.apex
  leg side := write old (X.leg side)
  overId _ := rfl
  legMarked side := (write_marked old (X.leg side)).mpr (X.cover side)

def readSpan (X : Span ends) : EndpointSpan (fixedEnds ends X.middle.old) where
  apex := X.middle.family
  leg side := read X.middle.old (X.leg side) (X.overId side)
  cover side := (write_marked X.middle.old _).mp ((write_read X.middle.old (X.leg side) (X.overId side)).symm ▸ X.legMarked side)

theorem install_readSpan (X : Span ends) : install ends X.middle.old (readSpan ends X) = X := by
  apply Span.ext ends (X := install ends X.middle.old (readSpan ends X)) (Y := X) rfl
  exact heq_of_eq (funext fun side => write_read X.middle.old (X.leg side) (X.overId side))

theorem readSpan_install (X : EndpointSpan (fixedEnds ends old)) : readSpan ends (install ends old X) = X := by
  cases X
  congr

/-- A genuine refinement of fixed spans gives the same arrow on their
    middle families in the actual varying-prefix span category. -/
def installMove {X Y : EndpointSpan (fixedEnds ends old)} (f : SpanMove (fixedEnds ends old) X Y) :
    Move ends (install ends old X) (install ends old Y) where
  middle := write old f.value
  signed side := SignatureNativePrefixUniverseModels.Arrow.ext rfl <| by
    change f.value.value.thenMap (Y.leg side).value =
      (X.leg side).value.thenMap ((ends side).change (P.models.id old)).value
    have law := congrArg FamilyMap.value (f.commutes side)
    exact law.trans (congrArg (X.leg side).value.thenMap ((ends side).map_id old)).symm

private abbrev reedy := SignatureNativeEndpointSpanReedyFunctor.category (fixedEnds ends old)
private abbrev varying := SignatureNativeVaryingSignedSpanCategory.category ends

/-- Jointly fibrant fixed spans embed in the varying span category by
    their original maps, with the same relative matching tests. -/
def includeReedy : Functor (reedy ends old) (varying ends) where
  obj X := install ends old X.span
  map := installMove ends old
  map_id _ := Move.ext ends (SignatureNativePrefixUniverseModels.Arrow.ext rfl rfl)
  map_comp _ _ := Move.ext ends (SignatureNativePrefixUniverseModels.Arrow.ext (P.models.id_then _).symm rfl)

private abbrev reedyMarked {X Y : ReedySpan (fixedEnds ends old)} (f : (reedy ends old).Hom X Y) :=
  SignatureNativeReedyEndpointSpans.marks (fixedEnds ends old) f

theorem includeReedy_marked {X Y : ReedySpan (fixedEnds ends old)} (f : (reedy ends old).Hom X Y) :
    Marked ends ((includeReedy ends old).map f) ↔ reedyMarked ends old f :=
  write_marked old f.value

theorem install_transport (X : SignatureNativeFixedCodeLineTransport.Line (fixedEnds ends old)) :
    install ends old (transportSpan (fixedEnds ends old) X) =
      (SignatureNativeVaryingSignedSpanCategory.transport ends).obj (SignatureNativeCodeLineFixedFibre.install ends old X) := by
  refine Span.ext ends (X := install ends old (transportSpan (fixedEnds ends old) X)) rfl ?_
  exact heq_of_eq (funext fun side => SignatureNativePrefixUniverseModels.Arrow.ext rfl
    (SignatureNativeCodeLineFixedFibre.fixedLeg X side).symm)

end
end NatCubical.Glue.Sections.SignatureNativeVaryingSpanFixedComparison
