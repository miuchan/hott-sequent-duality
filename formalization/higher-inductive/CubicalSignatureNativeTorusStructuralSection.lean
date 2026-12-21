import CubicalSignatureNativeTorusStructuralQuotient

namespace NatCubical.Glue.Sections.SignatureNativeTorusStructuralSection

open SignatureNativeTorusStructuralClock (squareClock square_idempotent squashSquare includeSquare quotientHorn quotient_horn_reads)
open SignatureNativeTorusHornClockQuotient (embed_quotient)
open SignatureNativeTorusStructuralQuotient (First firstQuotient secondBoundary Filled filledSeed filledQuotient)
open SignatureNativeTorusHornAttachment (FilledWedge namedWedge hornInclusion boundary filler)
open SignatureNativePrefixCellAttachment (pushout seed cell descend glue ext)

universe u

noncomputable section

private abbrev oldFirst := pushout hornInclusion.{u} (boundary false)
private abbrev oldFirstSeed := seed hornInclusion.{u} (boundary false)
private abbrev oldFirstCell := cell hornInclusion.{u} (boundary false)
private abbrev oldSecondBoundary := (boundary true).thenMap oldFirstSeed.{u}
private abbrev oldFilledSeed := seed hornInclusion.{u} oldSecondBoundary.{u}
private abbrev oldFilledCell := cell hornInclusion.{u} oldSecondBoundary.{u}

def firstSection : Map First.{u} oldFirst.{u} :=
  descend quotientHorn (boundary false) oldFirstSeed (includeSquare.thenMap oldFirstCell)
    ((glue hornInclusion (boundary false)).trans
      (congrArg (fun map => map.thenMap oldFirstCell) quotient_horn_reads).symm)

/-- Include the frozen representatives of the two horn squares and
    retain the original named wedge. -/
def filledSection : Map Filled.{u} FilledWedge.{u} :=
  descend quotientHorn secondBoundary (firstSection.thenMap oldFilledSeed) (includeSquare.thenMap oldFilledCell)
    ((glue hornInclusion oldSecondBoundary).trans
      (congrArg (fun map => map.thenMap oldFilledCell) quotient_horn_reads).symm)

private theorem section_square : includeSquare.{u}.thenMap squashSquare = Map.identityMap _ :=
  embed_quotient squareClock square_idempotent

theorem first_retraction : firstSection.{u}.thenMap firstQuotient = Map.identityMap First.{u} := by
  apply ext quotientHorn (boundary false)
  · rfl
  · exact congrArg (fun map => map.thenMap (cell quotientHorn (boundary false))) section_square

/-- The two-horn quotient is split by the actual frozen representatives,
    relative to the unchanged wedge. -/
theorem filled_retraction : filledSection.{u}.thenMap filledQuotient = Map.identityMap Filled.{u} := by
  apply ext quotientHorn secondBoundary
  · exact congrArg (fun map => map.thenMap filledSeed) first_retraction
  · exact congrArg (fun map => map.thenMap (cell quotientHorn secondBoundary)) section_square

theorem section_wedge :
    SignatureNativeTorusStructuralQuotient.wedge.{u}.thenMap filledSection = namedWedge := rfl

theorem section_horn (order : Bool) :
    (if order then cell quotientHorn secondBoundary
        else (cell quotientHorn (boundary false)).thenMap filledSeed).thenMap filledSection =
      includeSquare.thenMap (filler.{u} order) := by
  cases order <;> rfl

end
end NatCubical.Glue.Sections.SignatureNativeTorusStructuralSection
