import CubicalSignatureNativeMarkedSpanGlueRealization
import CubicalSignatureNativeLineVariableClockEvaluation

namespace NatCubical.Glue.Sections.SignatureNativeSignedSpanGlueRoundTrip

open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (endpointMap)
open SignatureNativeUniverseRoofs (Model Arrow)
open SignatureNativeFixedCodeLineTransport (Line Move transportSpan)
open SignatureNativeMarkedSpanSections (sections section_leg)
open SignatureNativeSignedSpanGlueFibreExtension (extension)
open SignatureNativeSignedSpanGlueLine (newLineToRaw newLineToRaw_over include_reads rawSigned)
open SignatureNativeMarkedSpanGlueRealization (realize)
open SignatureNativeLineVariableClockEvaluation (evaluate evaluate_signed readApex)
open RelativeMapHomotopy (endPosition)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A} (X : Line ends)

private abbrev span := transportSpan ends X
private abbrev extensionOf := extension (span X) (sections (span X)) (section_leg (span X))

abbrev raw := SignatureNativeSignedSpanGlueData.data ends (span X) (sections (span X))

abbrev recovered := realize (span X)

private abbrev chart := newLineToRaw (span X) (sections (span X)) (extensionOf X)

/-- Evaluate the whole path stored by the raw Glue ambient value at its
    current clock. The entire original cylinder parameter is retained. -/
def rawEvaluate : FamilyMap (raw X).contextMap X.whole.family.projection (Map.identityMap _) :=
  ⟨(raw X).unglue.thenMap (evaluate X).value, fun point =>
    ((evaluate X).over point.2.base).trans point.2.base_at⟩

private theorem rawSigned_clock (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    ((raw X).unglue.apply ((rawSigned (span X) (sections (span X)) side).value.apply point)).1.2 = endPosition side :=
  congrArg Prod.snd (SignatureNativeSignedSpanGlueData.forward_base ends (span X) (sections (span X)) ⟨side, point⟩)

theorem rawEvaluate_signed (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    (rawEvaluate X).value.apply ((rawSigned (span X) (sections (span X)) side).value.apply point) =
      (X.include side).value.apply point := by
  let tagged := (rawSigned (span X) (sections (span X)) side).value.apply point
  let base := (raw X).unglue.apply tagged
  have reads : (readApex X).value.apply base = ((sections (span X)) side).value.apply point :=
    SignatureNativeSignedSpanGlueData.forward_value ends (span X) (sections (span X)) ⟨side, point⟩
  have split := congrArg (fun arrow : Arrow (ends side) (ends side) => arrow.value.apply point)
    (section_leg (span X) side)
  exact (evaluate_signed X side base (rawSigned_clock X side point)).trans
    (congrArg (X.include side).value.apply
      ((congrArg ((span X).leg side).value.apply reads).trans split))

/-- Realizing the original transport span and evaluating its Glue data
    gives a strict map back to the original line, over the identity of
    the cylinder and preserving each prescribed endpoint literally. -/
def comparison : Move ends (recovered X) X where
  whole := ⟨(chart X).forward.thenMap (rawEvaluate X).value, fun point =>
    ((rawEvaluate X).over ((chart X).forward.apply point)).trans
      (congrArg (fun map => map.apply point) (newLineToRaw_over (span X) (sections (span X)) (extensionOf X)))⟩
  signed side := Map.equal_of_apply_eq fun point =>
    (congrArg (rawEvaluate X).value.apply
      (include_reads (span X) (sections (span X)) (extensionOf X) side point)).trans
        (rawEvaluate_signed X side point)

end
end NatCubical.Glue.Sections.SignatureNativeSignedSpanGlueRoundTrip
