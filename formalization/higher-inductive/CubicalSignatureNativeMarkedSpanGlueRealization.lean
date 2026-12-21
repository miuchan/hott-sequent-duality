import CubicalSignatureNativeSignedSpanGlueLine
import CubicalSignatureNativeSignedSpanGlueFibreExtension
import CubicalSignatureNativeSignedSpanGlueTrajectory

namespace NatCubical.Glue.Sections.SignatureNativeMarkedSpanGlueRealization

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLineTransportSpans (clock)
open SignatureNativeUniverseRoofs (Model Arrow Marked category)
open SignatureNativeFixedCodeLineTransport (Line EndpointSpan SpanMove transportSpan include_trajectory fraction transport fraction_refines)
open SignatureNativeMarkedSpanSections (sections section_leg)
open SignatureNativeSignedSpanGlueData (data)
open SignatureNativeSignedSpanGlueFibreExtension (extension)
open SignatureNativeSignedSpanGlueLine (line newLineToRaw newLineToRaw_over include_reads)
open SignatureNativeSignedSpanGlueTrajectory (trajectory trajectory_base trajectory_end)
open SignatureNativeLinePathSpans (nameMap_trajectory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (applyPaths)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A} (span : EndpointSpan ends)

private abbrev glueExtension := extension span (sections span) (section_leg span)
private abbrev raw := data ends span (sections span)

/-- Realize the actual marked endpoint span by CCHM Glue with the
    original chosen Kan operations at both ends. -/
def realize : Line ends := line span (sections span) (glueExtension span)

private abbrev chart := newLineToRaw span (sections span) (glueExtension span)

private def whole := (trajectory span).thenMap (applyPaths (chart span).backward)

private theorem whole_base {d : Nat} (point : span.apex.family.total.At d) :
    ((whole span).apply point).1 = (clock A).line (span.apex.family.projection.apply point) := by
  let rawLine := (trajectory span).apply point
  let modelLine := (chart span).backward.apply rawLine
  exact (congrArg (fun map => map.apply modelLine) (newLineToRaw_over span (sections span) (glueExtension span))).symm.trans
    ((congrArg (raw span).contextMap.apply ((chart span).forward_backward rawLine)).trans (trajectory_base span point))

/-- The original apex supplies complete lifts along the realized line,
    with its earlier parameter and every generalized probe retained. -/
def compareApex : Arrow span.apex (transportSpan ends (realize span)).apex :=
  ⟨(SignatureNativeLinePathSpans.nameMap (clock A) (realize span).whole span.apex.family.projection
    (whole span) (whole_base span)).value, fun _ => rfl⟩

theorem compareApex_trajectory {d : Nat} (point : span.apex.family.total.At d) :
    (SignatureNativeLinePathSpans.trajectory (clock A) (realize span).whole).apply
        ((compareApex span).value.apply point) = (whole span).apply point :=
  nameMap_trajectory (clock A) (realize span).whole span.apex.family.projection
    (whole span) (whole_base span) point

theorem compareApex_leg (side : Bool) :
    (compareApex span).thenFamily ((transportSpan ends (realize span)).leg side) = span.leg side := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  apply (realize span).include_injective side
  let rawLine := (trajectory span).apply point
  let lift := (compareApex span).value.apply point
  let written := (span.leg side).value.apply point
  have actual := include_trajectory ends (realize span) side lift
  have reads := compareApex_trajectory span point
  exact actual.trans ((congrArg ((realize span).whole.family.total.restrict · (CubeSub.close side)) reads).trans
    (((chart span).backward.natural rawLine (CubeSub.close side)).trans
      ((congrArg (chart span).backward.apply (trajectory_end span side point)).trans
        ((congrArg (chart span).backward.apply (include_reads span (sections span) (glueExtension span) side written).symm).trans
          ((chart span).backward_forward (((realize span).include side).value.apply written))))))

/-- The original span strictly refines the actual transport span of its
    realization, with both original endpoint arrows exact. -/
def comparison : SpanMove ends span (transportSpan ends (realize span)) :=
  ⟨compareApex span, compareApex_leg span⟩

theorem realized_transport : transport ends (realize span) = fraction ends span :=
  (fraction_refines ends (comparison span)).symm

/-- Fixed endpoint lines and two-legged marked spans represent exactly
    the same ordinary localized transport classes. -/
theorem transport_iff {A : Context.{u}} (ends : Bool → Model A)
    (value : (Localization.category (D := category A) Marked).Hom (ends false) (ends true)) :
    (∃ X : Line ends, transport ends X = value) ↔ (∃ roof : EndpointSpan ends, fraction ends roof = value) :=
  ⟨fun ⟨X, reads⟩ => ⟨transportSpan ends X, reads⟩,
    fun ⟨roof, reads⟩ => ⟨realize roof, (realized_transport roof).trans reads⟩⟩

end
end NatCubical.Glue.Sections.SignatureNativeMarkedSpanGlueRealization
