import CubicalSignatureNativeJointSpanRoofReplacement
import SyntacticCwFHammockMarkingComparison

namespace NatCubical.Glue.Sections.SignatureNativeStrongSpanHammockSaturation

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativeVaryingReedySpans (JointSpan)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open RoofNerves
open GuardedCarrierReflection
open GuardedCarrierReflection.Localization (MarkedFactor)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialRealization (Simplicial)
open SyntacticCwF.Hammock

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S)

private abbrev spans := SignatureNativeVaryingReedySpans.category ends
abbrev strong := SignatureNativeJointSpanMatching.marks ends
abbrev original := SignatureNativeMarkedTransportRowLifts.spanMarks ends
private abbrev coarse := SignatureNativeVaryingMarkedTransportRows.spanMarks ends

theorem widen {X Y : JointSpan ends} (f : (spans ends).Hom X Y) (marked : (strong ends).weak f) :
    (original ends).weak f :=
  marked.1

variable (fills : RelativeEndpointFills ends)

/-- The original forward map has a graph refinement through two
    genuinely joint-marked span arrows. The statement also applies
    when just its earlier component is marked. -/
def factor {X Y : JointSpan ends} (f : (spans ends).Hom X Y)
    (earlier : P.Marked f.middle.old) : MarkedFactor (strong ends).weak f :=
  let r := SignatureNativeJointSpanRoofReplacement.replacement Y fills
  let input := (⟨X, f, earlier⟩ : SignatureMarkedRoofOverComma.Covered (coarse ends).weak Y)
  ⟨r.selected.obj input, r.graph.component input, r.back.component input, r.to.component input,
    r.section_back input, r.section_to input, r.back_marked input, r.to_marked input⟩

/-- Invert an originally marked span arrow in the actual joint-marked
    hammock components, retaining its original forward point. -/
def originalInverse {X Y : JointSpan ends} (f : (spans ends).Hom X Y) (marked : (original ends).weak f) :
    Inverse ((Components.inclusion (strong ends)).map f) :=
  Components.inverseFromWords (strong ends) f (factor ends fills f marked.1).inverse

include fills in
private theorem knownInverse {X Y : JointSpan ends} (f : (spans ends).Hom X Y) (marked : (original ends).weak f) :
    Nonempty (Inverse ((Components.inclusion (strong ends)).map f)) :=
  ⟨originalInverse ends fills f marked⟩

include fills in
/-- The two choices of marks give literally the same saturation
    predicate on the original jointly fibrant spans. -/
theorem saturations :
    SaturatedRoofs.marking (strong ends) = SaturatedRoofs.marking (original ends) :=
  MarkingComparison.saturation_eq (strong ends) (original ends) (widen ends) (knownInverse ends fills)

variable (X Y : JointSpan ends)

/-- The two saturated reduced hammock spaces compare by a strict
    all-degree simplicial isomorphism. -/
def saturatedInverse :=
  MarkingComparison.saturatedInverse (strong ends) (original ends) (widen ends) (knownInverse ends fills) X Y

private abbrev strongEntrance := SaturatedRoofs.entrance (strong ends) X Y
private abbrev originalEntrance := SaturatedRoofs.entrance (original ends) X Y
private abbrev roofWiden := SignatureNativeJointSpanRoofReplacement.strongToOriginal X Y
private abbrev saturationMap :=
  mapMappingSpace (SaturatedRoofs.marking (original ends)) (Nerve.identity (spans ends))
    (fun f => (MarkingComparison.saturates_iff (strong ends) (original ends) (widen ends) (knownInverse ends fills) f).mp)
    X Y

theorem entrance_commutes :
    (strongEntrance ends X Y).thenMap (saturationMap ends fills X Y) =
      (Simplicial.nerveMap (roofWiden ends X Y)).thenMap (originalEntrance ends X Y) :=
  MarkingComparison.saturatedEntrance_reads (strong ends) (original ends) (widen ends) (knownInverse ends fills) X Y

/-- Over this exact comparison square the strengthened roof entrance
    is a realized equivalence precisely when the original roof
    entrance into the saturated hammock is one. -/
def strengthenedEntranceInverseOfOriginal
    (known : Inverse (nativeRealization.functor.map (originalEntrance ends X Y))) :
    Inverse (nativeRealization.functor.map (strongEntrance ends X Y)) := by
  let E := nativeRealization.functor
  let map := saturationMap ends fills X Y
  have square := (E.map_comp (strongEntrance ends X Y) map).symm.trans
    ((congrArg E.map (entrance_commutes ends fills X Y)).trans
      (E.map_comp (Simplicial.nerveMap (roofWiden ends X Y)) (originalEntrance ends X Y)))
  let route := saturatedInverse ends fills X Y
  exact InvertibleSquare.top square
    (SignatureNativeJointSpanRoofReplacement.strongToOriginalInverse X fills Y)
    (nativeRealization.strictInverse map route.inv route.forward_inv route.inv_forward) known

def originalEntranceInverseOfStrengthened
    (known : Inverse (nativeRealization.functor.map (strongEntrance ends X Y))) :
    Inverse (nativeRealization.functor.map (originalEntrance ends X Y)) := by
  let E := nativeRealization.functor
  let map := saturationMap ends fills X Y
  have square := (E.map_comp (strongEntrance ends X Y) map).symm.trans
    ((congrArg E.map (entrance_commutes ends fills X Y)).trans
      (E.map_comp (Simplicial.nerveMap (roofWiden ends X Y)) (originalEntrance ends X Y)))
  let route := saturatedInverse ends fills X Y
  exact InvertibleSquare.bottom square
    (SignatureNativeJointSpanRoofReplacement.strongToOriginalInverse X fills Y)
    (nativeRealization.strictInverse map route.inv route.forward_inv route.inv_forward) known

end
end NatCubical.Glue.Sections.SignatureNativeStrongSpanHammockSaturation
