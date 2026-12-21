import CubicalSignatureNativeVaryingTransportLocalization
import CubicalSignatureNativeCoarseSpanRoofReplacement
import SyntacticCwFHammockLocalizationReadback
import CubicalSignatureSimplicialRealizedHomotopyInverse

namespace NatCubical.Glue.Sections.SignatureNativeHammockComponentComparison

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativeVaryingReedySpans (JointSpan transport localizedTransport)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills lineMarks spanMarks)
open SignatureNativeCheckedEndpointMatchingUniform (Preserves)
open SignatureNativeVaryingSpanLineSampling (centerRoute realizedLine)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open RoofNerves
open GuardedCarrierReflection
open GuardedCarrierReflection.Localization (MarkedFactor)
open SyntacticCwF.Hammock
open SignatureSimplicialKanHomotopyCategory (completeMap)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialRealizedHomotopyInverse (HomotopyInverse ofRealized)

universe u
noncomputable section

private def swap {C D : SortCategory} (data : LocalizedEquivalence.Data C D) : LocalizedEquivalence.Data D C where
  forward := data.backward
  backward := data.forward
  unit := LocalizedEquivalence.reverse data.counit data.counitInverse
  counit := LocalizedEquivalence.reverse data.unit data.unitInverse
  unitInverse A := ⟨data.counit.component A, (data.counitInverse A).inv_forward, (data.counitInverse A).forward_inv⟩
  counitInverse A := ⟨data.unit.component A, (data.unitInverse A).inv_forward, (data.unitInverse A).forward_inv⟩

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S)

private theorem keeps {X Y : Model ends} (arrow : Arrow X Y) (mark : (lineMarks ends).weak arrow) :
    (spanMarks ends).weak ((transport ends).map arrow) :=
  SignatureNativeVaryingSignedSpanCategory.transport_marked ends arrow mark

/-- The actual degreewise map of full reduced hammocks. -/
def map (X Y : Model ends) := mapMappingSpace (spanMarks ends) (transport ends) (keeps ends) X Y

/-- The corresponding functor of actual hammock components. -/
def componentMap := Components.mapComponents (lineMarks ends) (spanMarks ends) (transport ends) (keeps ends)

/-- The two hammock component categories are equivalent, through
    the ordinary localization of the original relative marks. -/
def components (relative : ∀ side, Preserves (P := P) (ends side)) :
    LocalizedEquivalence.Data (Components.category (spanMarks ends)) (Components.category (lineMarks ends)) :=
  let native := SignatureNativeVaryingTransportLocalization.equivalence ends relative
  let throughLine := native.through (Components.wordsEquivalence (lineMarks ends))
  (Components.wordsEquivalence (spanMarks ends)).through (swap throughLine)

/-- The backward half of the component equivalence is exactly the
    component functor read from the original reduced hammock map. -/
theorem components_transport (relative : ∀ side, Preserves (P := P) (ends side)) :
    (components ends relative).backward = componentMap ends := by
  let L := lineMarks ends
  let R := spanMarks ends
  let T := transport ends
  have read := Components.toWords_natural L R T (keeps ends)
  have agreement : (componentMap ends).comp (Components.toWords R) =
      (Components.toWords L).comp (localizedTransport ends) := read
  calc
    (components ends relative).backward = ((Components.toWords L).comp (localizedTransport ends)).comp
        (Components.fromWords R) := rfl
    _ = ((componentMap ends).comp (Components.toWords R)).comp (Components.fromWords R) :=
      congrArg (fun t => t.comp (Components.fromWords R)) agreement.symm
    _ = (componentMap ends).comp ((Components.toWords R).comp (Components.fromWords R)) := rfl
    _ = componentMap ends := congrArg (Functor.comp (componentMap ends)) (Components.toWords_fromWords R)

/-- The canonical route from each original joint span to its Glue
    line is invertible in the actual hammock component category. -/
def centerInverse (X : JointSpan ends) :
    Inverse ((Components.inclusion (spanMarks ends)).map (centerRoute X)) :=
  Components.inverseFromWords (spanMarks ends) _ (SignatureNativeVaryingMarkedTransportInverses.centerRouteInverse X)

/-- Every actual varying span is equivalent, in the original hammock
    component category, to the transport of its actual Glue centre. -/
theorem essentiallySurjective (X : JointSpan ends) :
    ∃ Y : Model ends, ∃ f : (Components.category (spanMarks ends)).Hom X ((componentMap ends).obj Y),
      Nonempty (Inverse f) :=
  ⟨realizedLine X, (Components.inclusion (spanMarks ends)).map (centerRoute X), ⟨centerInverse ends X⟩⟩

/-- Every actual line arrow whose earlier arrow is marked acts by an
    equivalence in the original reduced hammock. -/
def lineInverse (fills : RelativeEndpointFills ends) {X Y : Model ends} (arrow : Arrow X Y)
    (mark : P.Marked arrow.native.old) : Inverse ((Components.inclusion (lineMarks ends)).map arrow) :=
  Components.inverseFromWords (lineMarks ends) arrow
    (SignatureNativeVaryingMarkedTransportInverses.inverseOverMarked arrow mark (fills _ mark))

/-- On the span side the functorial denominator replacement gives
    an exact graph split by two originally marked arrows. -/
def spanFactor (fills : RelativeEndpointFills ends) {X Y : JointSpan ends}
    (arrow : (SignatureNativeVaryingReedySpans.category ends).Hom X Y)
    (mark : P.Marked arrow.middle.old) : MarkedFactor (spanMarks ends).weak arrow :=
  let r := SignatureNativeCoarseSpanRoofReplacement.replacement Y fills
  let cover := (⟨X, arrow, mark⟩ : SignatureMarkedRoofOverComma.Covered
    (SignatureNativeVaryingMarkedTransportRows.spanMarks ends).weak Y)
  ⟨r.selected.obj cover, r.graph.component cover, r.back.component cover, r.to.component cover,
    r.section_back cover, r.section_to cover, r.back_marked cover, r.to_marked cover⟩

/-- Inversion of an earlier-marked span arrow in the original
    hammock components, with no replacement of its forward point. -/
def spanInverse (fills : RelativeEndpointFills ends) {X Y : JointSpan ends}
    (arrow : (SignatureNativeVaryingReedySpans.category ends).Hom X Y)
    (mark : P.Marked arrow.middle.old) : Inverse ((Components.inclusion (spanMarks ends)).map arrow) :=
  Components.inverseFromWords (spanMarks ends) arrow (spanFactor ends fills arrow mark).inverse

/-- Changing the target from the original span to the transported
    Glue line preserves the complete original hammock mapping space. -/
def centerPostHomotopyInverse (Z X : JointSpan ends) :
    HomotopyInverse (completeMap (postPoint (spanMarks ends) Z (forward (spanMarks ends) (centerRoute X)))) :=
  ofRealized _ ((Components.post_reads (spanMarks ends) nativeRealization Z _ ) ▸
    Components.postInverse (spanMarks ends) nativeRealization Z (centerInverse ends X))

/-- The same canonical route preserves the complete mapping space
    when changing the source, in the opposite direction. -/
def centerPreHomotopyInverse (Z X : JointSpan ends) :
    HomotopyInverse (completeMap (prePoint (spanMarks ends) Z (forward (spanMarks ends) (centerRoute X)))) :=
  ofRealized _ ((Components.pre_reads (spanMarks ends) nativeRealization Z _ ) ▸
    Components.preInverse (spanMarks ends) nativeRealization Z (centerInverse ends X))

end
end NatCubical.Glue.Sections.SignatureNativeHammockComponentComparison
