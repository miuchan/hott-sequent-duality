import CubicalSignatureNativeStructuralCodeLineComparison
import CubicalSignatureNativeNonSingletonEndpointUniformExample
import CubicalSignatureNativeVaryingEndpointPairSpans
import CubicalSignatureNativeSingletonTransportRows
import CubicalSignatureNativePrefixCodeLineCanonicalRoofs
import SyntacticCwFHammockRelativeRoundTrip

namespace NatCubical.Glue.Sections.SignatureNativeContractedEndpointTransportRows

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativeVaryingReedySpans (transport JointSpan)
open SignatureNativeVaryingEndpointPairSpans (EndpointUniform)
open SignatureNativeCheckedEndpointMatchingUniform (Preserves)
open SignatureNativeSingletonTransportRows (lineMarks spanMarks row)
open SignatureNativePrefixCodeLineCanonicalArrows (sectionFunctor)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open GuardedCarrierReflection.LocalizedEquivalence (precomp)
open RoofNerves
open SignatureSimplicialFibrantReduction (nativeRealization)
open SyntacticCwF.Hammock (mapMappingSpace)
open SyntacticCwF.Hammock.RelativeRoundTrip (fromUnit inverseOfRoundTrips)

universe p u

noncomputable section

variable {B : Context.{u}} (P : Prefix B) {S : Shape P.paths} (ends : Bool → Endpoint S)
  (fills : EndpointUniform P ends)

private abbrev spans := SignatureNativeVaryingReedySpans.category ends
private abbrev lines := SignatureNativePrefixCodeLineModels.category ends
private abbrev forget := SignatureNativeVaryingEndpointPairSpans.forget P ends

/-- The inverse uses the canonical chosen signed tables at the actual
    earlier model, as supplied by the uniformly filled endpoint diagrams. -/
def backward : Functor (spans P ends) (lines P ends) :=
  (forget P ends).comp (sectionFunctor fills)

variable (relative : ∀ side, Preserves (P := P) (ends side))

include relative in
theorem backward_marked {X Y : JointSpan ends} (f : (spans P ends).Hom X Y)
    (marked : (spanMarks P ends).weak f) :
    (lineMarks P ends).weak ((backward P ends fills).map f) :=
  SignatureNativePrefixCodeLineCanonicalRoofs.section_marked fills relative f.middle.old marked.1

private abbrev pair : Functor (spans P ends) (spans P ends) :=
  (forget P ends).comp (SignatureNativeVaryingEndpointPairSpans.sectionFunctor P ends fills)

include relative in
private theorem pair_marked {X Y : JointSpan ends} (f : (spans P ends).Hom X Y)
    (marked : (spanMarks P ends).weak f) :
    (spanMarks P ends).weak ((pair P ends fills).map f) :=
  SignatureNativeVaryingEndpointPairSpans.section_marked P ends fills f.middle.old relative marked.1

/-- On signed lines the chosen round trip collapses to the actual
    canonical table line by the original marked arrows. -/
def lineComparison :
    Transformation (Nerve.identity (lines P ends)) ((transport ends).comp (backward P ends fills)) :=
  SignatureNativePrefixCodeLineCanonicalArrows.collapse fills

theorem lineComparison_marked (X : SignatureNativePrefixCodeLineModels.Model ends) :
    (lineMarks P ends).weak ((lineComparison P ends fills).component X) :=
  SignatureNativePrefixCodeLineCanonicalRoofs.collapse_marked fills X

/-- On spans each of the two comparisons goes into the same canonical
    pair of the two endpoint families over the original old model. -/
def backToPair :
    Transformation ((backward P ends fills).comp (transport ends)) (pair P ends fills) :=
  precomp ((backward P ends fills).comp (transport ends))
    (SignatureNativeVaryingEndpointPairSpans.collapse P ends fills)

theorem backToPair_marked (X : JointSpan ends) :
    (spanMarks P ends).weak ((backToPair P ends fills).component X) :=
  SignatureNativeVaryingEndpointPairSpans.collapse_marked P ends fills _

variable (J : SortCategory.{p,p})

private abbrev L := lineMarks P ends
private abbrev R := spanMarks P ends
private abbrev keep {X Y : SignatureNativePrefixCodeLineModels.Model ends}
    (f : SignatureNativePrefixCodeLineModels.Arrow X Y) (mark : (L P ends).weak f) :=
  SignatureNativeVaryingSignedSpanCategory.transport_marked ends f mark

def lineRowBack := SignatureMarkedDiagramRows.map J (R P ends) (L P ends)
  (backward P ends fills) (backward_marked P ends fills relative)

private def pairRow := SignatureMarkedDiagramRows.map J (R P ends) (R P ends)
  (pair P ends fills) (pair_marked P ends fills relative)

def leftRows : Transformation (Nerve.identity (SignatureMarkedDiagramRows.category J (L P ends)))
    ((row P ends J).comp (lineRowBack P ends fills relative J)) :=
  SignatureMarkedDiagramRows.roundtrip J (L P ends) (R P ends)
    (F := transport ends) (G := backward P ends fills) (keep P ends) (backward_marked P ends fills relative)
    (lineComparison P ends fills) (lineComparison_marked P ends fills)

def rightRows : Transformation (Nerve.identity (SignatureMarkedDiagramRows.category J (R P ends)))
    (pairRow P ends fills relative J) :=
  SignatureMarkedDiagramRows.transform J (R P ends) (R P ends)
    (F := Nerve.identity _) (G := pair P ends fills) (fun _ marked => marked)
    (pair_marked P ends fills relative) (SignatureNativeVaryingEndpointPairSpans.collapse P ends fills)
    (SignatureNativeVaryingEndpointPairSpans.collapse_marked P ends fills)

def backRows : Transformation ((lineRowBack P ends fills relative J).comp (row P ends J))
    (pairRow P ends fills relative J) :=
  SignatureMarkedDiagramRows.transform J (R P ends) (R P ends)
    (F := (backward P ends fills).comp (transport ends)) (G := pair P ends fills)
    (fun f mark => keep P ends _ (backward_marked P ends fills relative f mark))
    (pair_marked P ends fills relative) (backToPair P ends fills) (backToPair_marked P ends fills)

/-- The original varying transport map is inverted in every classified
    marked row for uniformly filled endpoints that preserve the original
    relative marks. The span round trip uses the actual marked zigzag
    through their canonical pair, without a singleton-fibre premise. -/
def realizedRow : Inverse (nativeRealization.nerveFunctor.map (row P ends J)) := by
  let evaluate := nativeRealization.nerveFunctor
  let before := row P ends J
  let after := lineRowBack P ends fills relative J
  refine ⟨evaluate.map after, ?_, ?_⟩
  · exact (evaluate.map_comp before after).symm.trans
      ((nativeRealization.nerveZigzag (.step (Nerve.transformationHomotopy
        (leftRows P ends fills relative J)))).symm.trans (evaluate.map_id _))
  · exact (evaluate.map_comp after before).symm.trans
      ((nativeRealization.nerveZigzag (.trans
        (.step (Nerve.transformationHomotopy (backRows P ends fills relative J)))
        (.reverse (.step (Nerve.transformationHomotopy (rightRows P ends fills relative J)))))).trans
          (evaluate.map_id _))

include relative in
/-- The original signed line transport is fully faithful on the
    realized hammock mapping spaces for the uniformly filled endpoints.
    The proof uses the actual pointwise marked line round trip and the
    two marked span transformations through the chosen pair. -/
def realizedHammock (X Y : SignatureNativePrefixCodeLineModels.Model ends) :
    Inverse (nativeRealization.functor.map
      (mapMappingSpace (R P ends) (transport ends) (keep P ends) X Y)) := by
  let F := transport ends
  let G := backward P ends fills
  let keepG : ∀ {A B : JointSpan ends} (f : (spans P ends).Hom A B),
      (R P ends).weak f → (L P ends).weak (G.map f) :=
    fun f marked => backward_marked P ends fills relative f marked
  let left := fromUnit nativeRealization (L P ends) (F.comp G)
    (fun f mark => keepG (F.map f) (keep P ends f mark)) (lineComparison P ends fills)
    (lineComparison_marked P ends fills) X Y
  let goToPair := fromUnit nativeRealization (R P ends) (pair P ends fills) (pair_marked P ends fills relative)
    (SignatureNativeVaryingEndpointPairSpans.collapse P ends fills)
    (SignatureNativeVaryingEndpointPairSpans.collapse_marked P ends fills) (F.obj X) (F.obj Y)
  let right := SyntacticCwF.Hammock.MarkedTransformation.inverseOfNext (R P ends) nativeRealization
    (R P ends) (G.comp F) (pair P ends fills) (backToPair P ends fills)
    (fun f mark => keep P ends _ (keepG f mark)) (pair_marked P ends fills relative) (backToPair_marked P ends fills)
    (F.obj X) (F.obj Y) goToPair
  exact inverseOfRoundTrips nativeRealization (L P ends) (R P ends) F G (keep P ends) keepG X Y left right

section Checked

open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeDerivation (CodeDerivation)
open SignatureNativeStructuralEndpointPullbacks (Structural)
open SignatureNativeCheckedMixedTelescope (lineEnds)
open SignatureNativeStructuralCodeLineComparison (endpointMarks)

variable {base : Context.{u}} {old : Prefix base} {host : Host.{u}} {scope : Scope.{u}}
  {site : Site old.paths scope} {first last : RawTerm}
  (lower : CodeDerivation host site first) (upper : CodeDerivation host site last)

local notation "checkedEnds" => lineEnds lower.evaluate upper.evaluate

/-- For actual checked structural endpoints, relative matching is
    obtained from the typed derivations. The remaining assumption is
    the original uniform absolute projection at each retained endpoint. -/
def realizedCheckedRow (left : Structural lower) (right : Structural upper)
    (filled : EndpointUniform old checkedEnds) (shape : SortCategory.{p,p}) :
    Inverse (nativeRealization.nerveFunctor.map (row old checkedEnds shape)) :=
  realizedRow old checkedEnds filled (endpointMarks lower upper left right) shape

/-- The realized mapping-space comparison for actual checked
    structural endpoints with original uniform projections. -/
def realizedCheckedHammock (left : Structural lower) (right : Structural upper)
    (filled : EndpointUniform old checkedEnds) (X Y : SignatureNativePrefixCodeLineModels.Model checkedEnds) :
    Inverse (nativeRealization.functor.map
      (mapMappingSpace (spanMarks old checkedEnds) (transport checkedEnds) (keep old checkedEnds) X Y)) :=
  realizedHammock old checkedEnds filled (endpointMarks lower upper left right) X Y

end Checked

section BooleanEndpoints

open SignatureNativeNonSingletonEndpointUniformExample (labelPreserves different_labels)
open SignatureNativePrefixMemberIdentityTerminal (SingletonAlong)

variable {B₀ : Context.{0}} (old : Prefix B₀) (arity : Shape old.paths)

local notation "booleanEnds" => SignatureNativeNonSingletonEndpointUniformExample.ends old arity

/-- Boolean vertex tables are actual native endpoint diagrams with
    distinct cubes. Their original matching marks and chosen uniform
    boundary extensions supply the varying row comparison. -/
def realizedBooleanRow (J : SortCategory.{p,p}) :
    Inverse (nativeRealization.nerveFunctor.map (row old booleanEnds J)) :=
  realizedRow old booleanEnds (SignatureNativeNonSingletonEndpointUniformExample.fills old arity)
    (fun _ => labelPreserves old arity) J

theorem boolean_not_singleton (X : old.models.Obj) (point : (arity.space X).At 0) :
    ¬ Nonempty (SingletonAlong ((booleanEnds false).family X).family.projection (Map.identityMap _)) := by
  rintro ⟨candidate⟩
  exact different_labels point (candidate.thin point rfl rfl)

end BooleanEndpoints

end
end NatCubical.Glue.Sections.SignatureNativeContractedEndpointTransportRows
