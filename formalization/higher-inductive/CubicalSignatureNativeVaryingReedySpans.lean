import CubicalSignatureNativeVaryingSpanFixedComparison

namespace NatCubical.Glue.Sections.SignatureNativeVaryingReedySpans

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model)
open SignatureNativeVaryingSignedSpanCategory (Span Move Marked)
open SignatureNativeVaryingSpanFixedComparison (readSpan readSpan_install install_transport install_readSpan)
open SignatureNativeEndpointSpanReedyReplacement (joint)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan)
open SignatureNativeReedyEndpointSpans (marks)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection (mapInverse composeInverse)
open GuardedCarrierReflection.Localization (includeMaps descend inverts)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S)

private abbrev spans := SignatureNativeVaryingSignedSpanCategory.category ends
private abbrev lines := SignatureNativePrefixCodeLineModels.category ends
private abbrev transportSpans := SignatureNativeVaryingSignedSpanCategory.transport ends

/-- Joint fibrancy is tested against the actual pair of endpoint families
    at the earlier model of the span. -/
structure JointSpan where
  span : Span ends
  kan : Kan Cofibrations.original (joint (readSpan ends span)).value

def category : SortCategory.{u+1,u+1} where
  Obj := JointSpan ends
  Hom X Y := Move ends X.span Y.span
  id X := (spans ends).id X.span
  thenDo f g := (spans ends).thenDo f g
  id_then := (spans ends).id_then
  then_id := (spans ends).then_id
  assoc := (spans ends).assoc

private abbrev marked {X Y : JointSpan ends} (f : (category ends).Hom X Y) := Marked ends f
abbrev Localized := GuardedCarrierReflection.Localization.category (D := category ends) (marked ends)

def forget : Functor (category ends) (spans ends) where
  obj X := X.span
  map := id
  map_id _ := rfl
  map_comp _ _ := rfl

def localizedForget : Functor (Localized ends) (SignatureNativeVaryingSignedSpanCategory.LocalizedSpans ends) :=
  descend (D := category ends) (marked ends)
    ((forget ends).comp (includeMaps (D := spans ends) (Marked ends)))
    (fun f mark => inverts (D := spans ends) (Marked ends) f mark)

def transport_readJoint {old : P.models.Obj}
    (X : SignatureNativeFixedCodeLineTransport.Line (fun side => (ends side).family old)) :
    Kan Cofibrations.original (joint (readSpan ends ((transportSpans ends).obj
      (SignatureNativeCodeLineFixedFibre.install ends old X)))).value := by
  rw [← install_transport ends old X, readSpan_install ends old]
  exact SignatureNativeTransportJointKan.jointKan X

def transport_joint (X : Model ends) :
    Kan Cofibrations.original (joint (readSpan ends ((transportSpans ends).obj X))).value := by
  have fills := transport_readJoint ends (SignatureNativeCodeLineFixedFibre.read ends X)
  exact (SignatureNativeCodeLineFixedFibre.install_read ends X) ▸ fills

/-- The whole-trajectory functor factors through jointly fibrant spans
    over varying earlier models and preserves the original marks. -/
def transport : Functor (lines ends) (category ends) where
  obj X := ⟨(transportSpans ends).obj X, transport_joint ends X⟩
  map := (transportSpans ends).map
  map_id := (transportSpans ends).map_id
  map_comp := (transportSpans ends).map_comp

private abbrev lineMarks {X Y : (lines ends).Obj} (f : (lines ends).Hom X Y) :=
  SignatureNativeMixedCodeLineExtension.Marked P ends f

def localizedTransport :
    Functor (SignatureNativeVaryingSignedSpanCategory.LocalizedLines ends) (Localized ends) :=
  descend (lineMarks ends) ((transport ends).comp (includeMaps (D := category ends) (marked ends)))
    (fun f mark => inverts (D := category ends) (marked ends) _
      (SignatureNativeVaryingSignedSpanCategory.transport_marked ends f mark))

section Fixed

variable (old : P.models.Obj)

private abbrev fixedEnds (side : Bool) := (ends side).family old
private abbrev fixedCategory := SignatureNativeEndpointSpanReedyFunctor.category (fixedEnds ends old)
private abbrev toSpans := SignatureNativeVaryingSpanFixedComparison.includeReedy ends old

def includeFixed : Functor (fixedCategory ends old) (category ends) where
  obj X := ⟨(toSpans ends old).obj X, by
    change Kan Cofibrations.original (joint (readSpan ends (SignatureNativeVaryingSpanFixedComparison.install ends old X.span))).value
    rw [readSpan_install ends old]
    exact X.kan⟩
  map := (toSpans ends old).map
  map_id := (toSpans ends old).map_id
  map_comp := (toSpans ends old).map_comp

def includeLocalizedFixed :
    Functor (SignatureNativeReedySpanLineLocalization.Reedy (fixedEnds ends old)) (Localized ends) :=
  descend (D := fixedCategory ends old) (marks (fixedEnds ends old))
    ((includeFixed ends old).comp (includeMaps (D := category ends) (marked ends)))
    (fun f mark => inverts (D := category ends) (marked ends) _
      ((SignatureNativeVaryingSpanFixedComparison.includeReedy_marked ends old f).mpr mark))

end Fixed

private def strictSpanIso {X Y : JointSpan ends} (same : X.span = Y.span) :
    Σ f : (category ends).Hom X Y, Inverse (E := category ends) f := by
  cases X with
  | mk X xfill =>
    cases Y with
    | mk Y yfill =>
      change X = Y at same
      cases same
      exact ⟨(spans ends).id X, ⟨(spans ends).id X, (spans ends).id_then _, (spans ends).id_then _⟩⟩

private def localizedSpanIso {X Y : JointSpan ends} (same : X.span = Y.span) :
    Σ f : (Localized ends).Hom X Y, Inverse (E := Localized ends) f :=
  let original := strictSpanIso ends same
  let graphs := includeMaps (D := category ends) (marked ends)
  ⟨graphs.map original.1, mapInverse graphs original.2⟩

/-- Every jointly fibrant varying span is equivalent to a transported
    line in the marked localization of jointly fibrant varying spans. -/
def essentialImage (X : JointSpan ends) :
    Σ L : Model ends, Σ f : (Localized ends).Hom X ((localizedTransport ends).obj L),
      Inverse (E := Localized ends) f := by
  let old := X.span.middle.old
  let original : ReedySpan (fixedEnds ends old) := ⟨readSpan ends X.span, X.kan⟩
  let comparison := SignatureNativeReedySpanLineLocalization.equivalence (fixedEnds ends old)
  let L := SignatureNativeCodeLineFixedFibre.install ends old (comparison.forward.obj original)
  let enter := includeLocalizedFixed ends old
  let before := localizedSpanIso ends (X := X) (Y := enter.obj original) (install_readSpan ends X.span).symm
  let compare := enter.map (comparison.unit.component original)
  let after := localizedSpanIso ends (X := enter.obj (comparison.backward.obj (comparison.forward.obj original)))
    (Y := (localizedTransport ends).obj L) (install_transport ends old (comparison.forward.obj original))
  exact ⟨L, (Localized ends).thenDo before.1 ((Localized ends).thenDo compare after.1),
    composeInverse before.2 (composeInverse (mapInverse enter (comparison.unitInverse original)) after.2)⟩

end
end NatCubical.Glue.Sections.SignatureNativeVaryingReedySpans
