import CubicalSignatureNativeVaryingMarkedTransportRows
import CubicalSignatureNativeMarkedTransportRowLifts
import CubicalSignatureMarkedRoofOverComma

namespace NatCubical.Glue.Sections.SignatureNativeCoarseSpanDenominatorLifts

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativeVaryingReedySpans (JointSpan)
open SignatureNativeVaryingMarkedTransportRows (spanMarks)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills earlierSpan)
open SignatureCocycleNerveInitiality (constant)
open SignatureMarkedRowCartesianLifts (transformation_ext)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open RoofNerves

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  (X : JointSpan ends) (fills : RelativeEndpointFills ends)

private abbrev spans := SignatureNativeVaryingReedySpans.category ends
abbrev denominators := SignatureMarkedRoofOverComma.category (spanMarks ends).weak X
abbrev oldApex := SignatureMarkedRoofOverComma.forget (spanMarks ends).weak X

private abbrev destination := constant (denominators X) (spans (ends := ends)) X
private abbrev earlier := earlierSpan ends
private abbrev earlierApex := (oldApex X).comp earlier

private def original : Transformation (oldApex X) (destination X) where
  component r := r.name
  natural f := f.property.trans (spans.then_id _).symm

private def change : Transformation (earlierApex X) ((destination X).comp earlier) where
  component r := r.name.middle.old
  natural {r _s} f := (congrArg (fun a : spans.Hom r.apex X => a.middle.old) f.property).trans
    ((P.models.then_id _).symm.trans (congrArg (P.models.thenDo r.name.middle.old) (earlier.map_id X).symm))

private abbrev chosen (r : (denominators X).Obj) :=
  SignatureNativeMarkedTransportRowLifts.spanLift ends X r.name.middle.old (fills _ r.marked) r.marked

/-- The mixed endpoint pullbacks of the fixed receiving span are
    strictly functorial along all earlier denominator refinements. -/
def reindex : Functor (denominators X) (spans (ends := ends)) :=
  SignatureMarkedRowCartesianLifts.diagram earlier (destination X) (earlierApex X) (change X) (chosen X fills)

theorem reindex_earlier {r s : (denominators X).Obj} (f : (denominators X).Hom r s) :
    ((reindex X fills).map f).middle.old = f.val.middle.old :=
  SignatureMarkedRowCartesianLifts.arrow_base earlier (destination X) (earlierApex X) (change X) (chosen X fills) f

def toTarget : Transformation (reindex X fills) (destination X) :=
  SignatureMarkedRowCartesianLifts.project earlier (destination X) (earlierApex X) (change X) (chosen X fills)

theorem toTarget_marked (r : (denominators X).Obj) :
    SignatureNativeVaryingSignedSpanCategory.Marked ends ((toTarget X fills).component r) :=
  SignatureNativeMarkedTransportRowLifts.spanLift_marked ends X _ _ r.marked

private def identityEarlier : Transformation (earlierApex X) (earlierApex X) where
  component r := P.models.id r.apex.span.middle.old
  natural _ := (P.models.then_id _).trans (P.models.id_then _).symm

/-- The vertical factorizations through the chosen mixed pullbacks
    form a strict transformation on the actual denominator category. -/
def factorNaturally : Transformation (oldApex X) (reindex X fills) :=
  SignatureMarkedRowCartesianLifts.factor earlier (destination X) (earlierApex X) (change X) (chosen X fills)
    rfl (identityEarlier X) (original X) (fun r => (P.models.id_then r.name.middle.old).symm)

theorem factor_earlier (r : (denominators X).Obj) :
    ((factorNaturally X fills).component r).middle.old = P.models.id r.apex.span.middle.old :=
  SignatureMarkedRowCartesianLifts.factor_base earlier (destination X) (earlierApex X) (change X) (chosen X fills)
    rfl (identityEarlier X) (original X) (fun r => (P.models.id_then r.name.middle.old).symm) r

theorem factor_projects (r : (denominators X).Obj) :
    spans.thenDo ((factorNaturally X fills).component r) ((toTarget X fills).component r) = r.name :=
  SignatureMarkedRowCartesianLifts.factor_project earlier (destination X) (earlierApex X) (change X) (chosen X fills)
    rfl (identityEarlier X) (original X) (fun r => (P.models.id_then r.name.middle.old).symm) r

end
end NatCubical.Glue.Sections.SignatureNativeCoarseSpanDenominatorLifts
