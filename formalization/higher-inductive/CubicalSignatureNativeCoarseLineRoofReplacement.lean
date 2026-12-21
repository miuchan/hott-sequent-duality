import CubicalSignatureNativeVaryingMarkedTransportRows
import CubicalSignatureNativeMarkedTransportRowLifts
import CubicalSignatureMarkedRoofReplacement
import CubicalSignatureDiagramPathPullback
import CubicalSignatureNativeVerticalPathReplacementMark
import CubicalSignatureNativeVaryingSignedPathSection

namespace NatCubical.Glue.Sections.SignatureNativeCoarseLineRoofReplacement

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model)
open SignatureNativeVaryingMarkedTransportRows (lineMarks)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills earlierLine)
open SignatureCocycleNerveInitiality (constant)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureNativeSignedPathEvaluationPullback (choose evaluation)
open SignatureNativeVaryingSignedPathFunctor (paths)
open SignatureNativeVaryingSignedPathSection (sectionMap section_evaluation)
open SignatureSimplicialFibrantReduction (nativeRealization)
open RoofNerves

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  (X : Model ends) (fills : RelativeEndpointFills ends)

private abbrev lines := SignatureNativePrefixCodeLineModels.category ends
private abbrev denominators := SignatureMarkedRoofOverComma.category (lineMarks ends).weak X
private abbrev oldApex := SignatureMarkedRoofOverComma.forget (lineMarks ends).weak X

private abbrev destination := constant (denominators X) (lines (ends := ends)) X
private abbrev earlier := earlierLine ends
private abbrev earlierApex := (oldApex X).comp earlier

private def original : Transformation (oldApex X) (destination X) where
  component r := r.name
  natural f := f.property.trans (lines.then_id _).symm

private def change : Transformation (earlierApex X) ((destination X).comp earlier) where
  component r := r.name.native.old
  natural {r _s} f := (congrArg (fun a : lines.Hom r.apex X => a.native.old) f.property).trans
    ((P.models.then_id _).symm.trans (congrArg (P.models.thenDo r.name.native.old) (earlier.map_id X).symm))

private abbrev chosen (r : (denominators X).Obj) :=
  SignatureNativeMarkedTransportRowLifts.lineLift ends X r.name.native.old (fills _ r.marked)

/-- The signed table pullbacks of the fixed receiving line are
    strictly functorial along all earlier denominator refinements. -/
private def reindex : Functor (denominators X) (lines (ends := ends)) :=
  SignatureMarkedRowCartesianLifts.diagram earlier (destination X) (earlierApex X) (change X) (chosen X fills)

private def toTarget : Transformation (reindex X fills) (destination X) :=
  SignatureMarkedRowCartesianLifts.project earlier (destination X) (earlierApex X) (change X) (chosen X fills)

private theorem toTarget_marked (r : (denominators X).Obj) :
    SignatureNativeMixedCodeLineExtension.Marked P ends ((toTarget X fills).component r) :=
  SignatureNativeMarkedTransportRowLifts.lineLift_marked ends X _ _ r.marked

private def identityEarlier : Transformation (earlierApex X) (earlierApex X) where
  component r := P.models.id r.apex.old
  natural _ := (P.models.then_id _).trans (P.models.id_then _).symm

/-- The vertical factorizations through the chosen signed table pullbacks
    form a strict transformation on the actual denominator category. -/
private def factorNaturally : Transformation (oldApex X) (reindex X fills) :=
  SignatureMarkedRowCartesianLifts.factor earlier (destination X) (earlierApex X) (change X) (chosen X fills)
    rfl (identityEarlier X) (original X) (fun r => (P.models.id_then r.name.native.old).symm)

private theorem factor_earlier (r : (denominators X).Obj) :
    ((factorNaturally X fills).component r).native.old = P.models.id r.apex.old :=
  SignatureMarkedRowCartesianLifts.factor_base earlier (destination X) (earlierApex X) (change X) (chosen X fills)
    rfl (identityEarlier X) (original X) (fun r => (P.models.id_then r.name.native.old).symm) r

private theorem factor_projects (r : (denominators X).Obj) :
    lines.thenDo ((factorNaturally X fills).component r) ((toTarget X fills).component r) = r.name :=
  SignatureMarkedRowCartesianLifts.factor_project earlier (destination X) (earlierApex X) (change X) (chosen X fills)
    rfl (identityEarlier X) (original X) (fun r => (P.models.id_then r.name.native.old).symm) r

private abbrev originalMarks := SignatureNativeMarkedTransportRowLifts.lineMarks ends

private abbrev selected (r : (denominators X).Obj) := choose ((factorNaturally X fills).component r) false
private abbrev chosenPath (r : (denominators X).Obj) := (selected X fills r).line

private abbrev diagram := SignatureDiagramPathPullback.diagram (paths ends) (evaluation ends false)
  (factorNaturally X fills) (chosenPath X fills)
private abbrev back := SignatureDiagramPathPullback.back (paths ends) (evaluation ends false)
  (factorNaturally X fills) (chosenPath X fills)
private abbrev forward := SignatureDiagramPathPullback.forward (paths ends) (evaluation ends false) (evaluation ends true)
  (factorNaturally X fills) (chosenPath X fills)
private abbrev graph := SignatureDiagramPathPullback.graph (paths ends) (evaluation ends false)
  (factorNaturally X fills) (chosenPath X fills) (sectionMap ends) (fun Z => section_evaluation ends Z false)

/-- Original marked line roofs admit a natural replacement of every
    coarsely marked denominator. Its two projections have their
    original relative matching fillers and the graph keeps both
    strict triangles of every roof. -/
def replacement : SignatureMarkedRoofReplacement.Replacement (originalMarks (ends := ends)) (lineMarks ends) X where
  selected := diagram X fills
  back := back X fills
  graph := graph X fills
  to := compose (forward X fills) (toTarget X fills)
  back_marked r := (selected X fills r).leftMarked
  to_marked r := (originalMarks (ends := ends)).compose
    (SignatureNativeVerticalPathReplacementMark.upper_marked ((factorNaturally X fills).component r)
      rfl (heq_of_eq (factor_earlier X fills r))) (toTarget_marked X fills r)
  section_back r := SignatureDiagramPathPullback.graph_back (paths ends) (evaluation ends false)
    (factorNaturally X fills) (chosenPath X fills) (sectionMap ends) (fun Z => section_evaluation ends Z false) r
  section_to r := (lines.assoc _ _ _).symm.trans
    ((congrArg (fun m => lines.thenDo m ((toTarget X fills).component r))
      (SignatureDiagramPathPullback.graph_forward (paths ends) (evaluation ends false) (evaluation ends true)
        (factorNaturally X fills) (chosenPath X fills) (sectionMap ends) (fun Z => section_evaluation ends Z false)
        (fun Z => section_evaluation ends Z true) r)).trans (factor_projects X fills r))

set_option maxHeartbeats 450000 in
/-- The inclusion of original line roofs into the coarse line roofs
    is itself a native realized equivalence for every pair of objects. -/
def realizedInverse (Y : Model ends) : Inverse (nativeRealization.nerveFunctor.map
    (SignatureMarkedRoofReplacement.includeOriginal (W := originalMarks (ends := ends)) (V := lineMarks ends)
      (X := X) Y (fun _ mark => mark.1))) :=
  SignatureMarkedRoofReplacement.realizedInverse (W := originalMarks (ends := ends)) (V := lineMarks ends)
    (X := X) Y (replacement X fills) (fun _ mark => mark.1) nativeRealization

end
end NatCubical.Glue.Sections.SignatureNativeCoarseLineRoofReplacement
