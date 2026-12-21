import CubicalSignatureNativeJointSpanMatching
import CubicalSignatureNativeCoarseSpanRoofReplacement

namespace NatCubical.Glue.Sections.SignatureNativeJointSpanRoofReplacement

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativeVaryingReedySpans (JointSpan)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills)
open SignatureNativeCoarseSpanDenominatorLifts (denominators toTarget)
open SignatureNativeCoarseSpanRoofReplacement
  (backNatural forwardNatural back_earlier forward_earlier back_marked forward_marked)
open SignatureNativeJointSpanMatching (JointMarked markedOfEarlierIso reindexMarked composeMarked)
open SignatureMarkedRoofReplacement (Replacement includeOriginal)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open RoofNerves
open GuardedCarrierReflection
open SignatureSimplicialFibrantReduction (nativeRealization)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  (X : JointSpan ends) (fills : RelativeEndpointFills ends)

private abbrev category := SignatureNativeVaryingReedySpans.category ends
private abbrev strong := SignatureNativeJointSpanMatching.marks ends
private abbrev original := SignatureNativeMarkedTransportRowLifts.spanMarks ends
private abbrev coarse := SignatureNativeVaryingMarkedTransportRows.spanMarks ends

private def identity (x : P.models.Obj) : Inverse (E := P.models) (P.models.id x) :=
  ⟨_, P.models.id_then _, P.models.id_then _⟩

private theorem backStrong (r : (denominators X).Obj) : JointMarked ((backNatural X fills).component r) :=
  markedOfEarlierIso ((backNatural X fills).component r) ((back_earlier X fills r).symm ▸ identity _)
    (back_marked X fills r)

private theorem forwardStrong (r : (denominators X).Obj) : JointMarked ((forwardNatural X fills).component r) :=
  markedOfEarlierIso ((forwardNatural X fills).component r) ((forward_earlier X fills r).symm ▸ identity _)
    (forward_marked X fills r)

private theorem projectStrong (r : (denominators X).Obj) : JointMarked ((toTarget X fills).component r) :=
  reindexMarked r.name.middle.old (fills r.name.middle.old r.marked) r.marked

/-- The actual synchronized denominator replacement lands in the
    stronger joint marks. Its first two legs lie over earlier
    identities and its remaining mixed reindexing is Cartesian
    over the simultaneous endpoint profile. -/
def replacement : Replacement (strong (ends := ends)) (coarse (ends := ends)) X where
  selected := (SignatureNativeCoarseSpanRoofReplacement.replacement X fills).selected
  back := (SignatureNativeCoarseSpanRoofReplacement.replacement X fills).back
  graph := (SignatureNativeCoarseSpanRoofReplacement.replacement X fills).graph
  to := (SignatureNativeCoarseSpanRoofReplacement.replacement X fills).to
  back_marked := backStrong X fills
  to_marked r := composeMarked _ _ (forwardStrong X fills r) (projectStrong X fills r)
  section_back := (SignatureNativeCoarseSpanRoofReplacement.replacement X fills).section_back
  section_to := (SignatureNativeCoarseSpanRoofReplacement.replacement X fills).section_to

variable (Y : JointSpan ends)

abbrev strongToCoarse :=
  includeOriginal (W := strong (ends := ends)) (V := coarse (ends := ends)) (X := X) Y (fun _ m => m.1.1)

abbrev originalToCoarse :=
  includeOriginal (W := original (ends := ends)) (V := coarse (ends := ends)) (X := X) Y (fun _ m => m.1)

abbrev strongToOriginal :=
  includeOriginal (W := strong (ends := ends)) (V := original (ends := ends)) (X := X) Y (fun _ m => m.1)

/-- The strongly marked span roof nerve and the coarse marked span
    roof nerve have the same realization. -/
def strongToCoarseInverse : Inverse (nativeRealization.nerveFunctor.map (strongToCoarse X Y)) :=
  SignatureMarkedRoofReplacement.realizedInverse (W := strong (ends := ends)) (V := coarse (ends := ends)) (X := X)
    Y (replacement X fills) (fun _ m => m.1.1) nativeRealization

theorem inclusion_reads : (strongToOriginal X Y).comp (originalToCoarse X Y) = strongToCoarse X Y := rfl

/-- Widening the stronger joint marks to the original span marks
    changes neither the realized native roof nerve nor its arbitrary
    strict refinements. -/
def strongToOriginalInverse : Inverse (nativeRealization.nerveFunctor.map (strongToOriginal X Y)) := by
  let R := nativeRealization.nerveFunctor
  let f := strongToOriginal X Y
  let g := originalToCoarse X Y
  let h := strongToCoarse X Y
  let K := SignatureSimplicialKanHomotopyCategory.category
  have square := (R.map_comp f g).symm.trans
    ((congrArg R.map (inclusion_reads X Y)).trans (K.id_then (R.map h)).symm)
  exact InvertibleSquare.top square ⟨K.id _, K.id_then _, K.id_then _⟩
    (SignatureNativeCoarseSpanRoofReplacement.realizedInverse X fills Y) (strongToCoarseInverse X fills Y)

end
end NatCubical.Glue.Sections.SignatureNativeJointSpanRoofReplacement
