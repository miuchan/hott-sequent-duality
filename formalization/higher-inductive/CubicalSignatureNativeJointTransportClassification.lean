import CubicalSignatureNativeAllOrdinalTransportRows
import CubicalSignatureNativeTransportJointUniform
import CubicalSignatureNativeVaryingLineRowCofinality
import CubicalSignatureNativeCoarseSpanClassificationReplacement
import CubicalSignatureNativeCartesianEndpointJointMarks

namespace NatCubical.Glue.Sections.SignatureNativeJointTransportClassification

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativeVaryingReedySpans (transport)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills)
open SignatureNativeCartesianEndpointJointMarks (EndpointCartesian)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection RoofNerves
open SignatureSimplicialRealization (Simplicial Bisimplicial)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SyntacticCwF.Hammock (Marking)
open SyntacticCwF.Hammock.MarkedClassificationReplacement (classification)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S)

abbrev originalLineMarks := SignatureNativeMarkedTransportRowLifts.lineMarks ends
abbrev originalSpanMarks := SignatureNativeMarkedTransportRowLifts.spanMarks ends
abbrev jointSpanMarks := SignatureNativeJointSpanMatching.marks ends

private theorem keepJoint {X Y : SignatureNativePrefixCodeLineModels.Model ends}
    (f : SignatureNativePrefixCodeLineModels.Arrow X Y) (marked : (originalLineMarks ends).weak f) :
    (jointSpanMarks ends).weak ((transport ends).map f) :=
  SignatureNativeTransportJointUniform.marked f marked

abbrev onRows (n : Nat) :=
  SignatureMarkedDiagramRows.map (Nerve.ordinal n) (originalLineMarks ends) (jointSpanMarks ends) (transport ends) (keepJoint ends)

/-- The actual transport of original signed lines into jointly
marked varying Reedy spans, in all the original ordinal directions. -/
def comparison : Bisimplicial.Map (classification (originalLineMarks ends)) (classification (jointSpanMarks ends)) where
  row n := Simplicial.nerveMap (onRows ends n)
  natural shape := congrArg Simplicial.nerveMap
    ((SignatureMarkedDiagramRows.map_restrict _ _ _ (transport ends) (keepJoint ends) shape.functor).symm)

private theorem square (n : Nat) :
    (onRows ends n).comp (SignatureMarkedDiagramRows.map (Nerve.ordinal n) (jointSpanMarks ends)
      (SignatureNativeVaryingMarkedTransportRows.spanMarks ends) (Nerve.identity _) (fun _ h => h.1.1)) =
    (SignatureMarkedDiagramRows.map (Nerve.ordinal n) (originalLineMarks ends)
      (SignatureNativeVaryingMarkedTransportRows.lineMarks ends) (Nerve.identity _)
      (SignatureNativeVaryingLineRowCofinality.keeps ends)).comp
      (SignatureNativeMarkedTransportRowReduction.onRows ends (Nerve.ordinal n)) := rfl

/-- Each original signed-line row is equivalent after native
realization to the actual jointly marked varying span row. Only the
existing relative endpoint fillers for marked arrows are required. -/
def realizedRow (fills : RelativeEndpointFills ends) (n : Nat) :
    Inverse (nativeRealization.functor.map ((comparison ends).row n)) := by
  let R := nativeRealization.nerveFunctor
  let a := onRows ends n
  let b := SignatureMarkedDiagramRows.map (Nerve.ordinal n) (jointSpanMarks ends)
      (SignatureNativeVaryingMarkedTransportRows.spanMarks ends) (Nerve.identity _) (fun _ h => h.1.1)
  let c := SignatureMarkedDiagramRows.map (Nerve.ordinal n) (originalLineMarks ends)
      (SignatureNativeVaryingMarkedTransportRows.lineMarks ends) (Nerve.identity _)
      (SignatureNativeVaryingLineRowCofinality.keeps ends)
  let d := SignatureNativeMarkedTransportRowReduction.onRows ends (Nerve.ordinal n)
  exact InvertibleSquare.top ((R.map_comp a b).symm.trans ((congrArg R.map (square ends n)).trans (R.map_comp c d)))
    (SignatureNativeVaryingLineRowCofinality.rowInverse ends fills (Nerve.ordinal n))
    (SignatureNativeCoarseSpanClassificationReplacement.rowInverse ends fills (Nerve.ordinal n))
    (SignatureNativeAllOrdinalTransportRows.realizedRow ends fills n)

def realizedDiagonal (fills : RelativeEndpointFills ends) :
    Inverse (nativeRealization.functor.map (comparison ends).diagonal) :=
  nativeRealization.rows (comparison ends) (realizedRow ends fills)

private theorem keepOriginal {X Y : SignatureNativePrefixCodeLineModels.Model ends}
    (f : SignatureNativePrefixCodeLineModels.Arrow X Y) (marked : (originalLineMarks ends).weak f) :
    (originalSpanMarks ends).weak ((transport ends).map f) :=
  (keepJoint ends f marked).1

abbrev onOriginalRows (n : Nat) :=
  SignatureMarkedDiagramRows.map (Nerve.ordinal n) (originalLineMarks ends)
    (originalSpanMarks ends) (transport ends) (keepOriginal ends)

/-- The literal transport on the original marked signed lines and
the original total-relative span marks. -/
def originalComparison : Bisimplicial.Map
    (classification (originalLineMarks ends)) (classification (originalSpanMarks ends)) where
  row n := Simplicial.nerveMap (onOriginalRows ends n)
  natural shape := congrArg Simplicial.nerveMap
    ((SignatureMarkedDiagramRows.map_restrict _ _ _ (transport ends) (keepOriginal ends) shape.functor).symm)

private theorem originalSquare (n : Nat) :
    (onOriginalRows ends n).comp (SignatureMarkedDiagramRows.map (Nerve.ordinal n) (originalSpanMarks ends)
      (SignatureNativeVaryingMarkedTransportRows.spanMarks ends) (Nerve.identity _) (fun _ h => h.1)) =
    (SignatureMarkedDiagramRows.map (Nerve.ordinal n) (originalLineMarks ends)
      (SignatureNativeVaryingMarkedTransportRows.lineMarks ends) (Nerve.identity _)
      (SignatureNativeVaryingLineRowCofinality.keeps ends)).comp
      (SignatureNativeMarkedTransportRowReduction.onRows ends (Nerve.ordinal n)) := rfl

/-- Cartesian endpoint changes identify the joint and original
relative span marks along the marked earlier arrows. The outcome
is then inversion on the actual original classification rows. -/
def realizedOriginalRow (fills : RelativeEndpointFills ends) (lifts : EndpointCartesian ends) (n : Nat) :
    Inverse (nativeRealization.functor.map ((originalComparison ends).row n)) := by
  let R := nativeRealization.nerveFunctor
  let a := onOriginalRows ends n
  let b := SignatureMarkedDiagramRows.map (Nerve.ordinal n) (originalSpanMarks ends)
      (SignatureNativeVaryingMarkedTransportRows.spanMarks ends) (Nerve.identity _) (fun _ h => h.1)
  let c := SignatureMarkedDiagramRows.map (Nerve.ordinal n) (originalLineMarks ends)
      (SignatureNativeVaryingMarkedTransportRows.lineMarks ends) (Nerve.identity _)
      (SignatureNativeVaryingLineRowCofinality.keeps ends)
  let d := SignatureNativeMarkedTransportRowReduction.onRows ends (Nerve.ordinal n)
  exact InvertibleSquare.top ((R.map_comp a b).symm.trans
    ((congrArg R.map (originalSquare ends n)).trans (R.map_comp c d)))
    (SignatureNativeVaryingLineRowCofinality.rowInverse ends fills (Nerve.ordinal n))
    (SignatureNativeCartesianEndpointJointMarks.rowInverse ends fills lifts n)
    (SignatureNativeAllOrdinalTransportRows.realizedRow ends fills n)

def realizedOriginalDiagonal (fills : RelativeEndpointFills ends) (lifts : EndpointCartesian ends) :
    Inverse (nativeRealization.functor.map (originalComparison ends).diagonal) :=
  nativeRealization.rows (originalComparison ends) (realizedOriginalRow ends fills lifts)

end
end NatCubical.Glue.Sections.SignatureNativeJointTransportClassification
