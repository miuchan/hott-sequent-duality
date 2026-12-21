import CubicalSignatureNativeCoarseLineRoofReplacement
import CubicalSignatureNativeCoarseSpanRoofReplacement
import CubicalSignatureNativeCoarseRoofTransportEquivalence
import CubicalSignatureNativeCheckedEndpointMatchingUniform
import CubicalSignatureSimplicialIteratedPathComparison

namespace NatCubical.Glue.Sections.SignatureNativeOriginalRoofComparison

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model)
open SignatureNativeVaryingReedySpans (transport)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection
open OperationalHypercovers (Cocycle)
open SignatureGraphRoofPostcomparison (render)
open SignatureMarkedRoofReplacement (includeOriginal)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialKanHomotopyCategory (completeMap)
open SignatureSimplicialRealizedHomotopyInverse (HomotopyInverse)
open SignatureSimplicialIteratedPathComparison (Endpoints)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  (X Y : Model ends)

private abbrev lineOriginal := SignatureNativeMarkedTransportRowLifts.lineMarks ends
private abbrev spanOriginal := SignatureNativeMarkedTransportRowLifts.spanMarks ends
private abbrev lineCoarse := SignatureNativeVaryingMarkedTransportRows.lineMarks ends
private abbrev spanCoarse := SignatureNativeVaryingMarkedTransportRows.spanMarks ends

/-- Transport acts on the actual strict roof category for the original
    relative line and span marks. -/
def compare := render (transport ends) (lineOriginal (ends := ends)).weak (spanOriginal (ends := ends)).weak
  (SignatureNativeVaryingSignedSpanCategory.transport_marked ends) X Y

/-- Postcomposition with an arbitrary strict line arrow commutes
    with the original marked roof comparison on the nose. -/
theorem compare_post {Z : Model ends} (arrow : (SignatureNativeMarkedTransportRowLifts.lines ends).Hom Y Z) :
    (SignatureMarkedRoofTargetChange.post (lineOriginal (ends := ends)).weak X arrow).comp (compare X Z) =
      (compare X Y).comp (SignatureMarkedRoofTargetChange.post (spanOriginal (ends := ends)).weak
        ((transport ends).obj X) ((transport ends).map arrow)) :=
  SignatureGraphRoofPostcomparison.render_post (transport ends) (lineOriginal (ends := ends)).weak
    (spanOriginal (ends := ends)).weak (SignatureNativeVaryingSignedSpanCategory.transport_marked ends) X arrow

private abbrev widenLine := includeOriginal (W := lineOriginal (ends := ends)) (V := lineCoarse (ends := ends))
  (X := X) Y (fun _ mark => mark.1)

/-- Retain the full original span diagrams and widen their left mark
    to the earlier mark. -/
def widenSpan := includeOriginal (W := spanOriginal (ends := ends)) (V := spanCoarse (ends := ends))
  (X := (transport ends).obj X) ((transport ends).obj Y) (fun _ mark => mark.1)

private abbrev coarse := SignatureNativeCoarseRoofTransportEquivalence.compare X Y

/-- A tower of named endpoints in the original line roof nerve. -/
abbrev LineNames (n : Nat) := Endpoints (Simplicial.nerve
  (Cocycle.category.{u+1,u+1} (D := SignatureNativeMarkedTransportRowLifts.lines ends)
    (lineOriginal (ends := ends)).weak X Y)) n

/-- Transport and enlargement of the marking commute on strict roofs. -/
theorem transport_widen : (compare X Y).comp (widenSpan X Y) = (widenLine X Y).comp (coarse X Y) :=
  Functor.ext_pointwise (fun _ => rfl) (fun _ => HEq.rfl)

/-- The original signed line roof realizes the coarse span roof,
    through its actual transport, at every pair of line endpoints. -/
def toCoarseInverse (fills : RelativeEndpointFills ends) :
    Inverse (nativeRealization.nerveFunctor.map ((compare X Y).comp (widenSpan X Y))) := by
  let R := nativeRealization.nerveFunctor
  let line := SignatureNativeCoarseLineRoofReplacement.realizedInverse X fills Y
  let span := SignatureNativeCoarseRoofTransportEquivalence.realizedInverse X Y
  exact ((R.map_comp (widenLine X Y) (coarse X Y)).symm.trans
    (congrArg R.map (transport_widen X Y).symm)) ▸ composeInverse line span

/-- The preceding comparison has a simplicial homotopy inverse after
    the actual horn completion, with both homotopies in every degree. -/
def toCoarseHomotopyInverse (fills : RelativeEndpointFills ends) {n : Nat}
    (names : LineNames X Y n) :
    HomotopyInverse (completeMap (SignatureSimplicialIteratedPathComparison.compare names
      (Simplicial.nerveMap ((compare X Y).comp (widenSpan X Y)))).map) :=
  SignatureSimplicialIteratedPathComparison.homotopyInverse names _ (toCoarseInverse X Y fills)

/-- The actual strict roof transport is a realized equivalence for
    the original relative marks at both ends. -/
def realizedInverse (fills : RelativeEndpointFills ends) :
    Inverse (nativeRealization.nerveFunctor.map (compare X Y)) :=
  let R := nativeRealization.nerveFunctor
  let K := SignatureSimplicialKanHomotopyCategory.category
  let g := R.map ((compare X Y).comp (widenSpan X Y))
  let span : Inverse (R.map (widenSpan X Y)) :=
    SignatureNativeCoarseSpanRoofReplacement.realizedInverse ((transport ends).obj X) fills ((transport ends).obj Y)
  InvertibleSquare.top ((R.map_comp (compare X Y) (widenSpan X Y)).symm.trans (K.id_then g).symm)
    ⟨K.id _, K.id_then _, K.id_then _⟩ span (toCoarseInverse X Y fills)

/-- Transport preserves every finite iteration of named path
    spaces of the original roof nerves. Depth zero is the original
    pair of roof nerves with its chosen Kan completions. -/
def homotopyInverse (fills : RelativeEndpointFills ends) {n : Nat} (names : LineNames X Y n) :
    HomotopyInverse (completeMap (SignatureSimplicialIteratedPathComparison.compare names
      (Simplicial.nerveMap (compare X Y))).map) :=
  SignatureSimplicialIteratedPathComparison.homotopyInverse names _ (realizedInverse X Y fills)

section Checked

open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawNamedCodeIdentity (Checked)
open SignatureNativeCheckedEndpointMatchingUniform (Certificate namedEnds)

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {first last : RawTerm}

/-- The checked original signed endpoints supply the relative fills
    for the original-marked roof comparison. -/
def checkedRealizedInverse (head : Checked host site first last)
    (lower : Certificate head.lower.tree) (upper : Certificate head.upper.tree) (A B : Model head.ends) :
    Inverse (nativeRealization.nerveFunctor.map (compare A B)) :=
  realizedInverse A B (fun f mark side => Classical.choice (namedEnds head lower upper side f mark))

end Checked

end
end NatCubical.Glue.Sections.SignatureNativeOriginalRoofComparison
