import CubicalSignatureMarkedDiagramRows
import CubicalSignatureNativeSingletonVaryingSpanTransport
import CubicalSignatureNativePrefixCodeLineUnitPullbacks

namespace NatCubical.Glue.Sections.SignatureNativeSingletonTransportRows

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCylinders (cylinder)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineSingletonRoofs (EndpointSingletons)
open SignatureNativeVaryingReedySpans (transport)
open SignatureNativeSingletonVaryingSpanTransport
  (LineMarked SpanMarked backward backward_marked lineComparison lineComparison_marked spanComparison collapse_marked)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor Inverse)
open SyntacticCwF.Hammock (Marking)
open SignatureSimplicialFibrantReduction (nativeRealization)

universe p u

noncomputable section

variable {B : Context.{u}} (P : Prefix B) {S : Shape P.paths} (ends : Bool → Endpoint S)

def lineMarks : Marking (SignatureNativePrefixCodeLineModels.category ends) where
  weak := LineMarked P ends
  identity X := (P.adjoinUniverse (cylinder S)).identityMarked X.native
  compose first next := (P.adjoinUniverse (cylinder S)).composeMarked first next

def spanMarks : Marking (SignatureNativeVaryingReedySpans.category ends) where
  weak := SpanMarked P ends
  identity X := (P.adjoinUniverse S).identityMarked X.span.middle
  compose first next := (P.adjoinUniverse S).composeMarked first next

/-- The actual transport functor acts on the marked diagram row for
    every horizontal category. Its vertical maps keep the original marks. -/
def row (J : SortCategory.{p,p}) :=
  SignatureMarkedDiagramRows.map J (lineMarks P ends) (spanMarks P ends) (transport ends)
    (fun f mark => SignatureNativeVaryingSignedSpanCategory.transport_marked ends f mark)

theorem row_restrict {I J : SortCategory.{p,p}} (restriction : Functor I J) :
    (row P ends J).comp (SignatureMarkedDiagramRows.restrict J (spanMarks P ends) restriction) =
      (SignatureMarkedDiagramRows.restrict J (lineMarks P ends) restriction).comp (row P ends I) :=
  SignatureMarkedDiagramRows.map_restrict _ _ _ _ _ restriction

variable (fibres : EndpointSingletons P ends)

/-- The original marked diagram rows of the varying transport comparison
    become equivalences after native Kan realization. The inverse is the
    actual canonical line functor applied over the original earlier model. -/
def realizedRow (J : SortCategory.{p,p}) : Inverse (nativeRealization.nerveFunctor.map (row P ends J)) :=
  SignatureMarkedDiagramRows.realizedInverse J (lineMarks P ends) (spanMarks P ends)
    (F := transport ends) (G := backward P ends fibres)
    (fun f mark => SignatureNativeVaryingSignedSpanCategory.transport_marked ends f mark)
    (backward_marked P ends fibres) (lineComparison P ends fibres) (lineComparison_marked P ends fibres)
    (spanComparison P ends fibres) (collapse_marked P ends fibres)

/-- The actual chosen unit endpoint diagrams satisfy the hypothesis
    over any native prefix and any of its evaluated arities. -/
def unitSingletons (S : Shape P.paths) :
    EndpointSingletons P (SignatureNativePrefixCodeLineUnitPullbacks.unitEnds S) :=
  fun _ _ => SignatureNativePrefixExternalPiTerminal.unit _ rfl

def realizedUnitRow (S : Shape P.paths) (J : SortCategory.{p,p}) :
    Inverse (nativeRealization.nerveFunctor.map
      (row P (SignatureNativePrefixCodeLineUnitPullbacks.unitEnds S) J)) :=
  realizedRow P _ (unitSingletons P S) J

end
end NatCubical.Glue.Sections.SignatureNativeSingletonTransportRows
