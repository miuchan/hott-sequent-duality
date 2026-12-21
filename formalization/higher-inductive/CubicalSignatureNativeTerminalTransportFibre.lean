import CubicalSignatureNativeStrictFibreCharts
import CubicalSignatureStrictRowFibreMarking
import CubicalSignatureTerminalMarkedRow

namespace NatCubical.Glue.Sections.SignatureNativeTerminalTransportFibre

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativeCodeLineTableMatching (matching)
open SignatureNativeVaryingReedySpans (transport)
open SignatureNativeMarkedSpanReindexing
  (relativeObject relativeProject relativeFactor relativeFactor_earlier relativeFactor_reads relativeFactor_unique)
open SignatureNativeMarkedTransportRowLifts
  (RelativeEndpointFills earlierLine earlierSpan earlierMarks lineLift spanLift)
open SignatureNativeMarkedTransportRowReduction (onRows spanProjection)
open SignatureMarkedRowFibreReduction (onStrictFibre)
open SignatureMarkedRowCartesianLifts (Lift rowProjection pullbackMarking)
open SignatureTerminalMarkedRow (Last terminalComponent terminalChange realizedComparisonOfLast)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection
open SyntacticCwF.Hammock (Marking)
open BrownDenominators (UniformFillers)
open SignatureSimplicialFibrantReduction (nativeRealization)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S)
  (fills : RelativeEndpointFills ends)
  {J : SortCategory.{u+1,u+1}} (old : Functor J P.models) (last : J.Obj)
  (arrive : ∀ i, J.Hom i last) (terminal : ∀ {i}, ∀ a b : J.Hom i last, a = b)
  (marks : ∀ i, P.Marked (old.map (arrive i)))

private abbrev oldMarks := earlierMarks (P := P)
private abbrev q := earlierSpan ends
private abbrev p := (transport ends).comp (q ends)

private def chosenLine (x : (Last (p ends) old last).Obj) (i : J.Obj) :
    Lift (p ends) x.val rfl (terminalComponent (p ends) old last arrive x i) :=
  let base := terminalComponent (p ends) old last arrive x i
  let good := (terminalChange (p ends) oldMarks old last arrive terminal marks x).marked i
  lineLift ends x.val base (fills base good)

private def chosenSpan (x : (Last (q ends) old last).Obj) (i : J.Obj) :
    Lift (q ends) x.val rfl (terminalComponent (q ends) old last arrive x i) :=
  let base := terminalComponent (q ends) old last arrive x i
  let good := (terminalChange (q ends) oldMarks old last arrive terminal marks x).marked i
  spanLift ends x.val base (fills base good) good

/-- A strict earlier horizontal diagram with marked terminal routes
admits the full native transport comparison on its actual strict
classification fibre. The endpoints may be non-Cartesian and the
horizontal diagram arrows need not individually be marked. -/
def realizedFibre : Inverse (nativeRealization.nerveFunctor.map
    (onStrictFibre (spanProjection ends J) (onRows ends J) old)) :=
  realizedComparisonOfLast oldMarks old last arrive terminal marks nativeRealization (q ends) (transport ends)
    (chosenLine ends fills old last arrive terminal marks) (chosenSpan ends fills old last arrive terminal marks)
    (SignatureNativeStrictFibreCharts.fibreInverse ends (old.obj last))

section UnmarkedRoutes

/-- Only the actual relative endpoint matching fillers are required
at terminal routes. Neither absolute endpoint contractibility nor
an original earlier mark on one of these routes is needed. -/
abbrev EndpointTerminalFills :=
  ∀ i side, UniformFillers (over := matching ((ends side).change (old.map (arrive i)))) Cofibrations.original

private def widenEarlier : Marking P.models :=
  ⟨fun _ => True, fun _ => trivial, fun _ _ => trivial⟩

variable (chosen : EndpointTerminalFills ends old last arrive)

private def retagFill {A D V : P.models.Obj} (same : D = V) (e : P.models.Hom A D)
    (has : ∀ side, UniformFillers (over := matching ((ends side).change e)) Cofibrations.original) :
    ∀ side, UniformFillers (over := matching ((ends side).change (same ▸ e))) Cofibrations.original := by
  cases same
  exact has

private def anyLine (x : (Last (p ends) old last).Obj) (i : J.Obj) :
    Lift (p ends) x.val rfl (terminalComponent (p ends) old last arrive x i) :=
  lineLift ends x.val (terminalComponent (p ends) old last arrive x i)
    (retagFill ends x.property.symm (old.map (arrive i)) (chosen i))

/-- A genuine mixed span lift with the exact now possibly unmarked
earlier route. The new object's own signed legs are still marked. -/
def spanLiftRelative {X : P.models.Obj} (Y : SignatureNativeVaryingReedySpans.JointSpan ends)
    (f : P.models.Hom X Y.span.middle.old)
    (relative : ∀ side, UniformFillers (over := matching ((ends side).change f)) Cofibrations.original) :
    Lift (q ends) Y rfl f where
  source := relativeObject Y f relative
  read := rfl
  project := relativeProject Y f relative
  projects := rfl
  factor sourceRead leading g fits := by
    cases sourceRead
    exact relativeFactor Y f relative g leading fits
  factor_base sourceRead leading g fits := by
    cases sourceRead
    exact relativeFactor_earlier Y f relative g leading fits
  factor_project sourceRead leading g fits := by
    cases sourceRead
    exact relativeFactor_reads Y f relative g leading fits
  factor_unique sourceRead leading g fits candidate over reads := by
    cases sourceRead
    exact relativeFactor_unique Y f relative g leading fits candidate over reads

private def anySpan (x : (Last (q ends) old last).Obj) (i : J.Obj) :
    Lift (q ends) x.val rfl (terminalComponent (q ends) old last arrive x i) :=
  spanLiftRelative ends x.val (terminalComponent (q ends) old last arrive x i)
    (retagFill ends x.property.symm (old.map (arrive i)) (chosen i))

private abbrev widerRows :=
  SignatureMarkedDiagramRows.map J (pullbackMarking (p ends) (widenEarlier (P := P)))
    (pullbackMarking (q ends) (widenEarlier (P := P))) (transport ends) (fun _ good => good)

set_option maxHeartbeats 1000000 in
private def wideInverse : Inverse (nativeRealization.nerveFunctor.map
    (onStrictFibre (rowProjection (q ends) widenEarlier J) (widerRows ends (J := J)) old)) :=
  realizedComparisonOfLast widenEarlier old last arrive terminal (fun _ => trivial) nativeRealization (q ends)
    (transport ends) (anyLine ends old last arrive chosen) (anySpan ends old last arrive chosen)
    (SignatureNativeStrictFibreCharts.fibreInverse ends (old.obj last))

set_option maxHeartbeats 1000000 in
/-- The strict comparison holds for arbitrary terminal routes with
the stated relative endpoint fillers, while its vertical arrows
remain those over the original earlier identity. -/
def realizedFibreOfEndpointFills : Inverse (nativeRealization.nerveFunctor.map
    (onStrictFibre (spanProjection ends J) (onRows ends J) old)) := by
  let F := nativeRealization.nerveFunctor
  let actual := onStrictFibre (spanProjection ends J) (onRows ends J) old
  let wide := onStrictFibre (rowProjection (q ends) widenEarlier J) (widerRows ends (J := J)) old
  let a := SignatureStrictRowFibreMarking.remark (p ends) oldMarks widenEarlier old
  let b := SignatureStrictRowFibreMarking.remark (q ends) oldMarks widenEarlier old
  have same : a.comp wide = actual.comp b :=
    SignatureStrictRowFibreMarking.transport_remark oldMarks widenEarlier old (q ends) (transport ends)
  have square := (F.map_comp a wide).symm.trans ((congrArg F.map same).trans (F.map_comp actual b))
  exact InvertibleSquare.top square.symm
    (SignatureStrictRowFibreMarking.realizedInverse (p ends) oldMarks widenEarlier old)
    (SignatureStrictRowFibreMarking.realizedInverse (q ends) oldMarks widenEarlier old)
    (wideInverse ends old last arrive terminal chosen)

end UnmarkedRoutes

end
end NatCubical.Glue.Sections.SignatureNativeTerminalTransportFibre
