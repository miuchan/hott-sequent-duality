import CubicalSignatureNativeEndpointSpanFibreInvariant
import CubicalSignatureNativeMarkedSpanGlueRealization
import CubicalSignatureNativeNonSingletonEndpointUniformExample

namespace NatCubical.Glue.Sections.SignatureNativeDiagonalSpanObstruction

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model category hypercovers)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeCodeLineTransportSpans (clock clock_endpoint)
open SignatureNativeFixedCodeLineTransport (Line EndpointSpan transportSpan include_trajectory)
open SignatureNativeNonSingletonEndpointUniformExample (labels different_labels)
open SignatureNativeLinePathSpans (trajectory name trajectory_name)
open SignatureNativeEndpointSpanHypercovers (marks)
open SignatureNativeEndpointSpanFibreInvariant (Realizes Localized ofArrow)
open SignatureNativeMarkedSpanGlueRealization (realize comparison)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths)
open BrownMappingPathFibration (relativeEnds relativeEndsMap relativeEndsKan RelativeEnds)
open GuardedCarrierReflection.Localization (includeMaps)
open RoofLocalization (Inverse)

noncomputable section

variable {A : Context.{0}}

abbrev ends (A : Context.{0}) : Bool → Model A := fun _ => labels A

def vertex (parameter : A.At 0) (label : Bool) : (labels A).family.total.At 0 :=
  ⟨parameter, fun _ => label⟩

/-- Both identity legs of this diagonal span are originally marked. -/
def diagonal (A : Context.{0}) : EndpointSpan (ends A) :=
  ⟨labels A, fun _ => (category A).id (labels A), fun _ => (hypercovers A).identities _⟩

theorem diagonal_fibre_empty (parameter : A.At 0) : ¬ Realizes (vertex parameter) (diagonal A) := by
  rintro ⟨probe, reads⟩
  exact different_labels parameter ((reads false).symm.trans (reads true))

private def step (point : (labels A).family.total.At 0) (label : Bool) : (labels A).family.total.At 1 :=
  ⟨A.restrict point.1 CubeSub.weaken, fun value => if value 0 then label else point.2 Fin.elim0⟩

private theorem step_lower (point : (labels A).family.total.At 0) (label : Bool) :
    (labels A).family.total.restrict (step point label) (CubeSub.close false) = point := by
  apply Sigma.ext (restrict_weaken_close A point.1 false)
  apply heq_of_eq
  funext value
  change point.2 Fin.elim0 = point.2 value
  exact congrArg point.2 (funext fun name => name.elim0)

private theorem step_upper (point : (labels A).family.total.At 0) (label : Bool) :
    (labels A).family.total.restrict (step point label) (CubeSub.close true) = vertex point.1 label :=
  Sigma.ext (restrict_weaken_close A point.1 true) (heq_of_eq (funext fun _ => rfl))

variable (X : Line (ends A))

private abbrev span := transportSpan (ends A) X
private abbrev family := X.whole.family.total
private abbrev joint := relativeEnds X.whole.family.projection
private abbrev evaluate := relativeEndsMap X.whole.family.projection

private abbrev liftAt := trajectory (clock A) X.whole

private def initial (parameter : A.At 0) : (span X).apex.family.total.At 0 :=
  (Classical.choice ((span X).cover false)).contractedFibres.centre.apply (vertex parameter false)

private theorem initial_base (parameter : A.At 0) : (initial X parameter).1 = parameter :=
  (((span X).leg false).over (initial X parameter)).symm.trans
    (congrArg Sigma.fst ((Classical.choice ((span X).cover false)).contractedFibres.sectionAt (vertex parameter false)))

private abbrev readEnd (parameter : A.At 0) (side : Bool) := ((span X).leg side).value.apply (initial X parameter)

private theorem endpoint_base (parameter : A.At 0) (side : Bool) : (readEnd X parameter side).1 = parameter :=
  (((span X).leg side).over (initial X parameter)).trans (initial_base X parameter)

private def baseSquare (parameter : A.At 0) : (Cylinder A).At 2 :=
  (Cylinder A).restrict ((clock A).line parameter) (CubeSub.weaken : CubeSub 0 1).lift

private theorem baseSquare_end (parameter : A.At 0) (side : Bool) :
    (Cylinder A).restrict (baseSquare parameter) (CubeSub.close side) =
      (endpointMap A side).apply (A.restrict parameter CubeSub.weaken) :=
  (Box.end_restrict ((clock A).line parameter) (CubeSub.weaken : CubeSub 0 1) side).symm.trans
    ((congrArg ((Cylinder A).restrict · CubeSub.weaken)
      (congrArg (fun f => f.apply parameter) (clock_endpoint A side))).trans
        ((endpointMap A side).natural parameter CubeSub.weaken))

private def moveEndpoints (parameter : A.At 0) : (joint X).At 1 :=
  ⟨baseSquare parameter, fun side => (X.include side).value.apply (step (readEnd X parameter side) side), fun side =>
    ((X.include side).over _).trans
      ((congrArg (fun p => (endpointMap A side).apply (A.restrict p CubeSub.weaken)) (endpoint_base X parameter side)).trans
        (baseSquare_end parameter side).symm)⟩

private theorem square_exterior_end (parameter : A.At 0) (side : Bool) :
    (Cylinder A).restrict (baseSquare parameter) (CubeSub.close side : CubeSub 1 0).lift = (clock A).line parameter := by
  unfold baseSquare
  rw [(Cylinder A).compose, CubeSub.lift_compose, weaken_close, cube_lift_identity, (Cylinder A).identity]

private theorem moveEndpoints_lower (parameter : A.At 0) :
    (evaluate X).apply ((liftAt X).apply (initial X parameter)) =
      (joint X).restrict (moveEndpoints X parameter) (CubeSub.close false) := by
  apply RelativeEnds.ext
  · exact (congrArg (clock A).line (initial_base X parameter)).trans (square_exterior_end parameter false).symm
  · funext side
    exact (include_trajectory (ends A) X side (initial X parameter)).symm.trans
      ((congrArg (X.include side).value.apply (step_lower (readEnd X parameter side) side).symm).trans
        (((X.include side).value.natural _ (CubeSub.close false))).symm)

private def box (parameter : A.At 0) : Box (evaluate X) 0 where
  parameter := moveEndpoints X parameter
  extent := Extent.empty 0
  cap := (liftAt X).apply (initial X parameter)
  side := ⟨fun _ shown => (Extent.empty_elim shown).elim,
    fun _ _ shown _ => (Extent.empty_elim shown).elim, fun _ shown _ => (Extent.empty_elim shown).elim⟩
  capAt := moveEndpoints_lower X parameter
  sideAt _ shown := (Extent.empty_elim shown).elim
  lower _ shown := (Extent.empty_elim shown).elim

private def filler (parameter : A.At 0) : (paths (family X)).At 0 :=
  (relativeEndsKan X.whole.family.projection X.whole.kan).compose (box X parameter) (Extent.empty_allowed 0)

private theorem filler_matches (parameter : A.At 0) :
    (evaluate X).apply (filler X parameter) = (joint X).restrict (moveEndpoints X parameter) (CubeSub.close true) :=
  (relativeEndsKan X.whole.family.projection X.whole.kan).atUpper (box X parameter) (Extent.empty_allowed 0)

private theorem filler_over (parameter : A.At 0) :
    (filler X parameter).1 = (clock A).line parameter :=
  (congrArg (fun value : (joint X).At 0 => value.named) (filler_matches X parameter)).trans
    (square_exterior_end parameter true)

private theorem filler_signed (parameter : A.At 0) (side : Bool) :
    (family X).restrict (filler X parameter) (CubeSub.close side) = (X.include side).value.apply (vertex parameter side) :=
  (congrArg (fun value : (joint X).At 0 => value.point side) (filler_matches X parameter)).trans
    (((X.include side).value.natural _ (CubeSub.close true)).trans
      (congrArg (X.include side).value.apply ((step_upper _ side).trans
        (congrArg (vertex · side) (endpoint_base X parameter side)))))

/-- Every line with Boolean vertex tables at both ends contains a
    whole trajectory from the false vertex to the true one. The
    actual joint endpoint Kan fibration lifts the two endpoint paths. -/
theorem transport_fibre_inhabited (parameter : A.At 0) : Realizes (vertex parameter) (span X) := by
  let probe := name (clock A) X.whole parameter (filler X parameter) (filler_over X parameter)
  refine ⟨probe, fun side => X.include_injective side ?_⟩
  exact (include_trajectory (ends A) X side probe).trans
    ((congrArg ((family X).restrict · (CubeSub.close side))
      (trajectory_name (clock A) X.whole parameter (filler X parameter) (filler_over X parameter))).trans
        (filler_signed X parameter side))

/-- No span transported from such a line admits a morphism back to
    the diagonal in the actual apex-uniform localization. -/
theorem no_localized_return (parameter : A.At 0) :
    ¬ Nonempty ((Localized (ends A)).Hom (span X) (diagonal A)) := by
  rintro ⟨arrow⟩
  exact diagonal_fibre_empty parameter (ofArrow (vertex parameter) arrow (transport_fibre_inhabited X parameter))

/-- The canonical span-to-Glue-to-transport comparison of the
    diagonal itself cannot acquire an inverse at the original marks. -/
theorem glueRoundTrip_not_invertible (parameter : A.At 0) :
    ¬ Nonempty (Inverse (E := Localized (ends A))
      ((includeMaps (D := SignatureNativeFixedCodeLineTransport.spans (ends A)) marks).map
        (comparison (diagonal A)))) := by
  rintro ⟨inverse⟩
  exact no_localized_return (realize (diagonal A)) parameter ⟨inverse.inv⟩

end
end NatCubical.Glue.Sections.SignatureNativeDiagonalSpanObstruction
