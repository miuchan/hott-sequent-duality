import CubicalSignatureNativeSpanToLineCrossing
import CubicalSignatureNativeSpanToLineHomotopy
import CubicalSignatureNativeSignedLineRefinementInverse
import CubicalSignatureNativeReedySpanLocalization
import CubicalSignatureLocalizationTransformations

namespace NatCubical.Glue.Sections.SignatureNativeReedySpanLineLocalization

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model)
open SignatureNativeFixedCodeLineTransport (EndpointSpan SpanMove Line Move spans transportSpan transportMove)
open SignatureNativeMarkedSpanGlueRealization (realize comparison)
open SignatureNativeEndpointSpanReedyReplacement (joint)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan category joint_commutes)
open SignatureNativeSpanToLineEvaluation (toLine toLine_natural toLine_identity)
open SignatureNativeSpanToLineCrossing (back alongHalf fromCrossing fromHalf crossing_eq half_eq constant_eq localized_readback)
open SignatureNativeSpanToLineHomotopy (toLine_homotopy_equal)
open SignatureNativeReedySpanGlueComparison (unit unitInverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse Transformation)
open GuardedCarrierReflection.Localization (descend includeMaps inverts transformation)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A}

private abbrev C (ends : Bool → Model A) := SignatureNativeFixedCodeLineTransport.category ends
private abbrev D (ends : Bool → Model A) := SignatureNativeEndpointSpanReedyFunctor.category ends
private abbrev F (ends : Bool → Model A) := SignatureNativeReedyEndpointSpans.transport ends
private abbrev markC := @SignatureNativeFixedCodeLineHypercovers.marks A ends
private abbrev markD (ends : Bool → Model A) {S T : ReedySpan ends} (f : (D ends).Hom S T) :=
  SignatureNativeReedyEndpointSpans.marks ends f

abbrev Lines (ends : Bool → Model A) := GuardedCarrierReflection.Localization.category (D := C ends) markC
abbrev Reedy (ends : Bool → Model A) := GuardedCarrierReflection.Localization.category (D := D ends) (markD ends)

private abbrev toC (ends : Bool → Model A) := includeMaps (D := C ends) markC
private abbrev toD (ends : Bool → Model A) := includeMaps (D := D ends) (markD ends)

/-- Transport on the original marked localizations of the two categories. -/
def transport (ends : Bool → Model A) : Functor (Lines ends) (Reedy ends) :=
  descend markC ((F ends).comp (toD ends)) (fun f marked =>
    inverts (D := D ends) (markD ends) ((F ends).map f)
      (SignatureNativeFixedCodeLineTransportMarks.transportMove_marked f marked))

private def pre {R S T : EndpointSpan ends} (f : SpanMove ends R S)
    (motion : RelativeMapHomotopy (joint S).value (joint T).value) :
    RelativeMapHomotopy (joint R).value (joint T).value where
  line := fun point => motion.line (f.value.value.apply point)
  lineAt point := (motion.lineAt (f.value.value.apply point)).trans
    (congrArg ((SignatureNativeEndpointSpanReedyReplacement.endpointPair ends).family.total.restrict · BoundSides.CubeSub.weaken)
      (congrArg (fun map => map.value.apply point) (joint_commutes f)))
  natural point sub := (motion.natural (f.value.value.apply point) sub).trans
    (congrArg motion.line (f.value.value.natural point sub))

private theorem pre_end {R S T : EndpointSpan ends} (first : SpanMove ends R S)
    (motion : RelativeMapHomotopy (joint S).value (joint T).value) (side : Bool) (last : SpanMove ends S T)
    (fits : (motion.atEnd side).value = last.value.value) :
    ((pre first motion).atEnd side).value = ((spans ends).thenDo first last).value.value :=
  congrArg first.value.value.thenMap fits

/-- Sampling commutes in the signed localization with the two actual
    vertical homotopies of the span readback, after any strict refinement. -/
theorem realize_readback {R S : EndpointSpan ends} {Y : Line ends} (first : SpanMove ends R S)
    (f : SpanMove ends S (transportSpan ends Y)) :
    (toC ends).map (toLine ((spans ends).thenDo first (back f))) =
      (toC ends).map (toLine ((spans ends).thenDo first f)) := by
  let middle := (spans ends).thenDo first (alongHalf f)
  have left := toLine_homotopy_equal middle ((spans ends).thenDo first (back f))
    (pre first (fromCrossing f)) (pre_end first (fromCrossing f) false (alongHalf f) rfl)
    (pre_end first (fromCrossing f) true (back f) (crossing_eq f))
  have right := toLine_homotopy_equal middle ((spans ends).thenDo first f)
    (pre first (fromHalf f)) (pre_end first (fromHalf f) false (alongHalf f) (half_eq f))
    (pre_end first (fromHalf f) true f (constant_eq f))
  exact left.symm.trans right

private theorem post_realize {S : EndpointSpan ends} {X Y : Line ends} (f : SpanMove ends S (transportSpan ends X))
    (g : Move ends X Y) :
    (Lines ends).thenDo ((toC ends).map (toLine f)) ((toC ends).map g) =
      (toC ends).map (toLine ((spans ends).thenDo f (transportMove ends g))) :=
  ((toC ends).map_comp (toLine f) g).symm.trans (congrArg (toC ends).map (toLine_natural f g).symm)

private def read {S T : ReedySpan ends} (f : (D ends).Hom S T) := toLine ((D ends).thenDo f (unit T))

private theorem read_id (S : ReedySpan ends) : (toC ends).map (read ((D ends).id S)) =
    (Lines ends).id (realize S.span) := by
  let m := toLine (unit S)
  let equiv := SignatureNativeSignedLineRefinementInverse.inverse m
  have idempotent : (Lines ends).thenDo ((toC ends).map m) ((toC ends).map m) = (toC ends).map m :=
    (post_realize (unit S) m).trans
      ((congrArg (fun f => (toC ends).map (toLine f)) ((spans ends).id_then (back (unit S))).symm).trans
        ((realize_readback ((spans ends).id S.span) (unit S)).trans
          (congrArg (fun f => (toC ends).map (toLine f)) ((spans ends).id_then (unit S)))))
  exact (congrArg (fun f => (toC ends).map (toLine f)) ((D ends).id_then (unit S))).trans
    (Inverse.cancel_right equiv (idempotent.trans ((Lines ends).id_then _).symm))

private theorem read_comp {S T U : ReedySpan ends} (f : (D ends).Hom S T) (g : (D ends).Hom T U) :
    (toC ends).map (read ((D ends).thenDo f g)) =
      (Lines ends).thenDo ((toC ends).map (read f)) ((toC ends).map (read g)) := by
  let last := (D ends).thenDo g (unit U)
  let readLast := toLine last
  have steps := (post_realize ((D ends).thenDo f (unit T)) readLast).trans
    ((congrArg (fun arrow => (toC ends).map (toLine arrow))
      ((spans ends).assoc f (unit T) (transportMove ends readLast))).trans (realize_readback f last))
  exact (congrArg (fun arrow => (toC ends).map (toLine arrow)) ((D ends).assoc f g (unit U))).trans steps.symm

private def before (ends : Bool → Model A) : Functor (D ends) (Lines ends) where
  obj S := realize S.span
  map f := (toC ends).map (read f)
  map_id := read_id
  map_comp := read_comp

/-- Glue realization, including its action on arbitrary original
    refinements, descends to the ordinary fixed-endpoint localization. -/
def realization (ends : Bool → Model A) : Functor (Reedy ends) (Lines ends) :=
  descend (markD ends) (before ends) (fun f _ => SignatureNativeSignedLineRefinementInverse.inverse (read f))

private theorem unit_original {S T : ReedySpan ends} (f : (D ends).Hom S T) :
    (Reedy ends).thenDo ((toD ends).map f) ((toD ends).map (unit T)) =
      (Reedy ends).thenDo ((toD ends).map (unit S)) (((realization ends).comp (transport ends)).map ((toD ends).map f)) := by
  let right := (D ends).thenDo f (unit T)
  let m := toLine right
  change (Reedy ends).thenDo ((toD ends).map f) ((toD ends).map (unit T)) =
    (Reedy ends).thenDo ((toD ends).map (unit S)) ((toD ends).map ((F ends).map m))
  exact ((toD ends).map_comp f (unit T)).symm.trans
    ((localized_readback S right).symm.trans ((toD ends).map_comp (unit S) ((F ends).map m)))

private def counitArrow (X : Line ends) : (Lines ends).Hom
    (((transport ends).comp (realization ends)).obj X) X :=
  (toC ends).map (SignatureNativeSignedSpanGlueRoundTrip.comparison X)

private theorem counit_original {X Y : Line ends} (f : Move ends X Y) :
    (Lines ends).thenDo (((transport ends).comp (realization ends)).map ((toC ends).map f)) (counitArrow Y) =
      (Lines ends).thenDo (counitArrow X) ((toC ends).map f) := by
  let first := transportMove ends f
  let last := (spans ends).id (transportSpan ends Y)
  let low := (spans ends).id (transportSpan ends X)
  let m := toLine last
  have left : (Lines ends).thenDo (((transport ends).comp (realization ends)).map ((toC ends).map f)) (counitArrow Y) =
      (Lines ends).thenDo ((toC ends).map (read ((F ends).map f))) ((toC ends).map m) :=
    congrArg ((Lines ends).thenDo ((toC ends).map (read ((F ends).map f))))
      (congrArg (toC ends).map (toLine_identity Y).symm)
  refine left.trans ((post_realize ((spans ends).thenDo first (unit ((F ends).obj Y))) m).trans ?_)
  refine (congrArg (fun arrow => (toC ends).map (toLine arrow))
    ((spans ends).assoc first (unit ((F ends).obj Y)) (transportMove ends m))).trans ?_
  refine (realize_readback first last).trans ?_
  refine (congrArg (fun arrow => (toC ends).map (toLine arrow))
    (((spans ends).then_id first).trans ((spans ends).id_then first).symm)).trans ?_
  exact (post_realize low f).symm.trans
    (congrArg (fun arrow => (Lines ends).thenDo arrow ((toC ends).map f))
      (congrArg (toC ends).map (toLine_identity X)))

/-- The ordinary original marked localizations are equivalent. Both
    natural comparisons use the exact two signed endpoint models. -/
def equivalence (ends : Bool → Model A) : GuardedCarrierReflection.LocalizedEquivalence.Data (Reedy ends) (Lines ends) where
  forward := realization ends
  backward := transport ends
  unit := transformation (C := D ends) (E := Reedy ends) (markD ends)
    (F := RoofNerves.Nerve.identity (Reedy ends)) (G := (realization ends).comp (transport ends))
    (fun S => (toD ends).map (unit S)) (fun f => unit_original f)
  counit := transformation (C := C ends) (E := Lines ends) markC
    (F := (transport ends).comp (realization ends)) (G := RoofNerves.Nerve.identity (Lines ends))
    (fun X => counitArrow X) (fun f => counit_original f)
  unitInverse := unitInverse
  counitInverse X := SignatureNativeSignedLineRefinementInverse.inverse (SignatureNativeSignedSpanGlueRoundTrip.comparison X)

/-- The same transport gives an ordinary equivalence with all spans
    when every strict span refinement is inverted on that side. -/
def equivalenceWithAllSpans (ends : Bool → Model A) : GuardedCarrierReflection.LocalizedEquivalence.Data
    (Lines ends) (SignatureNativeReedySpanLocalization.allLocalized ends) :=
  let current := equivalence ends
  let reverse : GuardedCarrierReflection.LocalizedEquivalence.Data (Lines ends) (Reedy ends) :=
    { forward := current.backward
      backward := current.forward
      unit := GuardedCarrierReflection.LocalizedEquivalence.reverse current.counit current.counitInverse
      counit := GuardedCarrierReflection.LocalizedEquivalence.reverse current.unit current.unitInverse
      unitInverse := fun X => ⟨current.counit.component X, (current.counitInverse X).inv_forward,
        (current.counitInverse X).forward_inv⟩
      counitInverse := fun X => ⟨current.unit.component X, (current.unitInverse X).inv_forward,
        (current.unitInverse X).forward_inv⟩ }
  reverse.through (SignatureNativeReedySpanLocalization.equivalence ends)

end
end NatCubical.Glue.Sections.SignatureNativeReedySpanLineLocalization
