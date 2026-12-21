import CubicalSignatureNativeVaryingTransportComma
import CubicalSignatureMarkedOnlyNerves

namespace NatCubical.Glue.Sections.SignatureNativeVaryingMarkedTransportRows

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativeVaryingReedySpans (JointSpan transport)
open SignatureNativeVaryingSpanLineSampling (realizedLine centerRoute toLine toLine_natural)
open SignatureNativeVaryingSignedPathFunctor (paths lower upper lower_marked upper_marked)
open SignatureNativeVaryingSpanPathTransposition
  (transpose crossing half crossing_target half_target crossing_center crossing_half half_original)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open GuardedCarrierReflection RoofNerves
open SignatureTransportCommaContraction (Comma RouteLift CenterChoice)
open SignatureCocycleNerveInitiality (Contraction)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SyntacticCwF.Hammock (Marking)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S)

private abbrev lines := SignatureNativePrefixCodeLineModels.category ends
private abbrev spans := SignatureNativeVaryingReedySpans.category ends

/-- The coarse mark on an original signed line arrow is its original
    earlier mark. All whole-line and signed equations remain part of
    the arrow itself. -/
def lineMarks : Marking (lines ends) where
  weak f := P.Marked f.native.old
  identity X := P.identityMarked X.old
  compose first next := P.composeMarked first next

/-- The same earlier mark on an original strict jointly fibrant span
    arrow. In particular, its two signed equations are retained. -/
def spanMarks : Marking (spans ends) where
  weak f := P.Marked f.middle.old
  identity X := P.identityMarked X.span.middle.old
  compose first next := P.composeMarked first next

abbrev Lines := SignatureMarkedOnlyNerves.category (lineMarks ends)
abbrev Spans := SignatureMarkedOnlyNerves.category (spanMarks ends)

theorem transport_earlier_marked {X Y : Model ends} (f : Arrow X Y) :
    (lineMarks ends).weak f → (spanMarks ends).weak ((transport ends).map f) :=
  fun marked => marked

/-- On the coarse marked-only categories transport uses exactly its
    actual original full span and whole-trajectory map. -/
def transportMarked : Functor (Lines ends) (Spans ends) :=
  SignatureMarkedOnlyNerves.map (lineMarks ends) (spanMarks ends) (transport ends) (transport_earlier_marked ends)

private def pathsMarked : Functor (Lines ends) (Lines ends) :=
  SignatureMarkedOnlyNerves.map (lineMarks ends) (lineMarks ends) (paths ends) (fun _ marked => marked)

private def lowerMarked : Transformation (pathsMarked ends) (Nerve.identity (Lines ends)) where
  component Y := ⟨(lower ends).component Y, (lower_marked Y).1⟩
  natural move := Subtype.ext ((lower ends).natural move.val)

private def upperMarked : Transformation (pathsMarked ends) (Nerve.identity (Lines ends)) where
  component Y := ⟨(upper ends).component Y, (upper_marked Y).1⟩
  natural move := Subtype.ext ((upper ends).natural move.val)

variable {ends} (X : JointSpan ends)

private abbrev C := Comma (transportMarked ends) X

private def first : RouteLift (transportMarked ends) X (pathsMarked ends) where
  route Y := ⟨transpose (crossing Y.route.val), Y.route.property⟩
  natural move := Subtype.ext ((crossing_target _ move.val.val).symm.trans
    (congrArg (fun f => transpose (crossing f)) (congrArg Subtype.val move.property)))

private def next : RouteLift (transportMarked ends) X (pathsMarked ends) where
  route Y := ⟨transpose (half Y.route.val), Y.route.property⟩
  natural move := Subtype.ext ((half_target _ move.val.val).symm.trans
    (congrArg (fun f => transpose (half f)) (congrArg Subtype.val move.property)))

private def center : CenterChoice (transportMarked ends) X where
  center := ⟨realizedLine X, ⟨centerRoute X, P.identityMarked X.span.middle.old⟩⟩
  choose Y := ⟨toLine Y.route.val, Y.route.property⟩
  natural move := Subtype.ext ((toLine_natural _ move.val.val).symm.trans
    (congrArg toLine (congrArg Subtype.val move.property)))

private abbrev middle := (first X).endpoint (lowerMarked ends)

private def original : RouteLift (transportMarked ends) X (Nerve.identity _) :=
  ⟨MarkedComma.Object.route, fun move => move.property⟩

private def fromCrossingToCentre :
    Transformation (first X).functor (center X).atCenter.functor :=
  (first X).project (center X).atCenter (upperMarked ends) fun Y => Subtype.ext (crossing_center Y.route.val)

private def fromCrossingToHalf :
    Transformation (first X).functor (middle X).functor :=
  (first X).project (middle X) (lowerMarked ends) fun _ => rfl

private def fromHalfToMiddle :
    Transformation (next X).functor (middle X).functor :=
  (next X).project (middle X) (lowerMarked ends) fun Y => Subtype.ext (crossing_half Y.route.val).symm

private def fromHalfToOriginal :
    Transformation (next X).functor (Nerve.identity (C X)) :=
  (next X).project (original X) (upperMarked ends) fun Y => Subtype.ext (half_original Y.route.val)

/-- The original five natural comparisons contract the entire
    marked-only comma nerve. Crossing and half transposition keep
    the earlier marked arrow, while the two evaluations and the
    centre insertion remain marked at the actual earlier objects. -/
def contraction : Contraction (C X) :=
  ⟨(center X).center,
    .trans (.reverse (.step (Nerve.transformationHomotopy (fromHalfToOriginal X))))
      (.trans (.step (Nerve.transformationHomotopy (fromHalfToMiddle X)))
        (.trans (.reverse (.step (Nerve.transformationHomotopy (fromCrossingToHalf X))))
          (.trans (.step (Nerve.transformationHomotopy (fromCrossingToCentre X)))
            (.reverse (.step (Nerve.transformationHomotopy (center X).centerTransformation))))))⟩

/-- Varying signed transport gives an equivalence after realizing the
    nerves of the actual coarse marked-only categories. -/
def realizedMarkedTransport (ends : Bool → Endpoint S) :
    Inverse (nativeRealization.functor.map (Simplicial.nerveMap (transportMarked ends))) :=
  SignatureQuillenDoubleNerve.realizedInverse (transportMarked ends) nativeRealization (fun X => contraction X)

/-- Transport acts on the actual coarse marked classification row,
    keeping its original horizontal diagram and refinements. -/
def row (J : PrincipalMatching.SortCategory.{u+1,u+1}) (ends : Bool → Endpoint S) :=
  SignatureMarkedDiagramRows.map J (lineMarks ends) (spanMarks ends) (transport ends) (transport_earlier_marked ends)

theorem row_restrict {I J : PrincipalMatching.SortCategory.{u+1,u+1}} (restriction : Functor I J) :
    (row J ends).comp (SignatureMarkedDiagramRows.restrict J (spanMarks ends) restriction) =
      (SignatureMarkedDiagramRows.restrict J (lineMarks ends) restriction).comp (row I ends) := rfl

/-- The zero row of the literal classification diagram has the same
    realized space under varying signed transport. -/
def realizedZeroRow (ends : Bool → Endpoint S) :
    Inverse (nativeRealization.nerveFunctor.map
      (SignatureMarkedDiagramRows.map (Nerve.ordinal 0) (lineMarks ends) (spanMarks ends)
        (transport ends) (transport_earlier_marked ends))) :=
  SignatureMarkedOnlyNerves.realizedZero (lineMarks ends) (spanMarks ends) (transport ends)
    (transport_earlier_marked ends) nativeRealization (realizedMarkedTransport ends)

end
end NatCubical.Glue.Sections.SignatureNativeVaryingMarkedTransportRows
