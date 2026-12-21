import CubicalSignatureNativeStrictFibreCharts
import CubicalSignatureNativeVaryingTransportComma

namespace NatCubical.Glue.Sections.SignatureNativeEarlierIdentityComma

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativeVaryingReedySpans (JointSpan transport)
open SignatureNativeVaryingSpanLineSampling (centerRoute realizedLine toLine toLine_natural)
open SignatureNativeVaryingSignedPathFunctor (paths lower upper)
open SignatureNativeVaryingSpanPathTransposition
  (transpose crossing half crossing_target half_target crossing_center crossing_half half_original)
open SignatureNativeMarkedTransportRowLifts (earlierSpan)
open SignatureMarkedRowCartesianLifts (baseArrow baseArrow_id)
open SignatureNativeStrictFibreCharts (Lines Spans transportFibre)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open SignatureCocycleNerveInitiality (Contraction)
open SignatureTransportCommaContraction (Comma RouteLift CenterChoice)
open GuardedCarrierReflection RoofNerves
open SignatureSimplicialFibrantReduction (nativeRealization)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  (source : JointSpan ends)

private abbrev old := source.span.middle.old
private abbrev p := (transport ends).comp (earlierSpan ends)
private abbrev F := transportFibre ends (old source)
private def start : (Spans ends (old source)).Obj := ⟨source, rfl⟩

/-- The actual comma of the strict native transport fibre at one
held earlier model. All the original line maps and span routes
present here have the literal identity as their earlier arrow. -/
abbrev category := Comma (F source) (start source)

def targets : Functor (category source) (SignatureNativePrefixCodeLineModels.category ends) where
  obj X := X.model.val
  map f := f.val.val
  map_id _ := rfl
  map_comp _ _ := rfl

private def verticalPaths : Functor (Lines ends (old source)) (Lines ends (old source)) where
  obj X := ⟨(paths ends).obj X.val, X.property⟩
  map f := ⟨(paths ends).map f.val, f.property⟩
  map_id X := Subtype.ext ((paths ends).map_id X.val)
  map_comp f g := Subtype.ext ((paths ends).map_comp f.val g.val)

private def endpoint
    (eval : Transformation (paths ends) (Nerve.identity _))
    (evalOld : ∀ X : (SignatureNativePrefixCodeLineModels.category ends).Obj,
      (eval.component X).native.old = P.models.id X.old) :
    Transformation (verticalPaths source) (Nerve.identity (Lines ends (old source))) where
  component X := ⟨eval.component X.val, by
    have read := baseArrow_id (p (ends := ends)) X.property
    change baseArrow (p (ends := ends)) (X := (paths ends).obj X.val) (Y := X.val)
      X.property X.property (eval.component X.val) = _
    let oldName : X.val.old = old source := X.property
    let retag (f : P.models.Hom X.val.old X.val.old) : P.models.Hom (old source) (old source) :=
      Eq.ndrec (motive := fun a => P.models.Hom a (old source))
        (Eq.ndrec (motive := P.models.Hom X.val.old) f oldName) oldName
    exact (congrArg retag (evalOld X.val)).trans read⟩
  natural f := Subtype.ext (eval.natural f.val)

private def lo := endpoint source (lower ends) (fun _ => rfl)
private def hi := endpoint source (upper ends) (fun _ => rfl)

private def first : RouteLift (F source) (start source) (verticalPaths source) where
  route X := ⟨transpose (crossing X.route.val), X.route.property⟩
  natural f := Subtype.ext ((crossing_target _ f.val.val).symm.trans
    (congrArg (fun route => transpose (crossing route)) (congrArg Subtype.val f.property)))

private def next : RouteLift (F source) (start source) (verticalPaths source) where
  route X := ⟨transpose (half X.route.val), X.route.property⟩
  natural f := Subtype.ext ((half_target _ f.val.val).symm.trans
    (congrArg (fun route => transpose (half route)) (congrArg Subtype.val f.property)))

private def chosen : CenterChoice (F source) (start source) where
  center := ⟨⟨realizedLine source, rfl⟩, ⟨centerRoute source, rfl⟩⟩
  choose X := ⟨toLine X.route.val, X.route.property⟩
  natural f := Subtype.ext ((toLine_natural _ f.val.val).symm.trans
    (congrArg toLine (congrArg Subtype.val f.property)))

private def original : RouteLift (F source) (start source) (Nerve.identity _) :=
  ⟨MarkedComma.Object.route, fun f => f.property⟩

private abbrev middle := (first source).endpoint (lo source)

private def crossingCenter : Transformation (first source).functor (chosen source).atCenter.functor :=
  (first source).project (chosen source).atCenter (hi source) fun X => Subtype.ext (crossing_center X.route.val)

private def crossingMiddle : Transformation (first source).functor (middle source).functor :=
  (first source).project (middle source) (lo source) fun _ => rfl

private def halfMiddle : Transformation (next source).functor (middle source).functor :=
  (next source).project (middle source) (lo source) fun X => Subtype.ext (crossing_half X.route.val).symm

private def halfOriginal : Transformation (next source).functor (Nerve.identity (category source)) :=
  (next source).project (original source) (hi source) fun X => Subtype.ext (half_original X.route.val)

/-- At the last vertex the two actual path operations contract the
fixed-earlier comma in every simplicial degree. -/
def contraction : Contraction (category source) :=
  ⟨(chosen source).center,
    .trans (.reverse (.step (Nerve.transformationHomotopy (halfOriginal source))))
      (.trans (.step (Nerve.transformationHomotopy (halfMiddle source)))
        (.trans (.reverse (.step (Nerve.transformationHomotopy (crossingMiddle source))))
          (.trans (.step (Nerve.transformationHomotopy (crossingCenter source)))
            (.reverse (.step (Nerve.transformationHomotopy (chosen source).centerTransformation))))))⟩

def realizedPoint : Inverse (nativeRealization.roofPoint (category source)) :=
  nativeRealization.nervePoint (contraction source)

end
end NatCubical.Glue.Sections.SignatureNativeEarlierIdentityComma
