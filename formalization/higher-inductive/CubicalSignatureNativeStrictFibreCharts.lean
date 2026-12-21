import CubicalSignatureNativeMarkedTransportRowReduction
import CubicalSignatureNativeFixedTransportRoofEquivalence

namespace NatCubical.Glue.Sections.SignatureNativeStrictFibreCharts

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativeMarkedTransportRowLifts (earlierLine earlierSpan)
open SignatureNativeVaryingReedySpans (JointSpan transport includeFixed)
open SignatureNativeCodeLineFixedFibre (fixedEnds install read installMove readMove install_read fixedSpanMove)
open SignatureNativeVaryingSpanFixedComparison (readSpan readSpan_install install_readSpan install_transport)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse Transformation)
open GuardedCarrierReflection
open SignatureMarkedRowFibreReduction (fibre onStrictFibre)
open SignatureCocycleNerveInitiality (Contraction constant)
open SignatureSimplicialFibrantReduction (nativeRealization)
open RoofNerves

universe u

noncomputable section

private def isoAt {C : SortCategory} {X Y : C.Obj} (same : X = Y) : Σ f : C.Hom X Y, Inverse f := by
  cases same
  exact ⟨C.id X, ⟨C.id X, C.id_then _, C.id_then _⟩⟩

private def realizedChart {C D : SortCategory.{u,u}} (F : Functor C D)
    (lift : ∀ {X Y}, D.Hom (F.obj X) (F.obj Y) → C.Hom X Y)
    (reads : ∀ {X Y} (f : D.Hom (F.obj X) (F.obj Y)), F.map (lift f) = f)
    (injective : ∀ {X Y}, Function.Injective (@F.map X Y))
    (chart : ∀ Y, Σ X, Σ f : D.Hom Y (F.obj X), Inverse f) :
    Inverse (nativeRealization.nerveFunctor.map F) := by
  apply SignatureQuillenDoubleNerve.realizedInverse F nativeRealization
  intro Y
  let named := chart Y
  let center : (MarkedComma.category F Y).Obj := ⟨named.1, named.2.1⟩
  let entry (T : (MarkedComma.category F Y).Obj) : (MarkedComma.category F Y).Hom center T :=
    ⟨lift (D.thenDo named.2.2.inv T.route), by
      rw [reads, ← D.assoc, named.2.2.forward_inv, D.id_then]⟩
  exact ⟨center, .reverse (.step (Nerve.transformationHomotopy {
    component := entry
    natural {U V} f := by
      apply Subtype.ext
      change C.thenDo (C.id named.1) (entry V).val = C.thenDo (entry U).val f.val
      refine (C.id_then _).trans ?_
      symm
      apply injective
      exact (F.map_comp _ _).trans
        ((congrArg (fun g => D.thenDo g (F.map f.val)) (reads (D.thenDo named.2.2.inv _))).trans
          ((D.assoc _ _ _).trans
            ((congrArg (D.thenDo named.2.2.inv) f.property).trans (reads _).symm)))
  }))⟩

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S) (old : P.models.Obj)

private abbrev nativeLines := SignatureNativePrefixCodeLineModels.category ends
private abbrev nativeSpans := SignatureNativeVaryingReedySpans.category ends

abbrev Lines := fibre ((transport ends).comp (earlierSpan ends)) old
abbrev Spans := fibre (earlierSpan ends) old
abbrev transportFibre := onStrictFibre (earlierSpan ends) (transport ends) old

private abbrev fixedLine := SignatureNativeFixedCodeLineTransport.category (fixedEnds ends old)
private abbrev fixedSpan := SignatureNativeEndpointSpanReedyFunctor.category (fixedEnds ends old)

/-- Normalized fixed signed lines name objects and strict identity
base arrows of the original one-object earlier fibre. -/
def lineChart : Functor (fixedLine ends old) (Lines ends old) where
  obj X := ⟨install ends old X, rfl⟩
  map f := ⟨(installMove f).val, rfl⟩
  map_id _ := rfl
  map_comp _ _ := Subtype.ext (SignatureNativePrefixCodeLineModels.Arrow.ext
    (SignatureNativePrefixUniverseModels.Arrow.ext (P.models.id_then _).symm rfl))

private def liftLine {X Y : (fixedLine ends old).Obj}
    (f : (Lines ends old).Hom ((lineChart ends old).obj X) ((lineChart ends old).obj Y)) :
    (fixedLine ends old).Hom X Y :=
  readMove ⟨f.val, f.property⟩

private theorem liftLine_reads {X Y : (fixedLine ends old).Obj}
    (f : (Lines ends old).Hom ((lineChart ends old).obj X) ((lineChart ends old).obj Y)) :
    (lineChart ends old).map (liftLine ends old f) = f := by
  apply Subtype.ext
  apply SignatureNativePrefixCodeLineModels.Arrow.ext
  exact SignatureNativePrefixUniverseModels.Arrow.ext (f.property : f.val.native.old = _).symm rfl

private theorem line_injective {X Y : (fixedLine ends old).Obj} :
    Function.Injective (@(lineChart ends old).map X Y) := by
  intro a b same
  apply SignatureNativeFixedCodeLineTransport.Move.ext
  apply FamilyMap.equal_of_value_eq
  intro d p
  exact congrArg (fun m => m.val.native.value.value.apply p) same

private def chartLine (X : (Lines ends old).Obj) :
    Σ L : (fixedLine ends old).Obj, Σ f : (Lines ends old).Hom X ((lineChart ends old).obj L), Inverse f := by
  rcases X with ⟨X, same⟩
  change X.old = old at same
  subst old
  let L := read ends X
  exact ⟨L, isoAt (Subtype.ext (install_read ends X).symm)⟩

def lineInverse : Inverse (nativeRealization.nerveFunctor.map (lineChart ends old)) :=
  realizedChart (lineChart ends old) (liftLine ends old) (liftLine_reads ends old)
    (fun same => line_injective ends old same) (chartLine ends old)

/-- The fixed Reedy span retains the original complete middle family
and the two actual signed leg maps. -/
def spanChart : Functor (fixedSpan ends old) (Spans ends old) where
  obj X := ⟨(includeFixed ends old).obj X, rfl⟩
  map f := ⟨(includeFixed ends old).map f, rfl⟩
  map_id X := Subtype.ext ((includeFixed ends old).map_id X)
  map_comp f g := Subtype.ext ((includeFixed ends old).map_comp f g)

private def liftSpan {X Y : (fixedSpan ends old).Obj}
    (f : (Spans ends old).Hom ((spanChart ends old).obj X) ((spanChart ends old).obj Y)) :
    (fixedSpan ends old).Hom X Y where
  value := SignatureNativePrefixUniverseVerticalMaps.read old f.val.middle f.property
  commutes side := by
    apply FamilyMap.equal_of_value_eq
    intro d p
    have signed := congrArg (fun a => a.value.value.apply p) (f.val.signed side)
    exact signed.trans
      (congrArg (fun a => a.apply ((X.span.leg side).value.apply p))
        ((congrArg (fun e => ((ends side).change e).value) (f.property : f.val.middle.old = _)).trans
          ((ends side).map_id old)))

private theorem liftSpan_reads {X Y : (fixedSpan ends old).Obj}
    (f : (Spans ends old).Hom ((spanChart ends old).obj X) ((spanChart ends old).obj Y)) :
    (spanChart ends old).map (liftSpan ends old f) = f := by
  apply Subtype.ext
  apply SignatureNativeVaryingSignedSpanCategory.Move.ext
  exact SignatureNativePrefixUniverseModels.Arrow.ext (f.property : f.val.middle.old = _).symm rfl

private theorem span_injective {X Y : (fixedSpan ends old).Obj} :
    Function.Injective (@(spanChart ends old).map X Y) := by
  intro a b same
  apply SignatureNativeFixedCodeLineTransport.SpanMove.ext
  apply FamilyMap.equal_of_value_eq
  intro d p
  exact congrArg (fun m => m.val.middle.value.value.apply p) same

private def spanIso {X Y : (Spans ends old).Obj} (same : X.val.span = Y.val.span) :
    Σ f : (Spans ends old).Hom X Y, Inverse f := by
  rcases X with ⟨⟨X, hX⟩, x⟩
  rcases Y with ⟨⟨Y, hY⟩, y⟩
  change X = Y at same
  subst Y
  let before := (SignatureNativeVaryingSignedSpanCategory.category ends).id X
  let baseId := SignatureMarkedRowCartesianLifts.baseArrow_id (earlierSpan ends)
    (X := (⟨X, hX⟩ : JointSpan ends)) x
  let first : (Spans ends old).Hom ⟨⟨X, hX⟩, x⟩ ⟨⟨X, hY⟩, y⟩ := ⟨before, baseId⟩
  let next : (Spans ends old).Hom ⟨⟨X, hY⟩, y⟩ ⟨⟨X, hX⟩, x⟩ := ⟨before, baseId⟩
  exact ⟨first, ⟨next, Subtype.ext ((SignatureNativeVaryingSignedSpanCategory.category ends).id_then before),
    Subtype.ext ((SignatureNativeVaryingSignedSpanCategory.category ends).id_then before)⟩⟩

private def chartSpan (X : (Spans ends old).Obj) :
    Σ T : (fixedSpan ends old).Obj, Σ f : (Spans ends old).Hom X ((spanChart ends old).obj T), Inverse f := by
  rcases X with ⟨X, same⟩
  change X.span.middle.old = old at same
  subst old
  let T : (fixedSpan ends X.span.middle.old).Obj := ⟨readSpan ends X.span, X.kan⟩
  exact ⟨T, spanIso ends _ (install_readSpan ends X.span).symm⟩

def spanInverse : Inverse (nativeRealization.nerveFunctor.map (spanChart ends old)) :=
  realizedChart (spanChart ends old) (liftSpan ends old) (liftSpan_reads ends old)
    (fun same => span_injective ends old same) (chartSpan ends old)

private theorem spanIso_square {A B A' B' : (Spans ends old).Obj}
    (atSource : A.val.span = A'.val.span) (atTarget : B.val.span = B'.val.span)
    (first : (Spans ends old).Hom A B) (next : (Spans ends old).Hom A' B')
    (same : HEq first.val.middle.value.value next.val.middle.value.value) :
    (Spans ends old).thenDo first (spanIso ends old atTarget).1 =
      (Spans ends old).thenDo (spanIso ends old atSource).1 next := by
  rcases A with ⟨⟨A, a⟩, a'⟩
  rcases B with ⟨⟨B, b⟩, b'⟩
  rcases A' with ⟨⟨A', f⟩, f'⟩
  rcases B' with ⟨⟨B', g⟩, g'⟩
  change A = A' at atSource
  change B = B' at atTarget
  subst A'
  subst B'
  apply Subtype.ext
  let D := SignatureNativeVaryingSignedSpanCategory.category ends
  change D.thenDo first.val (D.id B) = D.thenDo (D.id A) next.val
  have firstOld := (SignatureMarkedRowCartesianLifts.baseArrow_heq (earlierSpan ends) a' b' first.val).trans
    (heq_of_eq first.property)
  have secondOld := (SignatureMarkedRowCartesianLifts.baseArrow_heq (earlierSpan ends) f' g' next.val).trans
    (heq_of_eq next.property)
  have nextOld : first.val.middle.old = next.val.middle.old := eq_of_heq (firstOld.trans secondOld.symm)
  exact (D.then_id _).trans ((SignatureNativeVaryingSignedSpanCategory.Move.ext ends
    (SignatureNativePrefixUniverseModels.Arrow.ext nextOld (eq_of_heq same))).trans (D.id_then _).symm)

private abbrev fixedTransport := SignatureNativeReedyEndpointSpans.transport (fixedEnds ends old)

private theorem span_agrees (X : (fixedLine ends old).Obj) :
    ((spanChart ends old).obj ((fixedTransport ends old).obj X)).val.span =
      ((transportFibre ends old).obj ((lineChart ends old).obj X)).val.span :=
  install_transport ends old X

/-- The comparison of the two actual transport routes keeps the
original span comparison, including the strict whole-arrow action. -/
def commutes :
    Transformation ((fixedTransport ends old).comp (spanChart ends old))
      ((lineChart ends old).comp (transportFibre ends old)) where
  component X := (spanIso ends old (span_agrees ends old X)).1
  natural {X Y} f := spanIso_square ends old (span_agrees ends old X) (span_agrees ends old Y) _ _
    (heq_of_eq (fixedSpanMove f).symm)

/-- Over one actual earlier model, the strict fibre of the varying
transport has the ordinary nerve equivalence of fixed signed lines
and their actual jointly fibrant endpoint spans. -/
def fibreInverse : Inverse (nativeRealization.nerveFunctor.map (transportFibre ends old)) := by
  let eval := nativeRealization
  let line := lineChart ends old
  let span := spanChart ends old
  let fixed := fixedTransport ends old
  let actual := transportFibre ends old
  have square := (eval.nerveFunctor.map_comp fixed span).symm.trans
    ((eval.nerveZigzag (.step (Nerve.transformationHomotopy (commutes ends old)))).trans
      (eval.nerveFunctor.map_comp line actual))
  exact InvertibleSquare.bottom square (lineInverse ends old) (spanInverse ends old)
    (SignatureNativeFixedTransportRoofEquivalence.ordinaryInverse (fixedEnds ends old))

end
end NatCubical.Glue.Sections.SignatureNativeStrictFibreCharts
