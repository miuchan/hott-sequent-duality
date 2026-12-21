import CubicalSignatureNativeFixedTransportRoofEquivalence
import CubicalSignatureNativeCartesianRoofTransportFibre

namespace NatCubical.Glue.Sections.SignatureNativeCartesianRoofFibreRealization

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model)
open SignatureNativeCodeLineFixedFibre
  (fixedEnds install fibreCategory intoFibre fromFibre from_into readMove installMove fixedSpanMove installMove_marked_iff)
open SignatureNativeFixedCodeLineTransport (Line SpanMove)
open SignatureNativePrefixUniverseVerticalMaps (read write write_read write_marked)
open SignatureNativeVaryingSignedSpanCategory (Marked)
open SignatureNativeVaryingReedySpans (includeFixed)
open SignatureNativeVaryingSpanFixedComparison (readSpan readSpan_install install_transport)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan)
open SignatureNativeCartesianRoofTransportFibre (spanAt verticalTransport)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open OperationalHypercovers (Cocycle)
open SignatureGraphRoofPostcomparison (render)
open SignatureSimplicialFibrantReduction (nativeRealization)
open GuardedCarrierReflection (composeInverse)
open SignatureSimplicialKanHomotopyCategory (category)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  (W : P.models.Obj)

private abbrev fixedSpanTransport := SignatureNativeReedyEndpointSpans.transport (fixedEnds ends W)

private theorem mpr_heq {A B : Sort u} (same : A = B) (value : B) :
    HEq (same.mpr value) value := by cases same; rfl

/-- The transported span at the literal old model is the original fixed
    Reedy transport, including its selected joint Kan operation. -/
theorem spanAt_eq (X : Line (fixedEnds ends W)) :
    spanAt X = (fixedSpanTransport (ends := ends) W).obj X := by
  have actual :=
    SignatureNativeVaryingSpanFixedComparison.install_transport ends W X
  have readback : readSpan ends
      (SignatureNativeVaryingSpanFixedComparison.install ends W ((fixedSpanTransport (ends := ends) W).obj X).span) =
        ((fixedSpanTransport (ends := ends) W).obj X).span :=
    readSpan_install ends W _
  unfold spanAt SignatureNativeVaryingReedySpans.transport_readJoint
  congr 1
  · let readAt (span : {span : SignatureNativeVaryingSignedSpanCategory.Span ends // span.middle.old = W}) :
        SignatureNativeFixedCodeLineTransport.EndpointSpan (fixedEnds ends W) :=
        span.property ▸ readSpan ends span.val
    let first : {span : SignatureNativeVaryingSignedSpanCategory.Span ends // span.middle.old = W} :=
      ⟨_, show (SignatureNativeVaryingSpanFixedComparison.install ends W ((fixedSpanTransport (ends := ends) W).obj X).span).middle.old
        = W from rfl⟩
    let next : {span : SignatureNativeVaryingSignedSpanCategory.Span ends // span.middle.old = W} :=
      ⟨_, show ((SignatureNativeVaryingReedySpans.transport ends).obj (install ends W X)).span.middle.old = W from rfl⟩
    have typed : first = next := Subtype.ext actual
    exact (congrArg readAt typed.symm).trans readback
  · exact (mpr_heq _ _).trans (mpr_heq _ _)

private abbrev fixedSpans :=
  SignatureNativeEndpointSpanReedyFunctor.category (fixedEnds ends W)

private abbrev verticalSpans := SignatureNativeCartesianSpanRoofFibre.vertical ends W

private def readSpanMove {A C : (verticalSpans (ends := ends) W).Obj}
    (f : (verticalSpans (ends := ends) W).Hom A C) :
    SpanMove (fixedEnds ends W) A.span C.span where
  value := read W f.val.middle f.property
  commutes side := FamilyMap.equal_of_value_eq fun point => by
    have reads := congrArg (fun arrow => (SignatureNativePrefixUniverseModels.Arrow.value arrow).value.apply point)
      (f.val.signed side)
    have unchanged := ((congrArg (fun earlier => ((ends side).change earlier).value) f.property).trans
      ((ends side).map_id W))
    exact reads.trans (congrArg (fun map => map.apply (A.span.leg side |>.value.apply point)) unchanged)

/-- Read exactly the original vertical span refinements as fixed
    Reedy span refinements. The earlier arrow is the written identity. -/
def spanRead : Functor (verticalSpans (ends := ends) W) (fixedSpans (ends := ends) W) where
  obj := id
  map := readSpanMove W
  map_id _ := SpanMove.ext _ (FamilyMap.equal_of_value_eq fun _ => rfl)
  map_comp _ _ := SpanMove.ext _ (FamilyMap.equal_of_value_eq fun _ => rfl)

/-- Install a fixed refinement as the same strict varying map over
    the earlier identity. -/
def spanWrite : Functor (fixedSpans (ends := ends) W) (verticalSpans (ends := ends) W) where
  obj := id
  map f := ⟨(includeFixed ends W).map f, rfl⟩
  map_id A := Subtype.ext ((includeFixed ends W).map_id A)
  map_comp f g := Subtype.ext ((includeFixed ends W).map_comp f g)

private theorem read_write_arrow {A C : (fixedSpans (ends := ends) W).Obj} (f : (fixedSpans (ends := ends) W).Hom A C) :
    (spanRead W).map ((spanWrite W).map f) = f :=
  SpanMove.ext _ (FamilyMap.equal_of_value_eq fun _ => rfl)

private theorem write_read_arrow {A C : (verticalSpans (ends := ends) W).Obj}
    (f : (verticalSpans (ends := ends) W).Hom A C) :
    (spanWrite W).map ((spanRead W).map f) = f :=
  Subtype.ext (SignatureNativeVaryingSignedSpanCategory.Move.ext ends (write_read W f.val.middle f.property))

theorem span_read_write :
    (spanWrite (ends := ends) W).comp (spanRead W) = RoofNerves.Nerve.identity _ :=
  Functor.ext_pointwise (fun _ => rfl) (fun f => heq_of_eq (read_write_arrow W f))

theorem span_write_read :
    (spanRead (ends := ends) W).comp (spanWrite W) = RoofNerves.Nerve.identity _ :=
  Functor.ext_pointwise (fun _ => rfl) (fun f => heq_of_eq (write_read_arrow W f))

private abbrev fixedMark {A C : (fixedSpans (ends := ends) W).Obj} (f : (fixedSpans (ends := ends) W).Hom A C) :=
  SignatureNativeReedyEndpointSpans.marks (fixedEnds ends W) f

private abbrev verticalMark {A C : (verticalSpans (ends := ends) W).Obj}
    (f : (verticalSpans (ends := ends) W).Hom A C) :=
  Marked ends f.val

/-- Reading a vertical refinement preserves and reflects the original
    relative mark; the output mark is the original fixed span mark. -/
theorem span_read_marked {A C : (verticalSpans (ends := ends) W).Obj}
    (f : (verticalSpans (ends := ends) W).Hom A C) :
    fixedMark W ((spanRead W).map f) ↔ verticalMark W f :=
  by
    have transfer : (P.adjoinUniverse S).Marked (write W (read W f.val.middle f.property)) ↔
        fixedMark W ((spanRead W).map f) :=
      write_marked W ((spanRead W).map f).value
    rw [write_read W f.val.middle f.property] at transfer
    exact transfer.symm

theorem span_write_marked {A C : (fixedSpans (ends := ends) W).Obj} (f : (fixedSpans (ends := ends) W).Hom A C) :
    verticalMark W ((spanWrite W).map f) ↔ fixedMark W f :=
  write_marked W f.value

private theorem spanMove_heq {A D A' D' : (fixedSpans (ends := ends) W).Obj}
    {f : (fixedSpans (ends := ends) W).Hom A D} {g : (fixedSpans (ends := ends) W).Hom A' D'}
    (source : A = A') (target : D = D') (underlying : HEq f.value.value g.value.value) : HEq f g := by
  cases source
  cases target
  exact heq_of_eq (SpanMove.ext _ (FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point)
    (eq_of_heq underlying)))

private theorem vertical_arrow {A D : (fibreCategory ends W).Obj} (f : (fibreCategory ends W).Hom A D) :
    ((spanRead W).map ((verticalTransport (ends := ends) (W := W)).map f)).value.value =
      ((fixedSpanTransport (ends := ends) W).map ((fromFibre ends W).map f)).value.value := by
  have same : (installMove ((fromFibre ends W).map f)).val = f.val :=
    SignatureNativePrefixCodeLineModels.Arrow.ext
      (SignatureNativePrefixUniverseModels.Arrow.ext f.property.symm rfl)
  have reads := fixedSpanMove ((fromFibre ends W).map f)
  exact (congrArg (fun move => (SignatureNativeVaryingCodeLineSpans.totalMap move).value.value) same).symm.trans reads

/-- The literal vertical transport agrees with the fixed-endpoint
    transport under the strict line and span fibre charts. -/
theorem chart_commutes :
    (verticalTransport (ends := ends) (W := W)).comp (spanRead W) =
      (fromFibre ends W).comp (fixedSpanTransport W) :=
  Functor.ext_pointwise (spanAt_eq W) fun {A D} f =>
    spanMove_heq W (spanAt_eq W A) (spanAt_eq W D) (heq_of_eq (vertical_arrow W f))

section RoofCharts

private abbrev fixedLines := SignatureNativeFixedCodeLineTransport.category (fixedEnds ends W)
private abbrev verticalLines := fibreCategory ends W
private abbrev fixedLineMark {A D : (fixedLines (ends := ends) W).Obj}
    (f : (fixedLines (ends := ends) W).Hom A D) :=
  SignatureNativeFixedCodeLineHypercovers.marks f
private abbrev verticalLineMark {A D : (verticalLines (ends := ends) W).Obj}
    (f : (verticalLines (ends := ends) W).Hom A D) :=
  SignatureNativeMixedCodeLineExtension.Marked P ends f.val

private theorem line_write_marked {A D : (fixedLines (ends := ends) W).Obj}
    (f : (fixedLines (ends := ends) W).Hom A D) (mark : fixedLineMark W f) :
    verticalLineMark W ((intoFibre ends W).map f) :=
  (installMove_marked_iff f).mpr mark

private theorem line_read_marked {A D : (verticalLines (ends := ends) W).Obj}
    (f : (verticalLines (ends := ends) W).Hom A D) (mark : verticalLineMark W f) :
    fixedLineMark W ((fromFibre ends W).map f) := by
  have same : (installMove ((fromFibre ends W).map f)).val = f.val :=
    SignatureNativePrefixCodeLineModels.Arrow.ext
      (SignatureNativePrefixUniverseModels.Arrow.ext f.property.symm rfl)
  exact (installMove_marked_iff ((fromFibre ends W).map f)).mp (same.symm ▸ mark)

private abbrev toLineRoofs (A D : (verticalLines (ends := ends) W).Obj) :=
  render (fromFibre ends W) (verticalLineMark W) (fixedLineMark W) (line_read_marked W) A D

private abbrev fromLineRoofs (A D : (fixedLines (ends := ends) W).Obj) :=
  render (intoFibre ends W) (fixedLineMark W) (verticalLineMark W) (line_write_marked W) A D

private abbrev toSpanRoofs (A D : (verticalSpans (ends := ends) W).Obj) :=
  render (spanRead W) (verticalMark W) (fixedMark W)
    (fun f mark => (span_read_marked W f).mpr mark) A D

private abbrev fromSpanRoofs (A D : (fixedSpans (ends := ends) W).Obj) :=
  render (spanWrite W) (fixedMark W) (verticalMark W)
    (fun f mark => (span_write_marked W f).mpr mark) A D

private theorem render_agrees {C D : PrincipalMatching.SortCategory.{u+1,u+1}} {F G : Functor C D}
    (source : ∀ {A B}, C.Hom A B → Prop) (target : ∀ {A B}, D.Hom A B → Prop)
    (left : ∀ {A B} (f : C.Hom A B), source f → target (F.map f))
    (right : ∀ {A B} (f : C.Hom A B), source f → target (G.map f))
    (same : F = G) (A B : C.Obj) :
    HEq (render F source target left A B) (render G source target right A B) := by
  cases same
  rfl

private theorem render_roundtrip {C D : PrincipalMatching.SortCategory.{u+1,u+1}} {F : Functor C D} {G : Functor D C}
    (source : ∀ {A B}, C.Hom A B → Prop) (target : ∀ {A B}, D.Hom A B → Prop)
    (left : ∀ {A B} (f : C.Hom A B), source f → target (F.map f))
    (right : ∀ {A B} (f : D.Hom A B), target f → source (G.map f))
    (same : F.comp G = RoofNerves.Nerve.identity C) (A B : C.Obj) :
    HEq ((render F source target left A B).comp (render G target source right (F.obj A) (F.obj B)))
      (RoofNerves.Nerve.identity (Cocycle.category source A B)) :=
  render_agrees source source (fun f mark => right (F.map f) (left f mark)) (fun _ mark => mark) same A B

private abbrev evaluate := nativeRealization.nerveFunctor.{u+1}

private def realized_strict_inverse {C D : PrincipalMatching.SortCategory.{u+1,u+1}}
    (F : Functor C D) (G : Functor D C)
    (before : F.comp G = RoofNerves.Nerve.identity C) (after : G.comp F = RoofNerves.Nerve.identity D) :
    Inverse (evaluate.map F) :=
  ⟨evaluate.map G,
    (evaluate.map_comp F G).symm.trans ((congrArg evaluate.map before).trans (evaluate.map_id C)),
    (evaluate.map_comp G F).symm.trans ((congrArg evaluate.map after).trans (evaluate.map_id D))⟩

private def toLineRoofInverse (A D : (verticalLines (ends := ends) W).Obj) :
    Inverse (evaluate.map (toLineRoofs W A D)) :=
  realized_strict_inverse (toLineRoofs W A D) (fromLineRoofs W A D)
    (eq_of_heq (render_roundtrip (verticalLineMark W) (fixedLineMark W)
      (line_read_marked W) (line_write_marked W) (from_into ends W) A D))
    (eq_of_heq (render_roundtrip (fixedLineMark W) (verticalLineMark W)
      (line_write_marked W) (line_read_marked W) (SignatureNativeCodeLineFixedFibre.into_from ends W) A D))

private def toSpanRoofInverse (A D : (verticalSpans (ends := ends) W).Obj) :
    Inverse (evaluate.map (toSpanRoofs W A D)) :=
  realized_strict_inverse (toSpanRoofs W A D) (fromSpanRoofs W A D)
    (eq_of_heq (render_roundtrip (verticalMark W) (fixedMark W)
      (fun f mark => (span_read_marked W f).mpr mark) (fun f mark => (span_write_marked W f).mpr mark)
      (span_write_read W) A D))
    (eq_of_heq (render_roundtrip (fixedMark W) (verticalMark W)
      (fun f mark => (span_write_marked W f).mpr mark) (fun f mark => (span_read_marked W f).mpr mark)
      (span_read_write W) A D))

private abbrev vTransport := verticalTransport (ends := ends) (W := W)

private theorem vTransport_marked {A D : (verticalLines (ends := ends) W).Obj}
    (f : (verticalLines (ends := ends) W).Hom A D) (mark : verticalLineMark W f) :
    verticalMark W ((vTransport W).map f) :=
  SignatureNativeVaryingSignedSpanCategory.transport_marked ends f.val mark

private abbrev vRoof (A D : (verticalLines (ends := ends) W).Obj) :=
  render (vTransport W) (verticalLineMark W) (verticalMark W) (vTransport_marked W) A D

private theorem fixed_compare (A D : (verticalLines (ends := ends) W).Obj) :
    HEq ((vRoof W A D).comp (toSpanRoofs W (spanAt A) (spanAt D)))
      ((toLineRoofs W A D).comp (SignatureNativeReedyEndpointSpans.transportRoofs (fixedEnds ends W) A D)) :=
  render_agrees (verticalLineMark W) (fixedMark W)
    (fun f mark => (span_read_marked W ((vTransport W).map f)).mpr (vTransport_marked W f mark))
    (fun f mark => SignatureNativeFixedCodeLineTransportMarks.transportMove_marked _ (line_read_marked W f mark))
    (chart_commutes W) A D

private def inverse_of_heq {C D C' D' : PrincipalMatching.SortCategory.{u+1,u+1}}
    {F : Functor C D} {G : Functor C' D'} (source : C = C') (target : D = D')
    (same : HEq F G) (inverse : Inverse (evaluate.map G)) :
    Inverse (evaluate.map F) := by
  cases source
  cases target
  exact (eq_of_heq same).symm ▸ inverse

/-- The comparison of the actual original-marked vertical roof nerves
    is inverted by realization, for all fixed endpoint data at the chosen
    earlier apex. -/
def verticalRoofInverse (A D : (verticalLines (ends := ends) W).Obj) :
    Inverse (evaluate.map (vRoof W A D)) := by
  let earlier := vRoof W A D
  let last := toSpanRoofs W (spanAt A) (spanAt D)
  let fixed := SignatureNativeReedyEndpointSpans.transportRoofs (fixedEnds ends W) A D
  let changed : Inverse (evaluate.map ((toLineRoofs W A D).comp fixed)) :=
    (evaluate.map_comp (toLineRoofs W A D) fixed).symm ▸
      composeInverse (toLineRoofInverse W A D) (SignatureNativeFixedTransportRoofEquivalence.roofInverse _ A D)
  have nameTarget :
      Cocycle.category (D := fixedSpans W) (fixedMark W) (spanAt A) (spanAt D) =
      Cocycle.category (D := fixedSpans W) (fixedMark W) ((fixedSpanTransport W).obj A) ((fixedSpanTransport W).obj D) :=
    (congrArg (fun first => Cocycle.category (D := fixedSpans W) (fixedMark W) first (spanAt D))
      (spanAt_eq W A)).trans
        (congrArg (Cocycle.category (D := fixedSpans W) (fixedMark W) ((fixedSpanTransport W).obj A))
          (spanAt_eq W D))
  let composed := inverse_of_heq rfl nameTarget (fixed_compare W A D) changed
  let compare := (evaluate.map_comp earlier last).symm.trans
    (SignatureSimplicialKanHomotopyCategory.category.then_id (evaluate.map (earlier.comp last))).symm
  exact GuardedCarrierReflection.InvertibleSquare.top compare composed (toSpanRoofInverse W (spanAt A) (spanAt D))
    ⟨_, SignatureSimplicialKanHomotopyCategory.category.id_then _, SignatureSimplicialKanHomotopyCategory.category.id_then _⟩


section EarlierRoof

open SignatureNativeVaryingCartesianLine (object projection projection_marked wholeLift)
open SignatureNativeVaryingTransportCartesian (middleLift)
open SignatureNativeCartesianRoofTransportFibre (originalTransport leftProjection rightProjection fixedTransport commutes)

variable {W} {X Y : Model ends}
  (left : P.models.Hom W X.old) (right : P.models.Hom W Y.old)
  (mark : P.Marked left)
  (leftEnds : ∀ side, ((ends side).change left).Lift)
  (rightEnds : ∀ side, ((ends side).change right).Lift)

private abbrev lineFactor :=
  SignatureNativeCartesianLineRoofFibre.factorRoofs left right leftEnds rightEnds

private abbrev spanFactor :=
  SignatureNativeCartesianSpanRoofFibre.factorRoofs (leftProjection left leftEnds) (rightProjection right rightEnds)
    (middleLift (projection X left leftEnds) (wholeLift X left leftEnds))
    (middleLift (projection Y right rightEnds) (wholeLift Y right rightEnds)) leftEnds rightEnds

private def lineFactorInverse : Inverse (evaluate.map (lineFactor left right leftEnds rightEnds)) :=
  realized_strict_inverse _ (SignatureNativeCartesianLineRoofFibre.glueRoofs left right mark leftEnds rightEnds)
    (SignatureNativeCartesianLineRoofFibre.factor_glue left right mark leftEnds rightEnds)
    (SignatureNativeCartesianLineRoofFibre.glue_factor left right mark leftEnds rightEnds)

include mark in
private theorem spanLeftMarked :
    Marked ends (leftProjection left leftEnds) :=
  SignatureNativeVaryingSignedSpanCategory.transport_marked ends _ (projection_marked X left leftEnds mark)

private def spanFactorInverse : Inverse (evaluate.map (spanFactor left right leftEnds rightEnds)) :=
  realized_strict_inverse _
    (SignatureNativeCartesianSpanRoofFibre.glueRoofs (leftProjection left leftEnds) (rightProjection right rightEnds)
      (spanLeftMarked left mark leftEnds))
    (SignatureNativeCartesianSpanRoofFibre.factor_glue _ _ (spanLeftMarked left mark leftEnds) _ _ leftEnds rightEnds)
    (SignatureNativeCartesianSpanRoofFibre.glue_factor _ _ (spanLeftMarked left mark leftEnds) _ _ leftEnds rightEnds)

/-- The actual original-marked transport on the specified earlier
    roof fibre is inverted by native Kan realization. This compares
    the literal incoming and outgoing roof maps over left and right,
    and all vertical refinements over the original earlier apex.
    The right earlier map can be arbitrary as long as its two indicated
    endpoint changes are Cartesian. -/
def realizedInverse : Inverse (evaluate.map (originalTransport left right leftEnds rightEnds)) := by
  let earlier := originalTransport left right leftEnds rightEnds
  let leftChart := lineFactor left right leftEnds rightEnds
  let rightChart := spanFactor left right leftEnds rightEnds
  let fixed := fixedTransport left right leftEnds rightEnds
  have square := (evaluate.map_comp earlier rightChart).symm.trans
    ((congrArg evaluate.map (commutes left right leftEnds rightEnds)).trans (evaluate.map_comp leftChart fixed))
  exact GuardedCarrierReflection.InvertibleSquare.top square
    (lineFactorInverse left right mark leftEnds rightEnds) (spanFactorInverse left right mark leftEnds rightEnds)
    (verticalRoofInverse W (SignatureNativeCodeLineFixedFibre.read ends (object X left leftEnds))
      (SignatureNativeCodeLineFixedFibre.read ends (object Y right rightEnds)))

end EarlierRoof

end RoofCharts

end
end NatCubical.Glue.Sections.SignatureNativeCartesianRoofFibreRealization
