import CubicalSignatureNativeVaryingReedySpans
import CubicalSignatureNativeCodeLinePairedMatching
import CubicalSignatureNativeCodeLineMatchingReindex
import CubicalSignatureUniformCancellation

namespace NatCubical.Glue.Sections.SignatureNativeVaryingEndpointPairSpans

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativePrefixUniverseVerticalMaps (hold write write_marked)
open SignatureNativeVaryingReedySpans (JointSpan)
open SignatureNativeVaryingSignedSpanCategory (Span Move)
open SignatureNativeVaryingSpanFixedComparison (install readSpan readSpan_install)
open SignatureNativeEndpointSpanReedyReplacement (endpointProjection endpointPair joint joint_coordinate endpointPair_ext)
open SignatureNativeCodeLinePairedMatching (pairUniform component)
open SignatureNativeCodeLineMatchingReindex (reindexArrow reads)
open SignatureNativePrefixSigmaEndpoints (pairMap pairMap_first pairMap_reads)
open SignatureNativeUniverseMappingPaths (paired)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open RoofLocalization (Functor Transformation)
open RoofNerves

universe u

noncomputable section

private def pairChart {A : Context.{u}} (ends : Bool → Fibrant.{u+1,u} A) :
    CubicalMaps.Iso (endpointPair ends).family.total
      ((ends true).family.projection.pullback (ends false).family.projection) where
  forward := ⟨fun point => ⟨((endpointProjection false).value.apply point, (endpointProjection true).value.apply point), rfl⟩,
    fun point sub => Subtype.ext (Prod.ext ((endpointProjection false).value.natural point sub)
      ((endpointProjection true).value.natural point sub))⟩
  backward := ⟨fun point => ⟨point.val.1.1,
    ⟨point.val.1.2, cast (congrArg (ends true).family.fibre point.property) point.val.2.2⟩⟩,
    fun point sub => by
      rcases point with ⟨⟨⟨x, a⟩, ⟨y, b⟩⟩, same⟩
      change y = x at same
      cases same
      rfl⟩
  backward_forward point := by
    rcases point with ⟨p, a, b⟩
    rfl
  forward_backward point := by
    rcases point with ⟨⟨⟨x, a⟩, ⟨y, b⟩⟩, same⟩
    change y = x at same
    cases same
    rfl

private def endpointUniform {A : Context.{u}} (ends : Bool → Fibrant.{u+1,u} A)
    (fill : ∀ side, UniformFillers (over := (ends side).family.projection) Cofibrations.original)
    (side : Bool) :
    UniformFillers (over := (endpointProjection (ends := ends) side).value) Cofibrations.original := by
  let e := pairChart ends
  let lower := (ends false).family.projection
  let upper := (ends true).family.projection
  cases side with
  | false =>
    exact UniformFillers.retract (larger := upper.pullbackProjection lower) {
      intoDomain := e.forward
      backDomain := e.backward
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare _ := rfl
      backSquare point := congrArg (fun data => data.val.1) (e.forward_backward point)
      domainCancel := e.backward_forward
      baseCancel _ := rfl } ((fill true).pullback lower)
  | true =>
    let move : Map (endpointPair ends).family.total (lower.pullback upper) :=
      ⟨fun point => ⟨((endpointProjection true).value.apply point, (endpointProjection false).value.apply point), rfl⟩,
        fun point sub => Subtype.ext (Prod.ext ((endpointProjection true).value.natural point sub)
          ((endpointProjection false).value.natural point sub))⟩
    let back : Map (lower.pullback upper) (upper.pullback lower) :=
      ⟨fun point => ⟨(point.val.2, point.val.1), point.property.symm⟩, fun _ _ => rfl⟩
    exact UniformFillers.retract (larger := lower.pullbackProjection upper) {
      intoDomain := move
      backDomain := back.thenMap e.backward
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare _ := rfl
      backSquare point := congrArg (fun data => data.val.2) (e.forward_backward (back.apply point))
      domainCancel point := e.backward_forward point
      baseCancel _ := rfl } ((fill false).pullback upper)

variable {B : Context.{u}} (P : Prefix B) {S : Shape P.paths} (ends : Bool → Endpoint S)

abbrev EndpointUniform := ∀ X : P.models.Obj, ∀ side : Bool,
  UniformFillers (over := ((ends side).family X).family.projection) Cofibrations.original

variable (fills : EndpointUniform P ends)

private abbrev atOld (X : P.models.Obj) (side : Bool) := (ends side).family X

private def pairSpan (X : P.models.Obj) :
    SignatureNativeFixedCodeLineTransport.EndpointSpan (atOld P ends X) where
  apex := endpointPair (atOld P ends X)
  leg := endpointProjection
  cover side := ⟨endpointUniform (atOld P ends X) (fills X) side⟩

private def span (X : P.models.Obj) : JointSpan ends where
  span := install ends X (pairSpan P ends fills X)
  kan := by
    rw [readSpan_install]
    have intoIdentity : (joint (pairSpan P ends fills X)).value = Map.identityMap _ :=
      Map.equal_of_apply_eq fun point => endpointPair_ext
        (congrArg (fun arrow => arrow.value.apply point) (joint_coordinate (pairSpan P ends fills X) false))
        (congrArg (fun arrow => arrow.value.apply point) (joint_coordinate (pairSpan P ends fills X) true))
    exact intoIdentity.symm ▸ (UniformFillers.identity _ Cofibrations.original).kan

variable {X Y : P.models.Obj} (f : P.models.Hom X Y)

private abbrev head := (ends false).change f
private abbrev tail := (ends true).change f
private abbrev before := (atOld P ends X false).family.projection
private abbrev after := (atOld P ends Y false).family.projection

private theorem square :
    (before P ends).thenMap (S.change f) = (head P ends f).value.thenMap (after P ends) :=
  Map.equal_of_apply_eq fun point => ((head P ends f).over point).symm

private def pairedArrow :
    FamilyMap (endpointPair (atOld P ends X)).family.projection (endpointPair (atOld P ends Y)).family.projection (S.change f) :=
  pairMap (head P ends f) (reindexArrow (tail P ends f) (before P ends) (after P ends) (head P ends f).value (square P ends f))

private theorem paired_coordinate (side : Bool) {d : Nat} (point : (endpointPair (atOld P ends X)).family.total.At d) :
    (endpointProjection (ends := atOld P ends Y) side).value.apply ((pairedArrow P ends f).value.apply point) =
      ((ends side).change f).value.apply ((endpointProjection (ends := atOld P ends X) side).value.apply point) := by
  cases side with
  | false =>
    exact congrArg (fun move => move.apply point)
      (pairMap_first (body := (atOld P ends Y true).reindex (after P ends)) (head P ends f) (reindexArrow (tail P ends f) (before P ends) (after P ends)
        (head P ends f).value (square P ends f)))
  | true =>
    exact reads (tail P ends f) (before P ends) (after P ends) (head P ends f).value (square P ends f) _

private abbrev spans := SignatureNativeVaryingReedySpans.category ends

private def move : (spans P ends).Hom (span P ends fills X) (span P ends fills Y) where
  middle := ⟨f, pairedArrow P ends f⟩
  signed side := SignatureNativePrefixUniverseModels.Arrow.ext
    ((P.models.then_id f).trans (P.models.id_then f).symm) (Map.equal_of_apply_eq (paired_coordinate P ends f side))

/-- The two actual endpoint projections form a canonical jointly
    fibrant span on the common-parameter pair, functorially in the
    original native earlier arrows. -/
def sectionFunctor : Functor P.models (spans P ends) where
  obj := span P ends fills
  map := move P ends fills
  map_id X := Move.ext ends (SignatureNativePrefixUniverseModels.Arrow.ext rfl (Map.equal_of_apply_eq fun point =>
    endpointPair_ext ((paired_coordinate P ends (P.models.id X) false point).trans
      (congrArg (fun map => map.apply ((endpointProjection false).value.apply point)) ((ends false).map_id X)))
      ((paired_coordinate P ends (P.models.id X) true point).trans
        (congrArg (fun map => map.apply ((endpointProjection true).value.apply point)) ((ends true).map_id X)))))
  map_comp f g := Move.ext ends (SignatureNativePrefixUniverseModels.Arrow.ext rfl (Map.equal_of_apply_eq fun point =>
    endpointPair_ext (((paired_coordinate P ends (P.models.thenDo f g) false point).trans
      (congrArg (fun map => map.apply ((endpointProjection false).value.apply point)) ((ends false).map_comp f g))).trans
      (((paired_coordinate P ends g false ((pairedArrow P ends f).value.apply point)).trans
        (congrArg ((ends false).change g).value.apply (paired_coordinate P ends f false point))).symm))
      (((paired_coordinate P ends (P.models.thenDo f g) true point).trans
        (congrArg (fun map => map.apply ((endpointProjection true).value.apply point)) ((ends true).map_comp f g))).trans
        (((paired_coordinate P ends g true ((pairedArrow P ends f).value.apply point)).trans
          (congrArg ((ends true).change g).value.apply (paired_coordinate P ends f true point))).symm))))

theorem section_marked (preserves : ∀ side, SignatureNativeCheckedEndpointMatchingUniform.Preserves (P := P) (ends side))
    (mark : P.Marked f) :
    SignatureNativeVaryingSignedSpanCategory.Marked ends ((sectionFunctor P ends fills).map f) :=
  ⟨mark, ⟨pairUniform (fun side => (ends side).change f) (pairedArrow P ends f)
    (fun side {d} point => by
      cases side
      · exact paired_coordinate P ends f false point
      · exact paired_coordinate P ends f true point)
    (fun side => Classical.choice (preserves side f mark))⟩⟩

/-- Forget exactly the middle carrier of the span down to its old
    native prefix. -/
def forget : Functor (spans P ends) P.models :=
  (SignatureNativeVaryingReedySpans.forget ends).comp (SignatureNativeVaryingSignedSpanCategory.forget ends)

private def intoPair (X : JointSpan ends) :
    (spans P ends).Hom X ((sectionFunctor P ends fills).obj X.span.middle.old) where
  middle := write X.span.middle.old (joint (readSpan ends X.span))
  signed side := SignatureNativePrefixUniverseModels.Arrow.ext
    (congrArg (fun old => P.models.thenDo old (P.models.id X.span.middle.old)) (X.span.overId side).symm)
    ((congrArg FamilyMap.value (joint_coordinate (readSpan ends X.span) side)).trans
      (congrArg (X.span.leg side).value.value.thenMap ((ends side).map_id X.span.middle.old)).symm)

private theorem intoPair_natural {X Y : JointSpan ends} (f : (spans P ends).Hom X Y) :
    (spans P ends).thenDo f (intoPair P ends fills Y) =
      (spans P ends).thenDo (intoPair P ends fills X) ((sectionFunctor P ends fills).map f.middle.old) := by
  apply Move.ext ends
  refine SignatureNativePrefixUniverseModels.Arrow.ext
    ((P.models.then_id f.middle.old).trans (P.models.id_then f.middle.old).symm) ?_
  apply Map.equal_of_apply_eq
  intro d point
  have coordinate (side : Bool) :
      (endpointProjection (ends := atOld P ends Y.span.middle.old) side).value.apply
        ((joint (readSpan ends Y.span)).value.apply (f.middle.value.value.apply point)) =
      (endpointProjection (ends := atOld P ends Y.span.middle.old) side).value.apply
        ((pairedArrow P ends f.middle.old).value.apply ((joint (readSpan ends X.span)).value.apply point)) :=
    (congrArg (fun map => map.value.apply (f.middle.value.value.apply point))
      (joint_coordinate (readSpan ends Y.span) side)).trans
      ((congrArg (fun map => (SignatureNativePrefixUniverseModels.Arrow.value map).value.apply point)
        (f.signed side)).trans
          (((paired_coordinate P ends f.middle.old side _).trans
            (congrArg ((ends side).change f.middle.old).value.apply
              (congrArg (fun map => map.value.apply point) (joint_coordinate (readSpan ends X.span) side)))).symm))
  exact endpointPair_ext (coordinate false) (coordinate true)

/-- Simultaneous evaluation of the two original endpoint names is a
    natural collapse to the canonical pair span over the same old model. -/
def collapse : Transformation (Nerve.identity (spans P ends)) ((forget P ends).comp (sectionFunctor P ends fills)) where
  component := intoPair P ends fills
  natural := intoPair_natural P ends fills

theorem collapse_marked (X : JointSpan ends) :
    SignatureNativeVaryingSignedSpanCategory.Marked ends ((collapse P ends fills).component X) := by
  let recorded := readSpan ends X.span
  let project := (endpointProjection (ends := atOld P ends X.span.middle.old) false).value
  have same : (joint recorded).value.thenMap project = (recorded.leg false).value :=
    congrArg (fun arrow : SignatureNativeUniverseRoofs.Arrow recorded.apex ((ends false).family X.span.middle.old) =>
      arrow.value) (joint_coordinate recorded false)
  have compared : UniformFillers (over := (joint recorded).value.thenMap project) Cofibrations.original :=
    Eq.mpr (congrArg (fun map => UniformFillers (over := map) Cofibrations.original) same)
      (Classical.choice (recorded.cover false))
  exact (write_marked X.span.middle.old (joint recorded)).mpr
    ⟨SignatureUniformCancellation.cancel (joint recorded).value project compared
      (endpointUniform (atOld P ends X.span.middle.old) (fills X.span.middle.old) false) X.kan⟩

end
end NatCubical.Glue.Sections.SignatureNativeVaryingEndpointPairSpans
