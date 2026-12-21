import CubicalSignatureNativeReedyEndpointSpans
import CubicalSignatureLocalizationTransformations
import CubicalSignatureRoofPostLocalization

namespace NatCubical.Glue.Sections.SignatureNativeEndpointSpanReedyUnit

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow Marked)
open SignatureNativeFixedCodeLineTransport (EndpointSpan SpanMove)
open SignatureNativeEndpointSpanReedyReplacement (joint replacement joint_coordinate unit)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan category joint_commutes)
open SignatureNativeUniverseMappingPaths
  (triples literal pack unpack pack_unpack unpack_pack first last graph graph_last trajectory trajectory_last)
open SignatureNativeRelativeMappingPathContraction (QuasiInverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open BrownMappingPaths (relativeLower relativeLowerUniform endpoint)
open GuardedCarrierReflection.Localization (MarkedFactor includeMaps)
open RoofLocalization (Inverse)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A} (S : ReedySpan ends)

private abbrev X := S.span.apex
private abbrev E := SignatureNativeEndpointSpanReedyReplacement.endpointPair ends
private abbrev idX := (SignatureNativeUniverseRoofs.category A).id (X S)
private abbrev k := joint S.span
private abbrev H := triples (idX S)

private theorem literal_lower {d : Nat} {U V : Model A} {f : Arrow U V} (point : (literal f).At d) :
    V.family.total.restrict point.val.2 (CubeSub.close false) = f.value.apply point.val.1 :=
  congrArg (fun value => value.val.1) point.property

private theorem literal_base {d : Nat} {U V : Model A} {f : Arrow U V} (point : (literal f).At d) :
    point.val.2.1 = A.restrict point.val.1.1 CubeSub.weaken :=
  congrArg (fun value => value.val.2) point.property

private def projectPath : Map (literal (idX S)) (literal (k S)) where
  apply point := ⟨(point.val.1, (k S).value.apply point.val.2),
    Subtype.ext (Prod.ext
      (((k S).value.natural point.val.2 (CubeSub.close false)).trans
        (congrArg (k S).value.apply (literal_lower point)))
      (((k S).over point.val.2).trans (literal_base point)))⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((k S).value.natural point.val.2 sub.lift))

private def targetName : Map (literal (k S)) ((endpoint (E (ends := ends)).family.total false).pullback (k S).value) where
  apply point := ⟨point.val, literal_lower point⟩
  natural _ _ := Subtype.ext rfl

private abbrev readTarget := (pack (k S)).thenMap (targetName S)
private abbrev Larger := (relativeLower (k S).value).pullback (readTarget S)

private def forward : Arrow (H S) (replacement S.span).apex :=
  ⟨(pack (idX S)).thenMap ((projectPath S).thenMap (unpack (k S))), fun _ => rfl⟩

private theorem pack_forward {d : Nat} (point : (H S).family.total.At d) :
    (pack (k S)).apply ((forward S).value.apply point) = (projectPath S).apply ((pack (idX S)).apply point) :=
  pack_unpack _ _

private def into : Map (H S).family.total (Larger S) where
  apply point := by
    let old := (pack (idX S)).apply point
    have reads : (relativeLower (k S).value).apply old.val.2 = (targetName S).apply ((projectPath S).apply old) :=
      Subtype.ext (Prod.ext (literal_lower old) rfl)
    exact ⟨((forward S).value.apply point, old.val.2),
      reads.trans (congrArg (targetName S).apply (pack_forward S point)).symm⟩
  natural point sub := by
    apply Subtype.ext
    apply Prod.ext
    · exact (forward S).value.natural point sub
    · exact congrArg (fun member => member.val.2) ((pack (idX S)).natural point sub)

private theorem namePath_read {d : Nat} (point : (Larger S).At d) :
    (k S).value.apply point.val.2 = ((pack (k S)).apply point.val.1).val.2 :=
  congrArg (fun data => data.val.2) point.property

private def namePath {d : Nat} (point : (Larger S).At d) : (literal (idX S)).At d :=
  ⟨(((pack (k S)).apply point.val.1).val.1, point.val.2),
    Subtype.ext (Prod.ext (congrArg (fun data => data.val.1) point.property)
      (((k S).over point.val.2).symm.trans
        ((congrArg Sigma.fst (namePath_read S point)).trans (literal_base ((pack (k S)).apply point.val.1)))))⟩

private def back : Map (Larger S) (H S).family.total :=
  (⟨namePath S, fun point sub => Subtype.ext (Prod.ext
    (congrArg (fun member => member.val.1) ((pack (k S)).natural point.val.1 sub)) rfl)⟩ :
      Map (Larger S) (literal (idX S))).thenMap (unpack (idX S))

private theorem back_forward {d : Nat} (point : (H S).family.total.At d) :
    (back S).apply ((into S).apply point) = point := by
  have same : namePath S ((into S).apply point) = (pack (idX S)).apply point :=
    Subtype.ext (Prod.ext (congrArg (fun member => member.val.1) (pack_forward S point)) rfl)
  exact (congrArg (unpack (idX S)).apply same).trans (unpack_pack _ _)

private theorem forward_back {d : Nat} (point : (Larger S).At d) :
    (forward S).value.apply ((back S).apply point) = point.val.1 := by
  have reads : (projectPath S).apply (namePath S point) = (pack (k S)).apply point.val.1 :=
    Subtype.ext (Prod.ext rfl (namePath_read S point))
  exact (congrArg (fun member => (unpack (k S)).apply ((projectPath S).apply member))
    (pack_unpack (idX S) (namePath S point))).trans
    ((congrArg (unpack (k S)).apply reads).trans (unpack_pack _ _))

private def forwardUniform : UniformFillers (over := (forward S).value) Cofibrations.original :=
  UniformFillers.retract (larger := (relativeLower (k S).value).pullbackProjection (readTarget S))
    { intoDomain := into S
      backDomain := back S
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare := fun _ => rfl
      backSquare := forward_back S
      domainCancel := back_forward S
      baseCancel := fun _ => rfl }
    ((relativeLowerUniform (k S).value S.kan).pullback (readTarget S))

private def upperUniform : UniformFillers (over := (last (idX S)).value) Cofibrations.original :=
  (QuasiInverse.ofUniform (f := idX S) (UniformFillers.identity (X S).family.total _)).lastUniform

private def middleSpan : EndpointSpan ends where
  apex := H S
  leg side := (last (idX S)).thenFamily (S.span.leg side)
  cover side := Marked.thenMap ⟨upperUniform S⟩ (S.span.cover side)

private def leftMove : SpanMove ends (middleSpan S) S.span :=
  ⟨last (idX S), fun _ => rfl⟩

private def middle : ReedySpan ends where
  span := middleSpan S
  kan := joint_commutes (leftMove S) ▸ DependentSum.composedKan S.kan (upperUniform S).kan

private theorem last_reads {d : Nat} {U V : Model A} (f : Arrow U V) (point : (triples f).family.total.At d) :
    V.family.total.restrict ((pack f).apply point).val.2 (CubeSub.close true) = (last f).value.apply point :=
  congrArg (fun map => map.value.apply point) (trajectory_last f)

private theorem projected_upper : (forward S).thenFamily (last (k S)) = (last (idX S)).thenFamily (k S) :=
  FamilyMap.equal_of_value_eq fun point => (last_reads (k S) _).symm.trans
    ((congrArg (fun member : (literal (k S)).At _ => (E (ends := ends)).family.total.restrict member.val.2 (CubeSub.close true))
      (pack_forward S point)).trans
      (((k S).value.natural ((pack (idX S)).apply point).val.2 (CubeSub.close true)).trans
        (congrArg (k S).value.apply (last_reads (idX S) point))))

private def rightMove : SpanMove ends (middleSpan S) (replacement S.span) where
  value := forward S
  commutes side := by
    apply FamilyMap.equal_of_value_eq
    intro d point
    let proj := SignatureNativeEndpointSpanReedyReplacement.endpointProjection (ends := ends) side
    exact (congrArg proj.value.apply (congrArg (fun map => map.value.apply point) (projected_upper S))).trans
      (congrArg (fun map => map.value.apply ((last (idX S)).value.apply point)) (joint_coordinate S.span side))

private def constantMove : SpanMove ends S.span (middleSpan S) where
  value := graph (idX S)
  commutes side := congrArg (fun map => map.thenFamily (S.span.leg side)) (graph_last (idX S))

private theorem graph_path {U V : Model A} (arrow : Arrow U V)
    {d : Nat} (point : U.family.total.At d) :
    ((pack arrow).apply ((graph arrow).value.apply point)).val.2 =
      V.family.total.restrict (arrow.value.apply point) CubeSub.weaken := by
  change ((SmallDisplayedPaths.Member.decode (family := V) (line := SignatureNativeUniverseMappingPaths.line arrow) _).encode).value = _
  exact congrArg PathLine.Member.value (SmallDisplayedPaths.Member.encode_decode _)

private theorem graph_forward : (graph (idX S)).thenFamily (forward S) = graph (k S) := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  have same : (pack (k S)).apply ((forward S).value.apply ((graph (idX S)).value.apply point)) =
      (pack (k S)).apply ((graph (k S)).value.apply point) := by
    refine (pack_forward S _).trans (Subtype.ext (Prod.ext rfl ?_))
    exact (congrArg (k S).value.apply (graph_path (idX S) point)).trans
      (((k S).value.natural point CubeSub.weaken).symm.trans (graph_path (k S) point).symm)
  exact (unpack_pack _ _).symm.trans ((congrArg (unpack (k S)).apply same).trans (unpack_pack _ _))

private abbrev result := (SignatureNativeEndpointSpanReedyFunctor.replace ends).obj S.span

/-- For an already jointly fibrant span, the replacement unit factors
    through the two marked projections from actual lifted full paths. -/
def unitFactor : MarkedFactor (C := category ends) (SignatureNativeReedyEndpointSpans.marks ends)
    (show (category ends).Hom S (result S) from unit S.span) :=
  ⟨middle S, constantMove S, leftMove S, rightMove S,
    SpanMove.ext ends (graph_last (idX S)), SpanMove.ext ends (graph_forward S),
    ⟨upperUniform S⟩, ⟨forwardUniform S⟩⟩

/-- The unit on already Reedy spans is invertible at the original
    marks, without adjoining new weak equivalences. -/
def unitInverse :
    Inverse ((includeMaps (D := category ends) (SignatureNativeReedyEndpointSpans.marks ends)).map
      (show (category ends).Hom S (result S) from unit S.span)) :=
  (unitFactor S).inverse

/-- The strict unit acts by a simplicial homotopy equivalence on the
    actual target roofs based at any Reedy span. -/
def unitRoofInverse (source : ReedySpan ends) :=
  SignatureRoofPostLocalization.ofInverse (C := category ends) (SignatureNativeReedyEndpointSpans.marks ends) source
    (SignatureNativeReedyEndpointSpans.hypercovers ends)
    (show (category ends).Hom S (result S) from unit S.span) (unitInverse S)

end
end NatCubical.Glue.Sections.SignatureNativeEndpointSpanReedyUnit
