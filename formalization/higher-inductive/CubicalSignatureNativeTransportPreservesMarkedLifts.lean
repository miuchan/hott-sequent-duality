import CubicalSignatureNativeSpanCylinderRoutes
import CubicalSignatureNativeMarkedLineTableReindexing
import CubicalSignatureNativeMarkedSpanReindexing

namespace NatCubical.Glue.Sections.SignatureNativeTransportPreservesMarkedLifts

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model)
open SignatureNativePrefixCylinders (cylinder)
open SignatureNativeVaryingReedySpans (JointSpan transport)
open SignatureNativeVaryingTransportRoutes (Way)
open SignatureNativeVaryingSpanCylinder (display signedArrow signedPullback)
open SignatureNativeSpanCylinderRoutes (SignedCylinderMap render readCylinder render_read_value render_post render_injective read_value_eq read_render)
open SignatureNativeCodeLineTableMatching (matching)
open SignatureNativeMarkedLineTableReindexing (object projection rawFactor rawFactor_signed rawFactor_projection rawFactor_unique)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open RoofLocalization (Inverse)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  {X : P.models.Obj} (Y : Model ends) (f : P.models.Hom X Y.old)
  (fills : ∀ side, UniformFillers (over := matching ((ends side).change f)) Cofibrations.original)

private abbrev spans := SignatureNativeVaryingReedySpans.category ends
private abbrev line := object Y f fills
private abbrev lineProjection := projection Y f fills
private abbrev renderedProjection := (transport ends).map (lineProjection Y f fills)

section Factor

variable {Z : JointSpan ends} (g : Way Z Y) (k : P.models.Hom Z.span.middle.old X)
  (agrees : g.middle.old = P.models.thenDo k f)

private abbrev over := (display ends Z.span).data.project
private abbrev embed (i : Bool) := (signedArrow ends Z.span i).total
private abbrev charts (i : Bool) := signedPullback ends Z.span i

private def receiver : FamilyMap (over (Z := Z)) Y.native.projection ((cylinder S).change (P.models.thenDo k f)) :=
  ⟨(render g).display.value, fun point =>
    ((render g).display.over point).trans (congrArg (fun a => ((cylinder S).change a).apply ((over (Z := Z)).apply point)) agrees)⟩

include agrees in
private theorem receiver_signed (side : Bool) :
    (embed (Z := Z) side).value.thenMap (receiver Y f g k agrees).value =
      ((ends side).change (P.models.thenDo k f)).value.thenMap (Y.includeEnd side).value :=
  ((render g).signs side).trans (congrArg (fun a => ((ends side).change a).value.thenMap (Y.includeEnd side).value) agrees)

private def lifted : SignedCylinderMap (Z := Z) (Y := line Y f fills) k where
  display := rawFactor Y f fills (over (Z := Z)) embed charts k (receiver Y f g k agrees) (receiver_signed Y f g k agrees)
  signs := rawFactor_signed Y f fills (over (Z := Z)) embed charts k (receiver Y f g k agrees) (receiver_signed Y f g k agrees)

/-- Factor an arbitrary original span route through transport of the
    actual marked relative line lift. The factor is read at the
    generic clock of the complete factored raw cylinder. -/
def factor : Way Z (line Y f fills) :=
  readCylinder (lifted Y f fills g k agrees)

theorem factor_earlier : (factor Y f fills g k agrees).middle.old = k := rfl

theorem factor_commutes :
    spans.thenDo (factor Y f fills g k agrees) (renderedProjection Y f fills) = g := by
  apply render_injective agrees.symm
  exact (render_post (factor Y f fills g k agrees) (lineProjection Y f fills)).trans
    ((congrArg (fun m => m.thenMap (lineProjection Y f fills).native.value.value)
      (render_read_value (lifted Y f fills g k agrees))).trans
      (rawFactor_projection Y f fills (over (Z := Z)) embed charts k (receiver Y f g k agrees) (receiver_signed Y f g k agrees)))

variable (candidate : Way Z (line Y f fills)) (before : candidate.middle.old = k)

private def candidateRaw : FamilyMap (over (Z := Z)) (line Y f fills).native.projection ((cylinder S).change k) :=
  ⟨(render candidate).display.value, fun point =>
    ((render candidate).display.over point).trans
      (congrArg (fun a => ((cylinder S).change a).apply ((over (Z := Z)).apply point)) before)⟩

include before in
private theorem candidateRaw_signed (side : Bool) :
    (embed (Z := Z) side).value.thenMap (candidateRaw Y f fills k candidate before).value =
      ((ends side).change k).value.thenMap ((line Y f fills).includeEnd side).value :=
  ((render candidate).signs side).trans
    (congrArg (fun a => ((ends side).change a).value.thenMap ((line Y f fills).includeEnd side).value) before)

include before in
/-- Uniqueness for every leading earlier arrow, without requiring
    that arrow or either of the signed endpoint changes be Cartesian.
    Transport sends the original relative table projection to a
    Cartesian arrow of the varying jointly fibrant span category. -/
theorem factor_unique
    (commutes : spans.thenDo candidate (renderedProjection Y f fills) = g) :
    candidate = factor Y f fills g k agrees := by
  have equation : (candidateRaw Y f fills k candidate before).value.thenMap (lineProjection Y f fills).native.value.value =
      (receiver Y f g k agrees).value :=
    (render_post candidate (lineProjection Y f fills)).symm.trans
      (congrArg (fun a => (render a).display.value) commutes)
  have exactRaw := rawFactor_unique Y f fills (over (Z := Z)) embed charts k (receiver Y f g k agrees)
    (receiver_signed Y f g k agrees) (candidateRaw Y f fills k candidate before)
    (candidateRaw_signed Y f fills k candidate before) equation
  exact (read_render candidate).symm.trans
    (read_value_eq (render candidate) (lifted Y f fills g k agrees) before (congrArg FamilyMap.value exactRaw))

end Factor

section Comparison

variable (priorMark : P.Marked f)

private abbrev spanPullback :=
  SignatureNativeMarkedSpanReindexing.object ((transport ends).obj Y) f fills priorMark
private abbrev spanProjection :=
  SignatureNativeMarkedSpanReindexing.project ((transport ends).obj Y) f fills priorMark
private abbrev reindexedLine := (transport ends).obj (line Y f fills)

/-- Compare the actual trajectory of the marked line lift with the
    mixed endpoint-pair pullback of the receiving span. -/
def compare : spans.Hom (reindexedLine Y f fills) (spanPullback Y f fills priorMark) :=
  SignatureNativeMarkedSpanReindexing.factor ((transport ends).obj Y) f fills priorMark
    (renderedProjection Y f fills) (P.models.id X) (P.models.id_then f).symm

theorem compare_earlier : (compare Y f fills priorMark).middle.old = P.models.id X :=
  SignatureNativeMarkedSpanReindexing.factor_earlier _ _ _ _ _ _ _

theorem compare_projection :
    spans.thenDo (compare Y f fills priorMark) (spanProjection Y f fills priorMark) = renderedProjection Y f fills :=
  SignatureNativeMarkedSpanReindexing.factor_reads _ _ _ _ _ _ _

private def reconstruct : spans.Hom (spanPullback Y f fills priorMark) (reindexedLine Y f fills) :=
  factor Y f fills (spanProjection Y f fills priorMark) (P.models.id X) (P.models.id_then f).symm

private theorem reconstruct_earlier : (reconstruct Y f fills priorMark).middle.old = P.models.id X := rfl

private theorem reconstruct_projection :
    spans.thenDo (reconstruct Y f fills priorMark) (renderedProjection Y f fills) = spanProjection Y f fills priorMark :=
  factor_commutes _ _ _ _ _ _

/-- Transport of the genuine marked line reindexing and the genuine
    mixed reindexing of its span are strictly isomorphic in the
    varying jointly fibrant span category. The isomorphism keeps
    both new signed families and their old projection exactly. -/
def compareInverse : Inverse (E := spans) (compare Y f fills priorMark) where
  inv := reconstruct Y f fills priorMark
  forward_inv := by
    let candidate := spans.thenDo (compare Y f fills priorMark) (reconstruct Y f fills priorMark)
    have earlier : candidate.middle.old = P.models.id X :=
      (congrArg (fun g => P.models.thenDo g (reconstruct Y f fills priorMark).middle.old)
        (compare_earlier Y f fills priorMark)).trans
        ((congrArg (P.models.thenDo (P.models.id X)) (reconstruct_earlier Y f fills priorMark)).trans (P.models.id_then _))
    have reads : spans.thenDo candidate (renderedProjection Y f fills) = renderedProjection Y f fills :=
      (spans.assoc _ _ _).trans ((congrArg (spans.thenDo (compare Y f fills priorMark))
        (reconstruct_projection Y f fills priorMark)).trans (compare_projection Y f fills priorMark))
    let h := renderedProjection Y f fills
    let k := P.models.id X
    let equation : h.middle.old = P.models.thenDo k f := (P.models.id_then f).symm
    exact (factor_unique Y f fills h k equation candidate earlier reads).trans
      (factor_unique Y f fills h k equation (spans.id (reindexedLine Y f fills)) rfl (spans.id_then _)).symm
  inv_forward := by
    let candidate := spans.thenDo (reconstruct Y f fills priorMark) (compare Y f fills priorMark)
    have earlier : candidate.middle.old = P.models.id X :=
      (congrArg (fun g => P.models.thenDo g (compare Y f fills priorMark).middle.old)
        (reconstruct_earlier Y f fills priorMark)).trans
        ((congrArg (P.models.thenDo (P.models.id X)) (compare_earlier Y f fills priorMark)).trans (P.models.id_then _))
    have reads : spans.thenDo candidate (spanProjection Y f fills priorMark) = spanProjection Y f fills priorMark :=
      (spans.assoc _ _ _).trans ((congrArg (spans.thenDo (reconstruct Y f fills priorMark))
        (compare_projection Y f fills priorMark)).trans (reconstruct_projection Y f fills priorMark))
    let h := spanProjection Y f fills priorMark
    let k := P.models.id X
    let equation : h.middle.old = P.models.thenDo k f := (P.models.id_then f).symm
    exact (SignatureNativeMarkedSpanReindexing.factor_unique ((transport ends).obj Y) f fills priorMark
      h k equation candidate earlier reads).trans
      (SignatureNativeMarkedSpanReindexing.factor_unique ((transport ends).obj Y) f fills priorMark
        h k equation (spans.id (spanPullback Y f fills priorMark)) rfl (spans.id_then _)).symm

end Comparison
end
end NatCubical.Glue.Sections.SignatureNativeTransportPreservesMarkedLifts
