import CubicalSignatureNativeAttachmentRoofCompletion
import CubicalSignatureNativeCheckedLoopAttachmentModels
import CubicalSignatureNativeSmallAttachmentProducts
import CubicalSignatureNativeRawTorusInitiality

namespace NatCubical.Glue.Sections.SignatureNativeAttachmentMatchingLift

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model)
open SignatureNativeAttachmentRoofCompletion (Match retained)
open SignatureNativeKanLeftLifting (Lifts comp)
open SignatureNativeKanLeftFrobenius (of_iso)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths} {attached : Attachment arity}
  (source : Model attached) {old : P.models.Obj} (leg : P.models.Hom old source.old)

/-- An isomorphism on the earlier arity identifies the exact left
    matching object with the original completed source display. -/
def matchingChart (change : Iso (arity.space old) (arity.space source.old))
    (forward : change.forward = arity.change leg) : Iso source.total (Match source leg) where
  forward := ⟨fun point =>
    ⟨(point, change.backward.apply (source.project.apply point)),
      (congrArg (fun map => map.apply (change.backward.apply (source.project.apply point))) forward).symm.trans
        (change.forward_backward (source.project.apply point))⟩,
    fun point sub => Subtype.ext (Prod.ext rfl
      ((change.backward.natural (source.project.apply point) sub).trans
        (congrArg change.backward.apply (source.project.natural point sub))))⟩
  backward := retained source leg
  backward_forward _ := rfl
  forward_backward point := Subtype.ext (Prod.ext rfl
    ((congrArg change.backward.apply point.property.symm).trans
      ((congrArg (fun map => change.backward.apply (map.apply point.val.2)) forward).symm.trans
        (change.backward_forward point.val.2))))

/-- Under isomorphic change of arity and raw attachment, the raw
    matching map lifts whenever the source name itself lifts. -/
theorem liftsOfIsomorphicTransport
    (change : Iso (arity.space old) (arity.space source.old)) (changeReads : change.forward = arity.change leg)
    (raw : Iso (attached.total old) (attached.total source.old))
    (rawReads : raw.forward = (attached.map leg).value) (nameLifts : Lifts source.name.value) :
    Lifts (SignatureNativeAttachmentRoofCompletion.matchingSeed source leg).project := by
  let chart := matchingChart source leg change changeReads
  have reads : (raw.forward.thenMap source.name.value).thenMap chart.forward =
      (SignatureNativeAttachmentRoofCompletion.matchingSeed source leg).project := by
    apply Map.equal_of_apply_eq
    intro d point
    apply Subtype.ext
    have moved := congrArg (fun map => map.apply point) rawReads
    exact Prod.ext (congrArg source.name.value.apply moved)
      ((congrArg (fun value => change.backward.apply (source.project.apply (source.name.value.apply value))) moved).trans
        ((congrArg change.backward.apply
          ((source.name.over ((attached.map leg).value.apply point)).trans ((attached.map leg).over point))).trans
          ((congrArg (fun map => change.backward.apply (map.apply ((attached.project old).apply point))) changeReads).symm.trans
            (change.backward_forward ((attached.project old).apply point)))))
  have intoSource : Lifts (raw.forward.thenMap source.name.value) := comp (of_iso raw) nameLifts
  have intoMatching : Lifts ((raw.forward.thenMap source.name.value).thenMap chart.forward) :=
    comp intoSource (of_iso chart)
  rw [← reads]
  exact @intoMatching

private def loopTransport {A D : Context.{u}} (change : Iso A D) :
    Iso (SignatureNativePrefixLoopAttachment.attachment A) (SignatureNativePrefixLoopAttachment.attachment D) where
  forward := (SignatureNativePrefixLoopAttachment.mapAlong change.forward).value
  backward := (SignatureNativePrefixLoopAttachment.mapAlong change.backward).value
  backward_forward point := Prod.ext (change.backward_forward point.1) rfl
  forward_backward point := Prod.ext (change.forward_backward point.1) rfl

/-- The checked loop carries the identical signed clock along any
    earlier arrow whose evaluated arity change is an isomorphism. -/
theorem loop {scope : SignatureKaposiKovacsSyntax.Scope.{u}}
    (site : SignatureNativePrefixLexicalSites.Site P.paths scope)
    (source : Model (SignatureNativeCheckedLoopAttachmentModels.attached site))
    {old : P.models.Obj} (leg : P.models.Hom old source.old)
    (change : Iso (site.input.space old) (site.input.space source.old))
    (reads : change.forward = site.input.change leg) (nameLifts : Lifts source.name.value) :
    Lifts (SignatureNativeAttachmentRoofCompletion.matchingSeed source leg).project :=
  liftsOfIsomorphicTransport source leg change reads (loopTransport change)
    (congrArg (fun map => (SignatureNativePrefixLoopAttachment.mapAlong map).value) reads) nameLifts

open SignatureNativePrefixRelativeMapSpaces (Product tensor)

private def productTransport {A D : Context.{u}} (cell : Context.{u}) (change : Iso A D) :
    Iso (Product A cell) (Product D cell) where
  forward := tensor change.forward (Map.identityMap cell)
  backward := tensor change.backward (Map.identityMap cell)
  backward_forward point := Prod.ext (change.backward_forward point.1) rfl
  forward_backward point := Prod.ext (change.forward_backward point.1) rfl

/-- A fixed product attachment uses the same chart, leaving its entire
    cell coordinate fixed. -/
theorem product (cell : Context.{u})
    (source : Model (SignatureNativeSmallAttachmentProducts.attachment arity cell))
    {old : P.models.Obj} (leg : P.models.Hom old source.old)
    (change : Iso (arity.space old) (arity.space source.old))
    (reads : change.forward = arity.change leg) (nameLifts : Lifts source.name.value) :
    Lifts (SignatureNativeAttachmentRoofCompletion.matchingSeed source leg).project :=
  liftsOfIsomorphicTransport source leg change reads (productTransport cell change)
    (congrArg (fun map => tensor map (Map.identityMap cell)) reads) nameLifts

/-- The actual raw torus case holds for its literal four-face shape. -/
theorem torus
    (source : Model (SignatureNativeRawTorusInitiality.attached arity))
    {old : P.models.Obj} (leg : P.models.Hom old source.old)
    (change : Iso (arity.space old) (arity.space source.old))
    (reads : change.forward = arity.change leg) (nameLifts : Lifts source.name.value) :
    Lifts (SignatureNativeAttachmentRoofCompletion.matchingSeed source leg).project :=
  liftsOfIsomorphicTransport source leg change reads (productTransport _ change)
    (congrArg (fun map => tensor map (Map.identityMap _)) reads) nameLifts

end
end NatCubical.Glue.Sections.SignatureNativeAttachmentMatchingLift
