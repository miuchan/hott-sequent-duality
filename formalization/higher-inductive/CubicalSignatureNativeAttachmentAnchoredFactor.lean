import CubicalSignatureNativeKanGraphFactorization
import CubicalSignatureNativeSmallAttachmentHypercovers
import CubicalSignatureLocalizedCocyclePresentation

namespace NatCubical.Glue.Sections.SignatureNativeAttachmentAnchoredFactor

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeKanGraphFactorization
  (nativeModel nativeLeft nativeRight nativeLeft_preserves nativeRight_preserves nativeLeft_uniform
   nativeAnchor nativeAnchorLeft nativeAnchorLeft_uniform nativeAnchorLeft_preserves nativeAnchorInto
   nativeAnchorInto_left nativeAnchorInto_right nativeAnchorSeed nativeAnchorLeft_reads)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open OperationalHypercovers (Cocycle)
open GuardedCarrierReflection
open RoofLocalization (Inverse)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} {attached : Attachment arity}
  {X Y : Model attached} (f : Arrow X Y) (smallX : Small.{u} X.total) (smallY : Small.{u} Y.total)

abbrev anchorFamily := nativeAnchor f.display.value X.family.kan smallX smallY
abbrev anchorMap := nativeAnchorLeft f.display.value X.family.kan smallX smallY
abbrev factorFamily := nativeModel f.display.value X.family.kan Y.family.kan smallX smallY
abbrev intoMap := nativeAnchorInto f.display.value X.family.kan Y.family.kan smallX smallY
private abbrev leftMap := nativeLeft f.display.value X.family.kan Y.family.kan smallX smallY
private abbrev rightMap := nativeRight f.display.value X.family.kan Y.family.kan smallX smallY

/-- Start the anchor at the constant path on the old complete
    attachment. A later reselection may change this name over X. -/
def initialName :
    FamilyMap (attached.project X.old) (anchorFamily f smallX smallY).family.projection (Map.identityMap _) where
  value := X.name.value.thenMap (nativeAnchorSeed f.display.value X.family.kan smallX smallY)
  over point :=
    ((anchorMap f smallX smallY).over
      ((nativeAnchorSeed f.display.value X.family.kan smallX smallY).apply (X.name.value.apply point))).symm.trans
    ((congrArg (fun m => X.project.apply (m.apply (X.name.value.apply point)))
      (nativeAnchorLeft_reads f.display.value X.family.kan smallX smallY)).trans (X.name.over point))

theorem initial_reads :
    (initialName f smallX smallY).value.thenMap (anchorMap f smallX smallY).value = X.name.value :=
  congrArg X.name.value.thenMap (nativeAnchorLeft_reads f.display.value X.family.kan smallX smallY)

variable (name : FamilyMap (attached.project X.old) (anchorFamily f smallX smallY).family.projection
  (Map.identityMap (arity.space X.old)))
  (reads : name.value.thenMap (anchorMap f smallX smallY).value = X.name.value)

def anchor : Model attached :=
  ⟨⟨X.old, anchorFamily f smallX smallY⟩, name⟩

def model : Model attached :=
  ⟨⟨X.old, factorFamily f smallX smallY⟩, name.thenFamily (intoMap f smallX smallY)⟩

private theorem same_base (move : Map (anchor f smallX smallY name).total (model f smallX smallY name).total)
    (point : (anchor f smallX smallY name).total.At d)
    (square : (model f smallX smallY name).project.apply (move.apply point) =
      (anchor f smallX smallY name).project.apply point) :
    (model f smallX smallY name).project.apply (move.apply point) =
      (arity.change (P.models.id X.old)).apply ((anchor f smallX smallY name).project.apply point) :=
  square.trans (congrArg (fun map => map.apply ((anchor f smallX smallY name).project.apply point))
    (arity.change_id X.old)).symm

/-- The comparison uses the chosen free endpoint with the complete
    original graph as its matching value. -/
def into : Arrow (anchor f smallX smallY name) (model f smallX smallY name) where
  display := ⟨P.models.id X.old, ⟨(intoMap f smallX smallY).value,
    fun point => same_base f smallX smallY name (intoMap f smallX smallY).value point
      ((intoMap f smallX smallY).over point)⟩⟩
  reads := (congrArg (fun map => map.thenMap (model f smallX smallY name).name.value)
    (attached.map_id X.old)).symm

private def stationaryLeg (family : Fibrant.{u+1,u} (arity.space X.old))
    (name : FamilyMap (attached.project X.old) family.family.projection (Map.identityMap _))
    (value : FamilyMap family.family.projection X.project (Map.identityMap _))
    (reads : name.value.thenMap value.value = X.name.value) : Arrow (⟨⟨X.old, family⟩, name⟩ : Model attached) X where
  display := ⟨P.models.id X.old, ⟨value.value, fun point => (value.over point).trans
    (congrArg (fun map => map.apply (family.family.projection.apply point)) (arity.change_id X.old)).symm⟩⟩
  reads := reads.trans (congrArg (fun map => map.thenMap X.name.value) (attached.map_id X.old)).symm

include reads in
def anchorLeft : Arrow (anchor f smallX smallY name) X :=
  stationaryLeg (anchorFamily f smallX smallY) name (anchorMap f smallX smallY) reads

include reads in
def left : Arrow (model f smallX smallY name) X :=
  stationaryLeg (factorFamily f smallX smallY) (name.thenFamily (intoMap f smallX smallY))
    (leftMap f smallX smallY) ((congrArg name.value.thenMap
      (nativeAnchorInto_left f.display.value X.family.kan Y.family.kan smallX smallY)).trans reads)

include reads in
def right : Arrow (model f smallX smallY name) Y where
  display := ⟨f.old, rightMap f smallX smallY⟩
  reads := (congrArg name.value.thenMap
      (nativeAnchorInto_right f.display.value X.family.kan Y.family.kan smallX smallY)).trans
    ((congrArg (fun map => map.thenMap f.value) reads).trans f.reads)

include reads in
theorem into_left :
    (into f smallX smallY name).thenDo (left f smallX smallY name reads) =
      anchorLeft f smallX smallY name reads :=
  Arrow.ext (P.models.id_then _) (nativeAnchorInto_left f.display.value X.family.kan Y.family.kan smallX smallY)

include reads in
theorem into_right :
    (into f smallX smallY name).thenDo (right f smallX smallY name reads) =
      (anchorLeft f smallX smallY name reads).thenDo f :=
  Arrow.ext rfl (nativeAnchorInto_right f.display.value X.family.kan Y.family.kan smallX smallY)

include reads in
theorem anchor_preserves :
    (anchorLeft f smallX smallY name reads).display.value.Preserves (anchor f smallX smallY name).family.kan X.family.kan := by
  intro d box allowed
  have same : (anchorMap f smallX smallY).mapBox box = (anchorLeft f smallX smallY name reads).display.value.mapBox box :=
    Box.ext_components
      (congrArg (fun map => map.apply box.parameter) (arity.change_id X.old)).symm rfl rfl
      (fun _ _ _ => rfl)
  exact (nativeAnchorLeft_preserves f.display.value X.family.kan smallX smallY box allowed).trans
    (X.family.kan.compose_equal same _ _)

include reads in
theorem left_preserves :
    (left f smallX smallY name reads).display.value.Preserves (model f smallX smallY name).family.kan X.family.kan := by
  intro d box allowed
  have same : (leftMap f smallX smallY).mapBox box = (left f smallX smallY name reads).display.value.mapBox box :=
    Box.ext_components
      (congrArg (fun map => map.apply box.parameter) (arity.change_id X.old)).symm rfl rfl
      (fun _ _ _ => rfl)
  exact (nativeLeft_preserves f.display.value X.family.kan Y.family.kan smallX smallY box allowed).trans
    (X.family.kan.compose_equal same _ _)

include reads in
theorem right_preserves :
    (right f smallX smallY name reads).display.value.Preserves (model f smallX smallY name).family.kan Y.family.kan :=
  nativeRight_preserves f.display.value X.family.kan Y.family.kan smallX smallY

private def baseName (object : Model attached) :
    Map object.total ((arity.change (P.models.id object.old)).pullback object.project) where
  apply point := ⟨(point, object.project.apply point),
    congrArg (fun map => map.apply (object.project.apply point)) (arity.change_id object.old)⟩
  natural point sub := Subtype.ext (Prod.ext rfl (object.project.natural point sub).symm)


private theorem markedOverIdentity (family : Fibrant.{u+1,u} (arity.space X.old))
    (name : FamilyMap (attached.project X.old) family.family.projection (Map.identityMap _))
    (value : FamilyMap family.family.projection X.project (Map.identityMap _))
    (reads : name.value.thenMap value.value = X.name.value)
    (uniform : UniformFillers (over := value.value) Cofibrations.original) :
    Marked attached (stationaryLeg family name value reads) := by
  refine ⟨P.identityMarked X.old, ⟨?_⟩⟩
  exact UniformFillers.retract (larger := value.value) {
    intoDomain := Map.identityMap _
    backDomain := Map.identityMap _
    intoBase := (arity.change (P.models.id X.old)).pullbackProjection X.project
    backBase := baseName X
    intoSquare _ := rfl
    backSquare point := Subtype.ext (Prod.ext rfl (value.over point).symm)
    domainCancel _ := rfl
    baseCancel point := Subtype.ext (Prod.ext rfl (point.property.symm.trans
      (congrArg (fun map => map.apply point.val.2) (arity.change_id X.old)))) } uniform

include reads in
theorem anchor_marked : Marked attached (anchorLeft f smallX smallY name reads) :=
  markedOverIdentity (anchorFamily f smallX smallY) name (anchorMap f smallX smallY) reads
    (nativeAnchorLeft_uniform f.display.value X.family.kan smallX smallY)

include reads in
theorem left_marked : Marked attached (left f smallX smallY name reads) :=
  markedOverIdentity (factorFamily f smallX smallY) (name.thenFamily (intoMap f smallX smallY))
    (leftMap f smallX smallY) ((congrArg name.value.thenMap
      (nativeAnchorInto_left f.display.value X.family.kan Y.family.kan smallX smallY)).trans reads)
    (nativeLeft_uniform f.display.value X.family.kan Y.family.kan smallX smallY)

include reads in
def factor : Cocycle (D := category attached) (Marked attached) X Y :=
  ⟨model f smallX smallY name, left f smallX smallY name reads,
    right f smallX smallY name reads, left_marked f smallX smallY name reads⟩

include reads in
private def fromAnchor : Cocycle (D := category attached) (Marked attached) X Y :=
  ⟨anchor f smallX smallY name, anchorLeft f smallX smallY name reads,
    (anchorLeft f smallX smallY name reads).thenDo f, anchor_marked f smallX smallY name reads⟩

include reads in
/-- The anchor refinement proves equality with the existing map even
    after the attachment name is selected anew over X. -/
theorem fraction_reads :
    Localization.fraction (D := category attached) (Marked attached) (factor f smallX smallY name reads) =
      (Localization.includeMaps (D := category attached) (Marked attached)).map f := by
  let L := Localization.category (D := category attached) (Marked attached)
  let Q := Localization.includeMaps (D := category attached) (Marked attached)
  let projection := anchorLeft f smallX smallY name reads
  let marked := Localization.inverts (D := category attached) (Marked attached) projection (anchor_marked f smallX smallY name reads)
  have fromFactor := Localization.fraction_refines (D := category attached) (Marked attached)
    (before := fromAnchor f smallX smallY name reads) (after := factor f smallX smallY name reads)
    ⟨into f smallX smallY name, into_left f smallX smallY name reads, into_right f smallX smallY name reads⟩
  refine fromFactor.symm.trans ?_
  change L.thenDo marked.inv (Q.map (projection.thenDo f)) = Q.map f
  exact (congrArg (L.thenDo marked.inv) (Q.map_comp projection f)).trans
    ((L.assoc _ _ _).symm.trans ((congrArg (fun lift => L.thenDo lift (Q.map f)) marked.inv_forward).trans
      (L.id_then _)))

end
end NatCubical.Glue.Sections.SignatureNativeAttachmentAnchoredFactor
