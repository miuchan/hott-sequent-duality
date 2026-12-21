import CubicalSignatureNativeCheckedPointedDisplays

namespace NatCubical.Glue.Sections.SignatureNativeCheckedLoopDisplays

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixGuardedFieldReference (retained_exact retained_family selected_value)
open SignatureNativeCheckedPointedDisplays (Underlying Pointed chosenFamily out_change retag_comp point fromPoint
  fromPoint_reads ofArrow)
open SignatureNativeCheckedLoopArrows (read_projects read_change read_injective ofAttachment readsAttachment)
open SignatureNativeCheckedPointedLoop (AdmitsPoint installed code endpointRead)
open SignatureNativeCheckedLoopAttachment (attachmentMap attachment_point fromAttachment attachment_from)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativePrefixLoopAttachment (Loop projection vertex mapAlong mapAlong_point)
open SignatureNativePrefixUniverseModels (Arrow)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}}
  (site : Site P.paths scope) (host : Host.{u}) (accepted : AdmitsPoint site host)

abbrev Models := (installed site host accepted).models.Obj

private abbrev declaration := SignatureNativeCheckedPointedUniverse.declaration site host

abbrev underlying (model : Models site host accepted) : Underlying site := model.old.old

abbrev loopFamily (X : Pointed site host) := (code site host).endpoint.family X

theorem displayed (X : Pointed site host) : loopFamily site host X = X.old.family :=
  (retained_family (declaration site host) X).trans (chosenFamily site host X.old)

private abbrev out (X : Pointed site host) := readSame (displayed site host X).symm

private theorem change_out {X Y : Pointed site host}
    (f : (SignatureNativeCheckedPointedUniverse.installed site host).models.Hom X Y) :
    ((code site host).endpoint.change f).value.thenMap (out site host Y) =
      (out site host X).thenMap f.old.value.value := by
  let a := retained_family (declaration site host) X
  let b := retained_family (declaration site host) Y
  let s := chosenFamily site host X.old
  let t := chosenFamily site host Y.old
  have high : ((code site host).endpoint.change f).value.thenMap (readSame b.symm) =
      (readSame a.symm).thenMap ((SignatureNativeCheckedPointedDisplays.endpoint site host).change f.old).value :=
    read_change (P := (SignatureNativeCheckedPointedUniverse.installed site host).paths) f
      (retained_exact (declaration site host)).symm
  exact (congrArg ((code site host).endpoint.change f).value.thenMap (retag_comp t.symm b.symm).symm).trans
    ((congrArg (fun name => name.thenMap (readSame t.symm)) high).trans
      ((congrArg (readSame a.symm).thenMap (out_change site host f.old)).trans
        (congrArg (fun name => name.thenMap f.old.value.value) (retag_comp s.symm a.symm))))

/-- An arbitrary chosen small display over the earlier arity can carry
    the written point and loop precisely by a map from the attachment. -/
abbrev Attached (X : Underlying site) :=
  FamilyMap (projection (site.input.space X.old)) X.projection (Map.identityMap _)

variable (X : Models site host accepted)

def readAttachment : Attached site (underlying site host accepted X) :=
  ⟨(attachmentMap site host accepted X).value.thenMap (out site host X.old), fun point =>
    (congrArg (fun map => map.apply ((attachmentMap site host accepted X).value.apply point))
      (read_projects (displayed site host X.old).symm)).trans ((attachmentMap site host accepted X).over point)⟩

theorem reads_point :
    (vertex (site.input.space X.old.old.old)).thenMap (readAttachment site host accepted X).value = point site host X.old := by
  have first := attachment_point site host accepted X
  have second := selected_value (declaration site host) accepted X.old
  let same := retained_family (declaration site host) X.old
  exact ((congrArg (fun map => map.thenMap (out site host X.old)) (first.trans second))).trans
    (congrArg X.old.value.thenMap (retag_comp (displayed site host X.old).symm same))

section Construct

variable (Y : Underlying site) (attached : Attached site Y)

private abbrev rawPoint := (Loop.read attached).point
private abbrev atPoint := fromPoint site host Y (rawPoint site Y attached) (Loop.read attached).pointOver

private def shifted : FamilyMap (projection (site.input.space Y.old))
    ((loopFamily site host (atPoint site host Y attached)).family.projection) (Map.identityMap _) :=
  let same := displayed site host (atPoint site host Y attached)
  ⟨attached.value.thenMap (readSame same), fun point =>
    (congrArg (fun map => map.apply (attached.value.apply point)) (read_projects same)).trans (attached.over point)⟩

private theorem shifted_point :
    (Loop.read (shifted site host Y attached)).point = (endpointRead site host accepted).value.map (atPoint site host Y attached) := by
  let model := atPoint site host Y attached
  let one := retained_family (declaration site host) model
  let two := chosenFamily site host Y
  exact (congrArg (rawPoint site Y attached).thenMap (retag_comp one two).symm).trans
    (selected_value (declaration site host) accepted model).symm

/-- Realize any attached loop in the actual model of the three written
    declarations, over the given earlier model and universe display. -/
def fromDisplay : Models site host accepted :=
  fromAttachment site host accepted (atPoint site host Y attached) (shifted site host Y attached)
    (shifted_point site host accepted Y attached)

theorem fromDisplay_old : underlying site host accepted (fromDisplay site host accepted Y attached) = Y := rfl

theorem read_from :
    readAttachment site host accepted (fromDisplay site host accepted Y attached) = attached := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  have reads := attachment_from site host accepted (atPoint site host Y attached) (shifted site host Y attached)
    (shifted_point site host accepted Y attached)
  let same := displayed site host (atPoint site host Y attached)
  exact (congrArg (fun packet => (readSame same.symm).apply (packet.value.apply point)) reads).trans
    (congrArg (fun map => map.apply (attached.value.apply point)) (retag_comp same.symm same))

end Construct

variable {X} {Y : Models site host accepted}
  (f : Arrow (underlying site host accepted X) (underlying site host accepted Y))

/-- The attachment equation over the actual old arity map is the
    preservation law for the ordinary underlying family map. -/
def Commutes : Prop :=
  (readAttachment site host accepted X).value.thenMap f.value.value =
    (mapAlong (site.input.change f.old)).value.thenMap (readAttachment site host accepted Y).value

include f in
private theorem point_preserved (preserves : Commutes site host accepted f) :
    (point site host X.old).thenMap f.value.value =
      (site.input.change f.old).thenMap (point site host Y.old) := by
  let g := site.input.change f.old
  let v := vertex (site.input.space X.old.old.old)
  exact (congrArg (fun m => m.thenMap f.value.value) (reads_point site host accepted X)).symm.trans
    ((congrArg v.thenMap preserves).trans
      ((congrArg (fun m => m.thenMap (readAttachment site host accepted Y).value) (mapAlong_point g)).trans
        (congrArg g.thenMap (reads_point site host accepted Y))))

private theorem normalized_square
    (old : (SignatureNativeCheckedPointedUniverse.installed site host).models.Hom X.old Y.old) :
    ((attachmentMap site host accepted X).value.thenMap ((code site host).endpoint.change old).value =
      (mapAlong (site.input.change old.old.old)).value.thenMap (attachmentMap site host accepted Y).value) ↔
      Commutes site host accepted old.old := by
  have first : ((attachmentMap site host accepted X).value.thenMap ((code site host).endpoint.change old).value).thenMap
      (out site host Y.old) = (readAttachment site host accepted X).value.thenMap old.old.value.value :=
    congrArg (attachmentMap site host accepted X).value.thenMap (change_out site host old)
  constructor
  · intro preserved
    exact first.symm.trans (congrArg (fun map => map.thenMap (out site host Y.old)) preserved)
  · intro preserved
    apply Map.equal_of_apply_eq
    intro d point
    apply read_injective (displayed site host Y.old).symm
    exact congrArg (fun map => map.apply point) (first.trans preserved)

/-- The ordinary underlying arrow with its attachment triangle gives
    the unique arrow of the actual checked signature over that arrow. -/
def fromArrow (preserves : Commutes site host accepted f) :
    (installed site host accepted).models.Hom X Y :=
  let old := ofArrow site host f (point_preserved site host accepted f preserves)
  ofAttachment site host accepted old ((normalized_square site host accepted old).2 preserves)

theorem fromArrow_old (preserves : Commutes site host accepted f) :
    (fromArrow site host accepted f preserves).old.old = f := rfl

theorem arrow_reads (arrow : (installed site host accepted).models.Hom X Y) :
    Commutes site host accepted arrow.old.old :=
  (normalized_square site host accepted arrow.old).1 (readsAttachment site host accepted arrow)

theorem arrows_ext {one two : (installed site host accepted).models.Hom X Y}
    (under : one.old.old = two.old.old) : one = two :=
  SignatureNativePrefixGuardedEndpoints.Arrow.ext (SignatureNativePrefixGuardedEndpoints.Arrow.ext under)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedLoopDisplays
