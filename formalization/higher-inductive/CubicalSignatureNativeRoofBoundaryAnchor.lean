import CubicalSignatureNativeRoofExteriorProfiles

namespace NatCubical.Glue.Sections.SignatureNativeRoofBoundaryAnchor

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles
  (category Profile profiles requests index left right leftRequest request move profile_ext leftRequest_reads)
open SignatureNativeJointMappingPathFactorization (LeftMatch matchLeft)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers)

universe u

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}
  {R A : (category arity cell X Y).Obj} (edge : (category arity cell X Y).Hom R A)

private abbrev Left (roof : (category arity cell X Y).Obj) :=
  LeftMatch (leftBase := arity.change roof.left.old) (leftOver := X.project)

private theorem left_base :
    (arity.change edge.value.old).thenMap (arity.change A.left.old) = arity.change R.left.old :=
  (arity.change_comp edge.value.old A.left.old).symm.trans (congrArg (fun f => arity.change f.old) edge.left)

private theorem right_base :
    (arity.change edge.value.old).thenMap (arity.change A.right.old) = arity.change R.right.old :=
  (arity.change_comp edge.value.old A.right.old).symm.trans (congrArg (fun f => arity.change f.old) edge.right)

/-- Change the apex index of the left request and keep the common
    exterior target coordinate. -/
def leftChange : Map (Left arity cell R) (Left arity cell A) where
  apply point := ⟨(point.val.1, (arity.change edge.value.old).apply point.val.2),
    (congrArg (fun map => map.apply point.val.2) (left_base arity cell edge)).trans point.property⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((arity.change edge.value.old).natural point.val.2 sub))

theorem leftChange_reads : (move arity cell edge).thenMap (leftRequest arity cell A) =
    (leftRequest arity cell R).thenMap (leftChange arity cell edge) := rfl

variable {d : Nat} (outer : (Left arity cell R).At d) (anchor : A.apex.total.At d)
  (reaches : (matchLeft A.left.display.value).apply anchor = (leftChange arity cell edge).apply outer)

include reaches in
private theorem right_at_root :
    Y.project.apply (A.right.value.apply anchor) = (arity.change R.right.old).apply outer.val.2 :=
  (A.right.display.value.over anchor).trans
    ((congrArg (arity.change A.right.old).apply (congrArg (fun pair => pair.val.2) reaches)).trans
      (congrArg (fun map => map.apply outer.val.2) (right_base arity cell edge)))

/-- A lift in the largest boundary face determines the right coordinate
    at the original root. Its left coordinate is the prescribed one. -/
def profile : (Profile arity cell R).At d :=
  ⟨(⟨(A.right.value.apply anchor, outer.val.2), (right_at_root arity cell edge outer anchor reaches).symm⟩, outer), rfl⟩

theorem profile_left : (leftRequest arity cell R).apply (profile arity cell edge outer anchor reaches) = outer := rfl

theorem profile_anchor :
    (move arity cell edge).apply (profile arity cell edge outer anchor reaches) = (request arity cell A).apply anchor :=
  profile_ext arity cell (congrArg (fun pair => pair.val.2) reaches).symm
    (congrArg (fun pair => pair.val.1) reaches).symm rfl

/-- The root left request and the anchor right value determine the
    entire profile, including its original input. -/
theorem profile_unique (other : (Profile arity cell R).At d)
    (leftReads : (leftRequest arity cell R).apply other = outer)
    (anchorReads : (move arity cell edge).apply other = (request arity cell A).apply anchor) :
    profile arity cell edge outer anchor reaches = other :=
  profile_ext arity cell (congrArg (fun pair => pair.val.2) leftReads).symm
    (congrArg (fun pair => pair.val.1) leftReads).symm
    (congrArg (right arity cell A).value.apply anchorReads).symm

/-- A cube substitution of the anchor determines the corresponding
    restriction of the full profile, including at an active face. -/
theorem profile_restrict {e : Nat} (sub : BoundSides.CubeSub d e)
    (after : (matchLeft A.left.display.value).apply (A.apex.total.restrict anchor sub) =
      (leftChange arity cell edge).apply ((Left arity cell R).restrict outer sub)) :
    (Profile arity cell R).restrict (profile arity cell edge outer anchor reaches) sub =
      profile arity cell edge ((Left arity cell R).restrict outer sub) (A.apex.total.restrict anchor sub) after :=
  profile_ext arity cell rfl rfl (A.right.value.natural anchor sub)

/-- Every boundary subface receives the actual projected anchor cube,
    and its two coordinates are the projections of the one root profile. -/
theorem profile_branch {S : (category arity cell X Y).Obj}
    (route : (category arity cell X Y).Hom A S) (direct : (category arity cell X Y).Hom R S)
    (through : (category arity cell X Y).thenDo edge route = direct) :
    (request arity cell S).apply (route.value.value.apply anchor) =
      (move arity cell direct).apply (profile arity cell edge outer anchor reaches) := by
  let chosen := profile arity cell edge outer anchor reaches
  have commute := (requests arity cell X Y).commutes route anchor
  have across : (move arity cell route).apply ((request arity cell A).apply anchor) =
       (move arity cell route).apply ((move arity cell edge).apply chosen) :=
    congrArg (move arity cell route).apply (profile_anchor arity cell edge outer anchor reaches).symm
  exact commute.symm.trans (across.trans (((profiles arity cell X Y).compose edge route chosen).trans
    (congrArg (fun f => (move arity cell f).apply chosen) through)))

noncomputable section BoundaryLift

private abbrev markedKan : Kan Cofibrations.original (matchLeft A.left.display.value) :=
  (Classical.choice A.cover.2 : UniformFillers Cofibrations.original).kan

variable (box : Box (matchLeft A.left.display.value) d) (ok : Cofibrations.original.allows box.extent)

/-- Lift the prescribed whole left box in the original marked boundary
    roof, using the Kan operation supplied by that original mark. -/
abbrev fillAnchor := (markedKan arity cell (A := A)).cchmFilling.fill box ok

variable (outerLine : (Left arity cell R).At (d+1))
  (fits : box.parameter = (leftChange arity cell edge).apply outerLine)

abbrev anchorReads := ((markedKan arity cell (A := A)).cchmFilling.atParameter box ok).trans fits

/-- Recover the paired root line from the original boundary filler and
    the prescribed left line, prior to filling any interior vertex. -/
abbrev pairedLine := profile arity cell edge outerLine (fillAnchor arity cell box ok)
  (anchorReads arity cell edge box ok outerLine fits)

theorem pairedLine_left :
    (leftRequest arity cell R).apply (pairedLine arity cell edge box ok outerLine fits) = outerLine := rfl

theorem fillAnchor_cap :
    A.apex.total.restrict (fillAnchor arity cell box ok) (BoundSides.CubeSub.close false) = box.cap :=
  (markedKan arity cell (A := A)).cchmFilling.lower box ok

theorem fillAnchor_wall {n : Nat} (sub : BoundSides.CubeSub d n) (showing : box.extent.holds sub) :
    A.apex.total.restrict (fillAnchor arity cell box ok) sub.lift = box.side.value sub showing :=
  (markedKan arity cell (A := A)).cchmFilling.onSide box ok sub showing

theorem fillAnchor_natural {n : Nat} (sub : BoundSides.CubeSub d n) :
    A.apex.total.restrict (fillAnchor arity cell box ok) sub.lift =
      fillAnchor arity cell (box.pull sub) (Cofibrations.original.pull ok sub) :=
  (markedKan arity cell (A := A)).cchmFilling.natural box ok sub

end BoundaryLift

section AnchoredBase

private abbrev PairedBase := (request arity cell A).pullback (move arity cell edge)

private abbrev LeftBase := (matchLeft A.left.display.value).pullback (leftChange arity cell edge)

private def forgetRight : Map (PairedBase arity cell edge) (LeftBase arity cell edge) where
  apply point := ⟨((leftRequest arity cell R).apply point.val.1, point.val.2),
    (congrArg (leftRequest arity cell A).apply point.property).trans
      (congrArg (fun map => map.apply point.val.1) (leftChange_reads arity cell edge))⟩
  natural point sub := Subtype.ext (Prod.ext ((leftRequest arity cell R).natural point.val.1 sub) rfl)

private def recoverRight : Map (LeftBase arity cell edge) (PairedBase arity cell edge) where
  apply point := ⟨(profile arity cell edge point.val.1 point.val.2 point.property, point.val.2),
    (profile_anchor arity cell edge point.val.1 point.val.2 point.property).symm⟩
  natural point sub := Subtype.ext (Prod.ext
    (profile_restrict arity cell edge point.val.1 point.val.2 point.property sub
      ((LeftBase arity cell edge).restrict point sub).property) rfl)

/-- Prescribing a point of the boundary anchor over the paired exterior
    is the same as prescribing it over the left exterior alone. -/
def anchoredBaseChart : Iso (PairedBase arity cell edge) (LeftBase arity cell edge) where
  forward := forgetRight arity cell edge
  backward := recoverRight arity cell edge
  backward_forward point := Subtype.ext (Prod.ext
    (profile_unique arity cell edge _ _ ((forgetRight arity cell edge).apply point).property
      point.val.1 rfl point.property.symm) rfl)
  forward_backward _ := rfl

abbrev anchoredProjection : Map (PairedBase arity cell edge) (Left arity cell R) :=
  ((request arity cell A).pullbackProjection (move arity cell edge)).thenMap (leftRequest arity cell R)

/-- The prescribed anchor base inherits the actual uniform left marking.
    The chart uses no lifting assumption about the original paired request. -/
noncomputable def anchoredBaseUniform : UniformFillers (over := anchoredProjection arity cell edge) Cofibrations.original :=
  UniformFillers.retract
    (larger := (matchLeft A.left.display.value).pullbackProjection (leftChange arity cell edge))
    { intoDomain := (anchoredBaseChart arity cell edge).forward
      backDomain := (anchoredBaseChart arity cell edge).backward
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare _ := rfl
      backSquare point := profile_left arity cell edge point.val.1 point.val.2 point.property
      domainCancel := (anchoredBaseChart arity cell edge).backward_forward
      baseCancel _ := rfl }
    ((Classical.choice A.cover.2 : UniformFillers Cofibrations.original).pullback (leftChange arity cell edge))

end AnchoredBase

end NatCubical.Glue.Sections.SignatureNativeRoofBoundaryAnchor
