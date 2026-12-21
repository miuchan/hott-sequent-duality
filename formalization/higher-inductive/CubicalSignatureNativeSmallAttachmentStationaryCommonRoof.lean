import CubicalSignatureNativeStationaryJointPath
import CubicalSignatureNativeSmallAttachmentPhysicalRefinement

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentStationaryCommonRoof

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixRelativeMapSpaces (Product tensor snd)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector
  (Roof Marks physical paired geometricName normalProject normalKan towardLeft towardRight)
open SignatureNativeSmallAttachmentPhysicalMotion (reified)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureNativeSmallAttachmentMovingRoofs (roof startRoof)
open SignatureNativeSmallAttachmentHypercovers (hypercovers)
open SignatureNativeCheckedTorusShapeKanBridge (nameModel nameArrow nameArrow_marked rawMatch)
open SignatureNativeSmallKanDisplay (encode decode iso)
open SignatureNativeJointMappingPathFactorization (pairIndex pairKan pairLeft pairRight)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open OperationalHypercovers (Cocycle)

universe u

noncomputable section

private def swap {A B : Context.{u}} : Map (Product A B) (Product B A) := ⟨Prod.swap, fun _ _ => rfl⟩

private theorem roof_eq {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths}
    {a : SignatureNativeSmallAttachmentModels.Attachment arity} {X Y : Model a}
    {first next : Cocycle (D := category a) (Marked a) X Y}
    (same : first.apex = next.apex) (left : HEq first.left next.left) (right : HEq first.right next.right) : first = next := by
  cases first
  cases next
  cases same
  cases eq_of_heq left
  cases eq_of_heq right
  rfl

private theorem arrow_heq {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths}
    {a : SignatureNativeSmallAttachmentModels.Attachment arity} {A B T : Model a}
    {f : Arrow A T} {g : Arrow B T}
    (same : A = B) (old : HEq f.old g.old) (value : HEq f.value g.value) : HEq f g := by
  cases same
  exact heq_of_eq (Arrow.ext (eq_of_heq old) (eq_of_heq value))

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)} {R : Roof arity cell (X := X) (Y := Y)}
  (M : ReifiedMotion arity cell R)

private abbrev joint := paired arity cell R
private abbrev index := pairIndex (leftBase := arity.change R.left.old) (rightBase := arity.change R.right.old)
  (leftOver := X.project) (rightOver := Y.project)
private abbrev over := SignatureNativeStationaryJointPath.project (joint arity cell (R := R)) (index arity cell (R := R))
private abbrev small := SignatureNativeStationaryJointPath.small (joint arity cell (R := R)) M.small
private abbrev chosen := SignatureNativeStationaryJointPath.kan (joint arity cell (R := R)) (index arity cell (R := R))
  (normalKan arity cell R) (pairKan X.family.kan Y.family.kan)
private abbrev evaluate := SignatureNativeStationaryJointPath.exterior (joint arity cell (R := R)) (index arity cell (R := R))

private abbrev physicalName := SignatureNativeStationaryJointPath.name (joint arity cell (R := R))
  (geometricName arity cell R) M.physicalLine M.physicalStarts

private def term : FamilyMap (snd cell (arity.space R.apex.old)) (over arity cell (R := R)) (Map.identityMap _) where
  value := physicalName arity cell M
  over point := (SignatureNativeSmallAttachmentPhysicalMotion.startTerm arity cell R).over point

/-- A small stationary path model over the complete original matching pair. -/
def apex : Model (attachment arity cell) :=
  nameModel arity cell R.apex.old (over arity cell (R := R)) (small arity cell M)
    (chosen arity cell (R := R)) (term arity cell M)

private abbrev endRoof (side : Bool) := roof M.left M.right M.mark side
private abbrev endpointFamily (side : Bool) :=
  (evaluate arity cell (R := R) side).thenFamily (encode (normalProject arity cell R) M.small)

private def endpointMove (side : Bool) : FamilyMap (over arity cell (R := R))
    (endRoof arity cell M side).apex.project (arity.change (P.models.id R.apex.old)) where
  value := (endpointFamily arity cell M side).value
  over point := ((endpointFamily arity cell M side).over point).trans
    (congrArg (fun map => map.apply ((over arity cell (R := R)).apply point)) (arity.change_id R.apex.old)).symm

private theorem endpoint_reads (side : Bool) :
    (term arity cell M).value.thenMap (endpointMove arity cell M side).value =
      (tensor (Map.identityMap cell) (arity.change (P.models.id R.apex.old))).thenMap
        (swap.thenMap (endRoof arity cell M side).apex.name.value) := by
  have first := congrArg (fun v => v.thenMap (encode (normalProject arity cell R) M.small).value)
    (SignatureNativeStationaryJointPath.name_evaluate (joint arity cell (R := R))
      (geometricName arity cell R) M.physicalLine M.physicalStarts side)
  refine first.trans (Map.equal_of_apply_eq fun p => ?_)
  have final := SignatureNativeSmallAttachmentPhysicalMotion.physical_end arity cell R M.small M.line
    (SignatureNativeSmallAttachmentPhysicalMotion.held_left arity cell R M.small M.line M.starts M.left M.left_map)
    (SignatureNativeSmallAttachmentPhysicalMotion.held_right arity cell R M.small M.line M.starts M.right M.right_map) side
  have read := congrArg (fun map => (encode (normalProject arity cell R) M.small).value.apply (map.apply p)) final
  exact read.trans (((iso (normalProject arity cell R) M.small).backward_forward ((M.line.atEnd side).value.apply p.swap)).trans
    (congrArg ((endRoof arity cell M side).apex.name.value.apply ∘ fun value => (value, p.1))
      (congrArg (fun map => map.apply p.2) (arity.change_id R.apex.old)).symm))

/-- Read either literal time face of the same physical path. -/
def endpoint (side : Bool) : Arrow (apex arity cell M) (endRoof arity cell M side).apex :=
  nameArrow arity cell R.apex.old (over arity cell (R := R)) (small arity cell M) (chosen arity cell (R := R))
    (term arity cell M) (P.models.id R.apex.old) (endpointMove arity cell M side) (endpoint_reads arity cell M side)

private def endpointMatchUniform (side : Bool) :
    UniformFillers (over := rawMatch arity cell R.apex.old (over arity cell (R := R))
      (target := (endRoof arity cell M side).apex) (P.models.id R.apex.old) (endpointMove arity cell M side))
      Cofibrations.original := by
  let outside := normalProject arity cell R
  let make := encode outside M.small
  let read := decode outside M.small
  let change := arity.change (P.models.id R.apex.old)
  let target := (endRoof arity cell M side).apex.project
  let recover : Map (change.pullback target) (physical arity cell R) :=
    (change.pullbackProjection target).thenMap read.value
  let rename : Map (physical arity cell R) (change.pullback target) := {
    apply p := ⟨(make.value.apply p, outside.apply p),
      congrArg (fun map => map.apply (outside.apply p)) (arity.change_id R.apex.old)⟩
    natural p sub := Subtype.ext (Prod.ext (make.value.natural p sub) (outside.natural p sub)) }
  exact UniformFillers.retract (larger := (evaluate arity cell (R := R) side).value)
    { intoDomain := Map.identityMap _
      backDomain := Map.identityMap _
      intoBase := recover
      backBase := rename
      intoSquare p := ((iso outside M.small).forward_backward ((evaluate arity cell (R := R) side).value.apply p)).symm
      backSquare p := Subtype.ext (Prod.ext rfl ((evaluate arity cell (R := R) side).over p).symm)
      domainCancel _ := rfl
      baseCancel p := Subtype.ext (Prod.ext ((iso outside M.small).backward_forward p.val.1)
        ((read.over p.val.1).trans
          (p.property.symm.trans (congrArg (fun map => map.apply p.val.2) (arity.change_id R.apex.old))))) }
    (SignatureNativeStationaryJointPath.uniform (joint arity cell (R := R)) (normalKan arity cell R) side)

theorem endpoint_marked (side : Bool) : Marked (attachment arity cell) (endpoint arity cell M side) :=
  nameArrow_marked arity cell R.apex.old (over arity cell (R := R)) (target := (endRoof arity cell M side).apex)
    (small arity cell M) (chosen arity cell (R := R)) (term arity cell M) (P.models.id R.apex.old) (endpointMove arity cell M side) (endpoint_reads arity cell M side)
    (P.identityMarked R.apex.old) (endpointMatchUniform arity cell M side)

private theorem fixed_leg {T : Model (attachment arity cell)}
    (leg : (side : Bool) → Arrow (endRoof arity cell M side).apex T)
    (rawLeg : Map (physical arity cell R) T.total)
    (pairLeg : Map (SignatureNativeJointMappingPathFactorization.Pair
      (leftBase := arity.change R.left.old) (rightBase := arity.change R.right.old)
      (leftOver := X.project) (rightOver := Y.project)) T.total)
    (factors : rawLeg = (joint arity cell (R := R)).thenMap pairLeg)
    (reads : ∀ side, (leg side).value = (decode (normalProject arity cell R) M.small).value.thenMap rawLeg)
    (side : Bool) (sameOld : (leg side).old = (leg false).old) :
    (endpoint arity cell M side).thenDo (leg side) = (endpoint arity cell M false).thenDo (leg false) := by
  apply Arrow.ext (congrArg (P.models.thenDo (P.models.id R.apex.old)) sameOld)
  apply Map.equal_of_apply_eq
  intro d point
  let probe := (decode (over arity cell (R := R)) (small arity cell M)).value.apply point
  have atFace (s : Bool) : (leg s).value.apply ((endpoint arity cell M s).value.apply point) =
      rawLeg.apply ((evaluate arity cell (R := R) s).value.apply probe) :=
    (congrArg (fun map => map.apply ((endpoint arity cell M s).value.apply point)) (reads s)).trans
      (congrArg rawLeg.apply ((iso (normalProject arity cell R) M.small).forward_backward
        ((evaluate arity cell (R := R) s).value.apply probe)))
  have held : (joint arity cell (R := R)).apply ((evaluate arity cell (R := R) side).value.apply probe) =
      (joint arity cell (R := R)).apply ((evaluate arity cell (R := R) false).value.apply probe) :=
    ((SignatureNativeStationaryJointPath.evaluate (joint arity cell (R := R)) side).over probe).trans
      ((SignatureNativeStationaryJointPath.evaluate (joint arity cell (R := R)) false).over probe).symm
  exact (atFace side).trans ((congrArg (fun map => map.apply ((evaluate arity cell (R := R) side).value.apply probe)) factors).trans
    ((congrArg pairLeg.apply held).trans ((congrArg (fun map => map.apply ((evaluate arity cell (R := R) false).value.apply probe))
      factors).symm.trans (atFace false).symm)))

private theorem fixed_left (side : Bool) :
    (endpoint arity cell M side).thenDo (endRoof arity cell M side).left =
      (endpoint arity cell M false).thenDo (endRoof arity cell M false).left :=
  fixed_leg arity cell M (fun s => (endRoof arity cell M s).left) (towardLeft arity cell R).value
    (pairLeft (leftBase := arity.change R.left.old) (rightBase := arity.change R.right.old)
      (leftOver := X.project) (rightOver := Y.project)).value rfl (fun _ => M.left_map) side rfl

private theorem fixed_right (side : Bool) :
    (endpoint arity cell M side).thenDo (endRoof arity cell M side).right =
      (endpoint arity cell M false).thenDo (endRoof arity cell M false).right :=
  fixed_leg arity cell M (fun s => (endRoof arity cell M s).right) (towardRight arity cell R).value
    (pairRight (leftBase := arity.change R.left.old) (rightBase := arity.change R.right.old)
      (leftOver := X.project) (rightOver := Y.project)).value rfl (fun _ => M.right_map) side rfl

/-- Both exterior legs of the stationary path model are independent of time. -/
def common : Roof arity cell (X := X) (Y := Y) where
  apex := apex arity cell M
  left := (endpoint arity cell M false).thenDo (endRoof arity cell M false).left
  right := (endpoint arity cell M false).thenDo (endRoof arity cell M false).right
  cover := (hypercovers (attachment arity cell)).composition (endpoint_marked arity cell M false) M.mark

private def refine (side : Bool) : Cocycle.Refinement (@Marks K P arity cell)
    (common arity cell M) (endRoof arity cell M side) :=
  ⟨endpoint arity cell M side, fixed_left arity cell M side, fixed_right arity cell M side⟩

private theorem lower_eq : endRoof arity cell M false = startRoof M.left M.right M.mark := by
  have same : (endRoof arity cell M false).apex = (startRoof M.left M.right M.mark).apex :=
    congrArg (Model.mk (reified arity cell R M.small).display)
      (FamilyMap.equal_of_value_eq fun p => congrArg (fun map => map.apply p) M.starts)
  exact roof_eq same (arrow_heq same (HEq.rfl) (HEq.rfl)) (arrow_heq same (HEq.rfl) (HEq.rfl))

/-- The common marked roof refines the literal graph-pushed lower roof. -/
def toLower : Cocycle.Refinement (@Marks K P arity cell)
    (common arity cell M) (startRoof M.left M.right M.mark) :=
  (lower_eq arity cell M) ▸ refine arity cell M false

/-- The same common roof refines the actual canonically reified upper roof. -/
def toUpper : Cocycle.Refinement (@Marks K P arity cell) (common arity cell M) M.upper :=
  refine arity cell M true

private theorem retag_marked {first next : Roof arity cell (X := X) (Y := Y)}
    (same : first = next) (arrow : Cocycle.Refinement (@Marks K P arity cell) (common arity cell M) first)
    (mark : Marked (attachment arity cell) arrow.value) :
    Marked (attachment arity cell) (same ▸ arrow : Cocycle.Refinement (@Marks K P arity cell) (common arity cell M) next).value := by
  cases same
  exact mark

theorem toLower_marked : Marked (attachment arity cell) (toLower arity cell M).value :=
  retag_marked arity cell M (lower_eq arity cell M) (refine arity cell M false) (endpoint_marked arity cell M false)

theorem toUpper_marked : Marked (attachment arity cell) (toUpper arity cell M).value :=
  endpoint_marked arity cell M true

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentStationaryCommonRoof
