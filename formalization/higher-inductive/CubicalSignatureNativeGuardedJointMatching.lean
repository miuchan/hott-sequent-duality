import CubicalSignatureNativeGuardedCellRoofRectification
import CubicalPresheafSigmaKan

namespace NatCubical.Glue.Sections.SignatureNativeGuardedJointMatching

open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model Arrow Marked matchingTarget matchingMap)
open SignatureNativeGuardedCellRoofRectification (JointPoint jointTarget jointMap jointIndex jointLeft jointRight)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators (UniformFillers)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {B : Context.{u}} {P T U V : Model B}
  (p : Arrow P T) (q : Arrow P V) (w : Arrow T U)

/-- Replace the left output by its image through the marked leg, keeping the original
    index and right output as literal named coordinates. -/
def forgetLeft : Map (jointTarget p q) (jointTarget (p.thenMap w) q) where
  apply point := ⟨point.index, w.total.value.apply point.left, point.right,
    (congrArg w.index.value.apply point.leftAt).trans (w.commutes_at point.left), point.rightAt⟩
  natural point sub := JointPoint.ext (p.thenMap w) q rfl (w.total.value.natural point.left sub) rfl

theorem forgetLeft_index : (forgetLeft p q w).thenMap (jointIndex (p.thenMap w) q) = jointIndex p q := rfl

theorem forgetLeft_right : (forgetLeft p q w).thenMap (jointRight (p.thenMap w) q) = jointRight p q := rfl

theorem forgetLeft_value : (forgetLeft p q w).thenMap (jointLeft (p.thenMap w) q) = (jointLeft p q).thenMap w.total.value := rfl

/-- A new joint request names the old left index as the image of the shared index by `p`. -/
def request : Map (jointTarget (p.thenMap w) q) (matchingTarget w) where
  apply point := ⟨(point.left, p.index.value.apply point.index), point.leftAt⟩
  natural point sub := Subtype.ext (Prod.ext rfl (p.index.value.natural point.index sub))

abbrev literal := (matchingMap w).pullback (request p q w)

/-- A joint request before forgetting is exactly a request after forgetting, paired with an
    old left value lifting its prescribed relative matching data. -/
def pack : Map (jointTarget p q) (literal p q w) where
  apply point := ⟨((forgetLeft p q w).apply point, point.left), Subtype.ext (Prod.ext rfl point.leftAt.symm)⟩
  natural point sub := Subtype.ext (Prod.ext ((forgetLeft p q w).natural point sub) rfl)

def unpack : Map (literal p q w) (jointTarget p q) where
  apply point := ⟨point.val.1.index, point.val.2, point.val.1.right,
    (congrArg (fun matchPoint => matchPoint.val.2) point.property).symm, point.val.1.rightAt⟩
  natural _ _ := JointPoint.ext p q rfl rfl rfl

theorem unpack_pack {d : Nat} (point : (jointTarget p q).At d) : (unpack p q w).apply ((pack p q w).apply point) = point :=
  JointPoint.ext p q rfl rfl rfl

theorem unpack_projection {d : Nat} (point : (literal p q w).At d) :
    (forgetLeft p q w).apply ((unpack p q w).apply point) = point.val.1 :=
  JointPoint.ext (p.thenMap w) q rfl (congrArg (fun matchPoint => matchPoint.val.1) point.property) rfl

theorem pack_unpack {d : Nat} (point : (literal p q w).At d) : (pack p q w).apply ((unpack p q w).apply point) = point :=
  Subtype.ext (Prod.ext (unpack_projection p q w point) rfl)

/-- The displayed comparison of joint targets is the literal pullback of the marked relative
    matching map, at the same original index and the same complete right value. -/
def literalIso : Iso (jointTarget p q) (literal p q w) :=
  ⟨pack p q w, unpack p q w, unpack_pack p q w, pack_unpack p q w⟩

theorem literalIso_over : (literalIso p q w).forward.thenMap ((matchingMap w).pullbackProjection (request p q w)) =
    forgetLeft p q w := rfl

/-- Transfer the actual relative matching lifts through the literal pullback and its inverse. -/
def forgetLeftUniform (uniform : UniformFillers (over := matchingMap w) Cofibrations.original) :
    UniformFillers (over := forgetLeft p q w) Cofibrations.original :=
  UniformFillers.retract (larger := (matchingMap w).pullbackProjection (request p q w)) {
    intoDomain := pack p q w
    backDomain := unpack p q w
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare := fun _ => rfl
    backSquare := unpack_projection p q w
    domainCancel := unpack_pack p q w
    baseCancel := fun _ => rfl } (uniform.pullback (request p q w))

def forgetLeftMarked (covered : Marked w) : UniformFillers (over := forgetLeft p q w) Cofibrations.original :=
  forgetLeftUniform p q w (Classical.choice covered.2)

theorem joint_thenMap : (jointMap p q).thenMap (forgetLeft p q w) = jointMap (p.thenMap w) q := rfl

/-- The old joint full box and the transferred relative matching fill give an actual chosen
    Kan operation after composing the left leg with a marked arrow. -/
def jointKan_afterLeft (joint : Kan Cofibrations.original (jointMap p q)) (covered : Marked w) :
    Kan Cofibrations.original (jointMap (p.thenMap w) q) :=
  (joint_thenMap p q w) ▸ DependentSum.composedKan (forgetLeftMarked p q w covered).kan joint

section Right

private def swap : Map (jointTarget p q) (jointTarget q p) where
  apply point := ⟨point.index, point.right, point.left, point.rightAt, point.leftAt⟩
  natural _ _ := JointPoint.ext q p rfl rfl rfl

variable {W : Model B} (v : Arrow V W)

def forgetRight : Map (jointTarget p q) (jointTarget p (q.thenMap v)) :=
  ((swap p q).thenMap (forgetLeft q p v)).thenMap (swap (q.thenMap v) p)

def forgetRightUniform (uniform : UniformFillers (over := matchingMap v) Cofibrations.original) :
    UniformFillers (over := forgetRight p q v) Cofibrations.original :=
  UniformFillers.retract (larger := forgetLeft q p v) {
    intoDomain := swap p q
    backDomain := swap q p
    intoBase := swap p (q.thenMap v)
    backBase := swap (q.thenMap v) p
    intoSquare := fun _ => rfl
    backSquare := fun _ => rfl
    domainCancel := fun _ => rfl
    baseCancel := fun _ => rfl } (forgetLeftUniform q p v uniform)

theorem joint_thenRight : (jointMap p q).thenMap (forgetRight p q v) = jointMap p (q.thenMap v) := rfl

def jointKan_afterRight (joint : Kan Cofibrations.original (jointMap p q)) (covered : Marked v) :
    Kan Cofibrations.original (jointMap p (q.thenMap v)) :=
  (joint_thenRight p q v) ▸ DependentSum.composedKan (forgetRightUniform p q v (Classical.choice covered.2)).kan joint

/-- Both marked legs can be postcomposed while retaining a chosen joint Kan operation. -/
def jointKan_afterBoth (joint : Kan Cofibrations.original (jointMap p q)) (leftCovered : Marked w)
    (rightCovered : Marked v) : Kan Cofibrations.original (jointMap (p.thenMap w) (q.thenMap v)) :=
  jointKan_afterRight (p.thenMap w) q v (jointKan_afterLeft p q w joint leftCovered) rightCovered

end Right

end
end NatCubical.Glue.Sections.SignatureNativeGuardedJointMatching
