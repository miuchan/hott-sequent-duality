import CubicalSignatureRelativeProfilePullbacks

namespace NatCubical.Glue.Sections.SignatureProfileMatchingBaseChange

open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureRelativeProfilePullbacks (matching)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open CubicalMaps (Iso)

universe u
noncomputable section

variable {A P Q Y Z L R : Presheaf.{u}}
  (p : Map Y P) (q : Map Z Q) (f : Map Y Z) (i : Map A P) (j : Map P Q)
  (agrees : f.thenMap q = p.thenMap j)
  {leftValue : Map L Y} {leftName : Map L A} {rightValue : Map R Z} {rightName : Map R A}
  (before : TotalPullback p i leftValue leftName)
  (after : TotalPullback q (i.thenMap j) rightValue rightName)

private def request : Map R (j.pullback q) where
  apply point := ⟨(rightValue.apply point, i.apply (rightName.apply point)),
    (congrArg (fun m => m.apply point) after.square).symm⟩
  natural point sub := Subtype.ext (Prod.ext (rightValue.natural point sub) ((rightName.thenMap i).natural point sub))

private abbrev Matching := matching p q f j agrees
private abbrev Literal := (Matching p q f j agrees).pullback (request q i j after)

variable (change : Map L R) (value : change.thenMap rightValue = leftValue.thenMap f)
  (name : change.thenMap rightName = leftName)

private def pack : Map L (Literal p q f i j agrees after) where
  apply point := ⟨(change.apply point, leftValue.apply point), Subtype.ext (Prod.ext
    (congrArg (fun m => m.apply point) value).symm
    ((congrArg (fun m => m.apply point) before.square).trans
      (congrArg i.apply (congrArg (fun m => m.apply point) name).symm)))⟩
  natural point sub := Subtype.ext (Prod.ext (change.natural point sub) (leftValue.natural point sub))

private def payload {d : Nat} (point : (Literal p q f i j agrees after).At d) : (i.pullback p).At d :=
  ⟨(point.val.2, rightName.apply point.val.1), (congrArg (fun x => x.val.2) point.property).symm⟩

private def unpack : Map (Literal p q f i j agrees after) L :=
  (⟨payload p q f i j agrees after, fun point sub => Subtype.ext (Prod.ext rfl (rightName.natural point.val.1 sub))⟩ :
    Map (Literal p q f i j agrees after) (i.pullback p)).thenMap before.unpack

include name in
private theorem unpack_pack {d : Nat} (point : L.At d) :
    (unpack p q f i j agrees before after).apply ((pack p q f i j agrees before after change value name).apply point) = point := by
  have reads : payload p q f i j agrees after ((pack p q f i j agrees before after change value name).apply point) =
      (⟨(leftValue.apply point, leftName.apply point),
        (congrArg (fun m => m.apply point) before.square).symm⟩ : (i.pullback p).At d) :=
    Subtype.ext (Prod.ext rfl (congrArg (fun m => m.apply point) name))
  exact (congrArg before.unpack.apply reads).trans (before.unpack_pair point)

include value name in
private theorem pack_unpack {d : Nat} (point : (Literal p q f i j agrees after).At d) :
    (pack p q f i j agrees before after change value name).apply ((unpack p q f i j agrees before after).apply point) = point := by
  let chosen := payload p q f i j agrees after point
  let out := before.unpack.apply chosen
  have oldLeft := congrArg (fun m => m.apply chosen) before.unpack_left
  have oldRight := congrArg (fun m => m.apply chosen) before.unpack_right
  apply Subtype.ext
  refine Prod.ext ?_ oldLeft
  apply after.ext_at
  · exact (congrArg (fun m => m.apply out) value).trans
      ((congrArg f.apply oldLeft).trans (congrArg (fun x => x.val.1) point.property))
  · exact (congrArg (fun m => m.apply out) name).trans oldRight

/-- Pulling both displayed projections to the same earlier profile
    yields the actual pullback of the original relative matching
    map. The map being tested retains the two given projections. -/
def chart : Iso L (Literal p q f i j agrees after) :=
  ⟨pack p q f i j agrees before after change value name, unpack p q f i j agrees before after,
    unpack_pack p q f i j agrees before after change value name,
    pack_unpack p q f i j agrees before after change value name⟩

/-- A chosen joint matching mark remains uniform on two genuine
    changed displays, without a mono premise on the old profile map. -/
def uniform (old : UniformFillers (over := Matching p q f j agrees) Cofibrations.original) :
    UniformFillers (over := change) Cofibrations.original :=
  let literal := chart p q f i j agrees before after change value name
  UniformFillers.retract (larger := (Matching p q f j agrees).pullbackProjection (request q i j after)) {
    intoDomain := literal.forward
    backDomain := literal.backward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare point := congrArg (fun x => x.val.1) (literal.forward_backward point)
    domainCancel := literal.backward_forward
    baseCancel _ := rfl } (old.pullback (request q i j after))

end
end NatCubical.Glue.Sections.SignatureProfileMatchingBaseChange
