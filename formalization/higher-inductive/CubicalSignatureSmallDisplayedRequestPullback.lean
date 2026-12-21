import CubicalSignatureNativeGuardedCellModelsPullbacks

namespace NatCubical.Glue.Sections.SignatureSmallDisplayedRequestPullback

open SignatureIdentityCompiler (Context)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators (UniformFillers)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {K D B : Context.{u}} (F : Displayed.{u+1,u} K) (q : Map F.total D)
  (val : Map D K) (commutes : q.thenMap val = F.projection) (req : Map B D)

abbrev parameter := req.thenMap val

private abbrev ambient := F.reindex (parameter val req)
private abbrev read := F.reindexFamilyMap (parameter val req)

abbrev Fibre {d : Nat} (point : B.At d) :=
  {x : F.fibre ((parameter val req).apply point) // q.apply ⟨(parameter val req).apply point, x⟩ = req.apply point}

private theorem fibre_heq {d : Nat} {first next : B.At d}
    {before : Fibre F q val req first} {after : Fibre F q val req next}
    (same : first = next) (value : HEq before.val after.val) : HEq before after := by
  cases same
  exact heq_of_eq (Subtype.ext (eq_of_heq value))

/-- The strict fibre of the actual request lies in the original small
displayed fibre over the requested result parameter. -/
def display : Displayed.{u+1,u} B where
  fibre := Fibre F q val req
  restrict {d _ point} value sub :=
    let old : (ambient F val req).total.At d := ⟨point, value.val⟩
    ⟨(ambient F val req).restrict value.val sub,
      (congrArg q.apply ((read F val req).value.natural old sub)).symm.trans
        ((q.natural ((read F val req).value.apply old) sub).symm.trans
          ((congrArg (fun member => D.restrict member sub) value.property).trans (req.natural point sub)))⟩
  identity value := fibre_heq F q val req (B.identity _) ((ambient F val req).identity value.val)
  compose value first next := fibre_heq F q val req (B.compose _ first next)
    ((ambient F val req).compose value.val first next)
  congruent {_ _ _} value {_ _} equivalent := fibre_heq F q val req (B.congruent _ equivalent)
    ((ambient F val req).congruent value.val equivalent)

/-- A displayed point remembers its original value in the chosen
family, including its typed index. -/
def toOriginal : Map (display F q val req).total F.total :=
  let forget : Map (display F q val req).total (ambient F val req).total :=
    ⟨fun point => ⟨point.1, point.2.val⟩, fun _ _ => rfl⟩
  forget.thenMap (read F val req).value

theorem square : (display F q val req).projection.thenMap req = (toOriginal F q val req).thenMap q :=
  Map.equal_of_apply_eq fun point => point.2.property.symm

theorem original_index : (toOriginal F q val req).thenMap F.projection =
    (display F q val req).projection.thenMap (parameter val req) := rfl

private theorem cube_ext {d : Nat} {first next : (display F q val req).total.At d}
    (sameBase : first.1 = next.1) (sameValue : (toOriginal F q val req).apply first = (toOriginal F q val req).apply next) :
    first = next := by
  obtain ⟨point, before⟩ := first
  obtain ⟨next, after⟩ := next
  change point = next at sameBase
  subst next
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (eq_of_heq (Sigma.mk.inj sameValue).2)))

include commutes in
private theorem payload_index {d : Nat} (point : (q.pullback req).At d) :
    F.projection.apply point.val.2 = (parameter val req).apply point.val.1 :=
  (congrArg (fun map => map.apply point.val.2) commutes).symm.trans (congrArg val.apply point.property)

private def unpackPoint {d : Nat} (point : (q.pullback req).At d) : (display F q val req).total.At d :=
  let capability := F.reindexLift (parameter val req)
  let moved := capability.lift point.val.1 point.val.2 (payload_index F q val commutes req point)
  ⟨moved.1, ⟨moved.2,
    (congrArg q.apply (capability.lift_value _ _ (payload_index F q val commutes req point))).trans point.property⟩⟩

private theorem unpack_value {d : Nat} (point : (q.pullback req).At d) :
    (toOriginal F q val req).apply (unpackPoint F q val commutes req point) = point.val.2 :=
  (F.reindexLift (parameter val req)).lift_value _ _ (payload_index F q val commutes req point)

def unpack : Map (q.pullback req) (display F q val req).total where
  apply := unpackPoint F q val commutes req
  natural point sub := cube_ext F q val req rfl
    (((toOriginal F q val req).natural (unpackPoint F q val commutes req point) sub).symm.trans
      ((congrArg (fun member => F.total.restrict member sub) (unpack_value F q val commutes req point)).trans
        (unpack_value F q val commutes req ((q.pullback req).restrict point sub)).symm))

/-- The small displayed square is a strict presheaf pullback. Its
universal lift and uniqueness hold on all generalized probes. -/
def pullback : TotalPullback req q (display F q val req).projection (toOriginal F q val req) where
  square := square F q val req
  unpack := unpack F q val commutes req
  unpack_left := rfl
  unpack_right := Map.equal_of_apply_eq (unpack_value F q val commutes req)
  unpack_pair _ := cube_ext F q val req rfl (unpack_value F q val commutes req _)

def chart : Iso (display F q val req).total (q.pullback req) where
  forward := TotalPullback.pair (display F q val req).projection (toOriginal F q val req) (square F q val req)
  backward := unpack F q val commutes req
  backward_forward := (pullback F q val commutes req).unpack_pair
  forward_backward point := Subtype.ext (Prod.ext rfl (unpack_value F q val commutes req point))

/-- Pull back the selected uniform fillers of q, keeping the same
result and original value in the small displayed chart. -/
def uniform {cof : Cofibrations} (chosen : UniformFillers (over := q) cof) :
    UniformFillers (over := (display F q val req).projection) cof :=
  UniformFillers.retract (larger := q.pullbackProjection req) {
    intoDomain := (chart F q val commutes req).forward
    backDomain := (chart F q val commutes req).backward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare _ := rfl
    domainCancel := (chart F q val commutes req).backward_forward
    baseCancel _ := rfl } (chosen.pullback req)

end
end NatCubical.Glue.Sections.SignatureSmallDisplayedRequestPullback
