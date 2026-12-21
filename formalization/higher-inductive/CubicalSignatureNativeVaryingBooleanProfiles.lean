import CubicalSignatureNativeVaryingBooleanCollapse
import CubicalSignatureNativeDiscreteLineHammocks
import CubicalSignatureNativeCodeLineMatchingReindex

namespace NatCubical.Glue.Sections.SignatureNativeVaryingBooleanProfiles

open SignatureIdentityCompiler (Context)
open SignatureNativeCheckedTwoPointsFree (labels)
open SignatureNativeDiscreteTransportComponent (ends)
open SignatureNativeDiscreteSpanProfiles (Profile profile read_legs)
open SignatureNativeFixedCodeLineTransport (Line EndpointSpan transportSpan)
open SignatureNativeDiscreteLineClockCollapse (Lower collapse)
open SignatureNativeVaryingBooleanCollapse (lowerAction lowerAction_reads)
open SignatureNativeCodeLineClockSpan (intervalDrop)
open SignatureNativeCodeLineGeometry (cylinderMap cylinder_endpoint)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeDiscreteLineHammocks (profileLine collapseLine)
open SignatureNativeFixedCodeLineRealization (wholeChart wholeChart_over wholeChart_reads_lower wholeChart_reads_upper)
open SignatureNativeCodeLineTableMatching (matching)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {A B : Context.{u}} (f : Map A B)
  (lower upper : FamilyMap (labels A).family.projection (labels B).family.projection f)

section SpanSquare

variable (X : EndpointSpan (ends A)) (Y : EndpointSpan (ends B))
  (move : FamilyMap X.apex.family.projection Y.apex.family.projection f)
  (readsLower : (X.leg false).thenFamily lower = move.thenFamily (Y.leg false))
  (readsUpper : (X.leg true).thenFamily upper = move.thenFamily (Y.leg true))

include readsLower readsUpper in
/-- The actual strict Boolean transports commute with the two
varying endpoint maps. The latter can be arbitrary functions on
labels, including noninvertible functions on unmarked arrows. -/
theorem profileSquare : (profile X).val.thenFamily upper = lower.thenFamily (profile Y).val := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  let lift := (Classical.choice (X.cover false)).contractedFibres
  let x := lift.centre.apply point
  let y := move.value.apply x
  have lowX : (X.leg false).value.apply x = point := lift.sectionAt point
  have lowY : (Y.leg false).value.apply y = lower.value.apply point :=
    (congrArg (fun m => m.value.apply x) readsLower).symm.trans (congrArg lower.value.apply lowX)
  have hiX := congrArg (fun m => m.value.apply x) (read_legs X false)
  have hiY := congrArg (fun m => m.value.apply y) (read_legs Y false)
  exact (congrArg upper.value.apply (((congrArg (profile X).val.value.apply lowX).symm.trans hiX))).trans
    ((congrArg (fun m => m.value.apply x) readsUpper).trans
      (hiY.symm.trans (congrArg (profile Y).val.value.apply lowY)))

end SpanSquare

section Lines

variable (P : Profile A) (Q : Profile B) (agrees : P.val.thenFamily upper = lower.thenFamily Q.val)

private abbrev involution (R : Profile A) := Classical.choice R.property
private abbrev chart (R : Profile A) := wholeChart (ends A) R.val (involution R)
private abbrev drop (A : Context.{u}) := ((labels A).family.reindexFamilyMap (intervalDrop A)).value

private theorem forwards_over (R : Profile A) {d : Nat} (p : (Lower A).family.total.At d) :
    ((chart R).forward.apply p).1 = p.1 :=
  congrArg (fun m => m.apply p) (wholeChart_over (ends A) R.val (involution R))

private theorem backwards_over (R : Profile A) {d : Nat} (p : (profileLine R).whole.family.total.At d) :
    ((chart R).backward.apply p).1 = p.1 :=
  (forwards_over R ((chart R).backward.apply p)).symm.trans (congrArg Sigma.fst ((chart R).forward_backward p))

private theorem lowerAction_identity {A : Context.{u}} (base : Map A A)
    (map : FamilyMap (labels A).family.projection (labels A).family.projection base)
    (baseId : base = Map.identityMap A) (bodyId : map.value = Map.identityMap _) :
    (lowerAction base map).value = Map.identityMap (Lower A).family.total := by
  apply Map.equal_of_apply_eq
  intro d p
  apply ((labels A).family.reindexLift (intervalDrop A)).ext
  · exact ((lowerAction base map).over p).trans (congrArg (fun m => (cylinderMap m).apply p.1) baseId)
  · exact (lowerAction_reads base map p).trans (congrArg (fun m => m.apply ((drop A).apply p)) bodyId)

private theorem lowerAction_chain {D : Context.{u}} (g : Map B D) (next : Map A D)
    (second : FamilyMap (labels B).family.projection (labels D).family.projection g)
    (whole : FamilyMap (labels A).family.projection (labels D).family.projection next)
    (base : f.thenMap g = next) (named : lower.value.thenMap second.value = whole.value) :
    (lowerAction f lower).value.thenMap (lowerAction g second).value = (lowerAction next whole).value := by
  apply Map.equal_of_apply_eq
  intro d p
  let q := (lowerAction f lower).value.apply p
  apply ((labels D).family.reindexLift (intervalDrop D)).ext
  · exact ((lowerAction g second).over q).trans
      ((congrArg (cylinderMap g).apply ((lowerAction f lower).over p)).trans
        ((congrArg (fun m => m.apply p.1) (SignatureNativeCodeLineGeometry.cylinder_comp f g)).symm.trans
          ((congrArg (fun m => (cylinderMap m).apply p.1) base).trans ((lowerAction next whole).over p).symm)))
  · exact (lowerAction_reads g second q).trans
      ((congrArg second.value.apply (lowerAction_reads f lower p)).trans
        ((congrArg (fun m => m.apply ((drop A).apply p)) named).trans (lowerAction_reads next whole p).symm))

private theorem chart_sign (R : Profile A) (side : Bool) {d : Nat} (p : (labels A).family.total.At d) :
    (drop A).apply ((chart R).backward.apply (((profileLine R).include side).value.apply p)) =
      (if side then (involution R).inv.value.apply p else p) := by
  cases side with
  | false => exact wholeChart_reads_lower (ends A) R.val (involution R) p
  | true =>
    let name := (involution R).inv.value.apply p
    have cancel : R.val.value.apply name = p :=
      congrArg (fun arrow => arrow.value.apply p) (involution R).inv_forward
    exact (congrArg (fun x => (drop A).apply ((chart R).backward.apply (((profileLine R).include true).value.apply x)))
      cancel.symm).trans (wholeChart_reads_upper (ends A) R.val (involution R) name)

include agrees in
private theorem inverse_square {d : Nat} (p : (labels A).family.total.At d) :
    lower.value.apply ((involution P).inv.value.apply p) =
      (involution Q).inv.value.apply (upper.value.apply p) := by
  let q := (involution P).inv.value.apply p
  have before := congrArg (fun m => m.value.apply p) (involution P).inv_forward
  have after := congrArg (fun m => m.value.apply (lower.value.apply q)) (involution Q).forward_inv
  have square := congrArg (fun m => m.value.apply q) agrees
  exact after.symm.trans (congrArg (involution Q).inv.value.apply (square.symm.trans (congrArg upper.value.apply before)))

/-- The actual comparison of canonical discrete lines moves the
constant lower display and then restores the full signed realignment. -/
def action : FamilyMap
    (profileLine P).whole.family.projection (profileLine Q).whole.family.projection (cylinderMap f) where
  value := (chart P).backward.thenMap ((lowerAction f lower).value.thenMap (chart Q).forward)
  over p := (forwards_over Q _).trans (((lowerAction f lower).over _).trans
    (congrArg (cylinderMap f).apply (backwards_over P p)))

theorem action_identity {A : Context.{u}} (base : Map A A)
    (map : FamilyMap (labels A).family.projection (labels A).family.projection base) (R : Profile A)
    (baseId : base = Map.identityMap A) (bodyId : map.value = Map.identityMap _) :
    (action base map R R).value = Map.identityMap (profileLine R).whole.family.total := by
  apply Map.equal_of_apply_eq
  intro d p
  exact (congrArg (fun m => (chart R).forward.apply (m.apply ((chart R).backward.apply p)))
    (lowerAction_identity base map baseId bodyId)).trans ((chart R).forward_backward p)

theorem action_chain {D : Context.{u}} (g : Map B D) (next : Map A D)
    (second : FamilyMap (labels B).family.projection (labels D).family.projection g)
    (whole : FamilyMap (labels A).family.projection (labels D).family.projection next)
    (R : Profile D) (base : f.thenMap g = next) (named : lower.value.thenMap second.value = whole.value) :
    (action f lower P Q).value.thenMap (action g second Q R).value = (action next whole P R).value := by
  apply Map.equal_of_apply_eq
  intro d point
  let p := (chart P).backward.apply point
  exact (congrArg (fun e => (chart R).forward.apply ((lowerAction g second).value.apply e))
    ((chart Q).backward_forward ((lowerAction f lower).value.apply p))).trans
      (congrArg (fun m => (chart R).forward.apply (m.apply p)) (lowerAction_chain f lower g next second whole base named))

/-- The exact varying matching map of canonical signed lines
inherits original uniform fillers from its actual lower label map. -/
def actionMatchingUniform (uniform : UniformFillers (over := matching lower) Cofibrations.original) :
    UniformFillers (over := matching (action f lower P Q)) Cofibrations.original := by
  let native := SignatureNativeCodeLineMatchingReindex.uniform lower (intervalDrop A) (intervalDrop B)
    (cylinderMap f) rfl uniform
  let Target := (cylinderMap f).pullback (profileLine Q).whole.family.projection
  let Raw := (cylinderMap f).pullback (Lower B).family.projection
  let erase : Map Target Raw :=
    ⟨fun p => ⟨((chart Q).backward.apply p.val.1, p.val.2), p.property.trans (backwards_over Q p.val.1).symm⟩,
      fun p sub => Subtype.ext (Prod.ext ((chart Q).backward.natural p.val.1 sub) rfl)⟩
  let restore : Map Raw Target :=
    ⟨fun p => ⟨((chart Q).forward.apply p.val.1, p.val.2), p.property.trans (forwards_over Q p.val.1).symm⟩,
      fun p sub => Subtype.ext (Prod.ext ((chart Q).forward.natural p.val.1 sub) rfl)⟩
  exact UniformFillers.retract (larger := matching (lowerAction f lower)) {
    intoDomain := (chart P).backward
    backDomain := (chart P).forward
    intoBase := erase
    backBase := restore
    intoSquare p := Subtype.ext (Prod.ext ((chart Q).backward_forward _).symm (backwards_over P p))
    backSquare p := Subtype.ext (Prod.ext
      (congrArg (fun v => (chart Q).forward.apply ((lowerAction f lower).value.apply v)) ((chart P).backward_forward p))
      (forwards_over P p))
    domainCancel := (chart P).forward_backward
    baseCancel p := Subtype.ext (Prod.ext ((chart Q).forward_backward p.val.1) rfl) } native

include agrees in
/-- The canonical whole line comparison commutes strictly with
both original varying signed inclusions. -/
theorem action_signed (side : Bool) :
    ((profileLine P).include side).value.thenMap (action f lower P Q).value =
      (if side then upper else lower).value.thenMap ((profileLine Q).include side).value := by
  let n := if side then upper else lower
  apply Map.equal_of_apply_eq
  intro d point
  let a := (chart P).backward.apply (((profileLine P).include side).value.apply point)
  let b := (chart Q).backward.apply (((profileLine Q).include side).value.apply (n.value.apply point))
  have same : (lowerAction f lower).value.apply a = b := by
    apply ((labels B).family.reindexLift (intervalDrop B)).ext
    · exact ((lowerAction f lower).over a).trans
        ((congrArg (cylinderMap f).apply ((backwards_over P _).trans (((profileLine P).include side).over point))).trans
          ((congrArg (fun m => m.apply point.1) (cylinder_endpoint f side)).trans
            ((congrArg (endpointMap B side).apply (n.over point)).symm.trans
              ((((profileLine Q).include side).over (n.value.apply point)).symm.trans (backwards_over Q _).symm))))
    · refine (lowerAction_reads f lower a).trans ?_
      refine (congrArg lower.value.apply (chart_sign P side point)).trans ?_
      refine Eq.trans ?_ (chart_sign Q side (n.value.apply point)).symm
      cases side with
      | false => rfl
      | true => exact inverse_square f lower upper P Q agrees point
  exact (congrArg (chart Q).forward.apply same).trans ((chart Q).forward_backward _)

end Lines

section NaturalCollapse

variable (X : Line (ends A)) (Y : Line (ends B))
  (move : FamilyMap X.whole.family.projection Y.whole.family.projection (cylinderMap f))
  (lowerReads : (X.include false).value.thenMap move.value = lower.value.thenMap (Y.include false).value)

private abbrev P := profile (transportSpan (ends A) X)
private abbrev Q := profile (transportSpan (ends B) Y)

include lowerReads in
/-- The original collapses to canonical transport lines commute with
strictly varying comparisons of the whole Boolean fibres. This is
an equality on full cubes, prior to any localization. -/
theorem collapseLine_square :
    (collapseLine X).whole.thenFamily (action f lower (P X) (Q Y)) =
      move.thenFamily (collapseLine Y).whole := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  let p := P X
  let q := Q Y
  have agrees := congrArg (fun m => m.value.apply point)
    (SignatureNativeVaryingBooleanCollapse.collapse_natural f lower move lowerReads)
  exact (congrArg (fun cube => (chart q).forward.apply ((lowerAction f lower).value.apply cube))
        ((chart p).backward_forward ((collapse X).value.apply point))).trans
      (congrArg (chart q).forward.apply agrees.symm)

end NaturalCollapse

end
end NatCubical.Glue.Sections.SignatureNativeVaryingBooleanProfiles
