import CubicalSignatureNativeSetLineCollapse
import CubicalSignatureNativeFixedCodeLineRealization
import CubicalSignatureNativeCodeLineMatchingReindex

namespace NatCubical.Glue.Sections.SignatureNativeVaryingSetProfileLines

open SignatureIdentityCompiler (Context)
open SignatureNativeSetTransportProfiles (discrete ends Profile profile read_legs)
open SignatureNativeFixedCodeLineTransport (Line Move transportSpan)
open SignatureNativeUniverseRoofs (Arrow Marked)
open SignatureNativeSetLineCollapse (Lower collapse collapseUniform collapse_lower collapse_upper lowerAction lowerAction_reads)
open SignatureNativeCodeLineClockSpan (intervalDrop)
open SignatureNativeCodeLineGeometry (cylinderMap cylinder_endpoint)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeFixedCodeLineRealization
  (wholeChart wholeChart_over wholeChart_reads_lower wholeChart_reads_upper sectionArrow section_reads)
open SignatureNativeCodeLineTableMatching (matching)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open RoofLocalization (Inverse)

universe u

noncomputable section

variable {A : Context.{u}} {D : Bool → Type u}

/-- Realize an arbitrary strict discrete transport by the original
signed realignment of the constant lower display. -/
def profileLine (R : Profile A D) : Line (ends A D) :=
  SignatureNativeFixedCodeLineRealization.realize (ends A D) R.val (SignatureNativeSetTransportProfiles.backward R)

variable {A B : Context.{u}} {D E : Bool → Type u} (f : Map A B)
  (lower : FamilyMap (discrete A (D false)).family.projection (discrete B (E false)).family.projection f)
  (upper : FamilyMap (discrete A (D true)).family.projection (discrete B (E true)).family.projection f)

section Lines

variable (P : Profile A D) (Q : Profile B E) (agrees : P.val.thenFamily upper = lower.thenFamily Q.val)

private abbrev involution (R : Profile A D) := Classical.choice R.property
private abbrev chart (R : Profile A D) := wholeChart (ends A D) R.val (involution R)
private abbrev drop (A : Context.{u}) (D : Bool → Type u) := ((discrete A (D false)).family.reindexFamilyMap (intervalDrop A)).value

private theorem forwards_over (R : Profile A D) {d : Nat} (p : (Lower A D).family.total.At d) :
    ((chart R).forward.apply p).1 = p.1 :=
  congrArg (fun m => m.apply p) (wholeChart_over (ends A D) R.val (involution R))

private theorem backwards_over (R : Profile A D) {d : Nat} (p : (profileLine R).whole.family.total.At d) :
    ((chart R).backward.apply p).1 = p.1 :=
  (forwards_over R ((chart R).backward.apply p)).symm.trans (congrArg Sigma.fst ((chart R).forward_backward p))

private theorem lowerAction_identity {A : Context.{u}} {D : Bool → Type u} (base : Map A A)
    (map : FamilyMap (discrete A (D false)).family.projection (discrete A (D false)).family.projection base)
    (baseId : base = Map.identityMap A) (bodyId : map.value = Map.identityMap _) :
    (lowerAction base map).value = Map.identityMap (Lower A D).family.total := by
  apply Map.equal_of_apply_eq
  intro d p
  apply ((discrete A (D false)).family.reindexLift (intervalDrop A)).ext
  · exact ((lowerAction base map).over p).trans (congrArg (fun m => (cylinderMap m).apply p.1) baseId)
  · exact (lowerAction_reads base map p).trans (congrArg (fun m => m.apply ((drop A D).apply p)) bodyId)

private theorem lowerAction_chain {K : Context.{u}} {H : Bool → Type u} (g : Map B K) (next : Map A K)
    (second : FamilyMap (discrete B (E false)).family.projection (discrete K (H false)).family.projection g)
    (whole : FamilyMap (discrete A (D false)).family.projection (discrete K (H false)).family.projection next)
    (base : f.thenMap g = next) (named : lower.value.thenMap second.value = whole.value) :
    (lowerAction f lower).value.thenMap (lowerAction g second).value = (lowerAction next whole).value := by
  apply Map.equal_of_apply_eq
  intro d p
  let q := (lowerAction f lower).value.apply p
  apply ((discrete K (H false)).family.reindexLift (intervalDrop K)).ext
  · exact ((lowerAction g second).over q).trans
      ((congrArg (cylinderMap g).apply ((lowerAction f lower).over p)).trans
        ((congrArg (fun m => m.apply p.1) (SignatureNativeCodeLineGeometry.cylinder_comp f g)).symm.trans
          ((congrArg (fun m => (cylinderMap m).apply p.1) base).trans ((lowerAction next whole).over p).symm)))
  · exact (lowerAction_reads g second q).trans
      ((congrArg second.value.apply (lowerAction_reads f lower p)).trans
        ((congrArg (fun m => m.apply ((drop A D).apply p)) named).trans (lowerAction_reads next whole p).symm))

private def decodeSign (R : Profile A D) :
    (side : Bool) → Arrow ((ends A D) side) (discrete A (D false))
  | false => FamilyMap.identityFamily _
  | true => (involution R).inv

private theorem chart_sign (R : Profile A D) (side : Bool) {d : Nat} (p : (discrete A (D side)).family.total.At d) :
    (drop A D).apply ((chart R).backward.apply (((profileLine R).include side).value.apply p)) =
      (decodeSign R side).value.apply p := by
  cases side with
  | false => exact wholeChart_reads_lower (ends A D) R.val (involution R) p
  | true =>
    let name := (involution R).inv.value.apply p
    have cancel : R.val.value.apply name = p :=
      congrArg (fun arrow => arrow.value.apply p) (involution R).inv_forward
    exact (congrArg (fun x => (drop A D).apply ((chart R).backward.apply (((profileLine R).include true).value.apply x)))
      cancel.symm).trans (wholeChart_reads_upper (ends A D) R.val (involution R) name)

include agrees in
private theorem inverse_square {d : Nat} (p : (discrete A (D true)).family.total.At d) :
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

theorem action_identity {A : Context.{u}} {D : Bool → Type u} (base : Map A A)
    (map : FamilyMap (discrete A (D false)).family.projection (discrete A (D false)).family.projection base) (R : Profile A D)
    (baseId : base = Map.identityMap A) (bodyId : map.value = Map.identityMap _) :
    (action base map R R).value = Map.identityMap (profileLine R).whole.family.total := by
  apply Map.equal_of_apply_eq
  intro d p
  exact (congrArg (fun m => (chart R).forward.apply (m.apply ((chart R).backward.apply p)))
    (lowerAction_identity base map baseId bodyId)).trans ((chart R).forward_backward p)

theorem action_chain {K : Context.{u}} {H : Bool → Type u} (g : Map B K) (next : Map A K)
    (second : FamilyMap (discrete B (E false)).family.projection (discrete K (H false)).family.projection g)
    (whole : FamilyMap (discrete A (D false)).family.projection (discrete K (H false)).family.projection next)
    (R : Profile K H) (base : f.thenMap g = next) (named : lower.value.thenMap second.value = whole.value) :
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
  let Raw := (cylinderMap f).pullback (Lower B E).family.projection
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

private def signMap (f : Map A B)
    (lower : FamilyMap (discrete A (D false)).family.projection (discrete B (E false)).family.projection f)
    (upper : FamilyMap (discrete A (D true)).family.projection (discrete B (E true)).family.projection f) :
    (side : Bool) → FamilyMap (discrete A (D side)).family.projection (discrete B (E side)).family.projection f
  | false => lower
  | true => upper

include agrees in
/-- The canonical whole line comparison commutes strictly with
both original varying signed inclusions. -/
theorem action_signed (side : Bool) :
    ((profileLine P).include side).value.thenMap (action f lower P Q).value =
      (signMap f lower upper side).value.thenMap ((profileLine Q).include side).value := by
  let n := signMap f lower upper side
  apply Map.equal_of_apply_eq
  intro d point
  let a := (chart P).backward.apply (((profileLine P).include side).value.apply point)
  let b := (chart Q).backward.apply (((profileLine Q).include side).value.apply (n.value.apply point))
  have same : (lowerAction f lower).value.apply a = b := by
    apply ((discrete B (E false)).family.reindexLift (intervalDrop B)).ext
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

section Canonical

variable (X : Line (ends A D))

private abbrev actualProfile := profile (transportSpan (ends A D) X)

private def asChart (R : Profile A D) : Arrow (Lower A D) (profileLine R).whole :=
  ⟨(chart R).forward, forwards_over R⟩

private def chartInverse (R : Profile A D) :
    Inverse (E := SignatureNativeUniverseRoofs.category (Cylinder A)) (asChart R) :=
  ⟨⟨(chart R).backward, backwards_over R⟩,
    FamilyMap.equal_of_value_eq (chart R).backward_forward,
    FamilyMap.equal_of_value_eq (chart R).forward_backward⟩

private theorem collapse_sign (side : Bool) {d : Nat} (p : (discrete A (D side)).family.total.At d) :
    (collapse X).value.apply ((X.include side).value.apply p) =
      (chart (actualProfile X)).backward.apply (((profileLine (actualProfile X)).include side).value.apply p) := by
  let R := actualProfile X
  apply ((discrete A (D false)).family.reindexLift (intervalDrop A)).ext
  · exact ((collapse X).over _).trans
      (((X.include side).over p).trans
        ((((profileLine R).include side).over p).symm.trans (backwards_over R _).symm))
  · cases side with
    | false => exact (collapse_lower X p).trans (chart_sign R false p).symm
    | true =>
      have named : (involution R).inv = SignatureNativeSetTransportProfiles.read (transportSpan (ends A D) X) true :=
        Inverse.unique (involution R) (SignatureNativeSetTransportProfiles.readInverse (transportSpan (ends A D) X))
      exact (collapse_upper X p).trans (((congrArg (fun m => m.value.apply p) named).symm).trans
        (chart_sign R true p).symm)

/-- Collapse the original whole line to its strict set-transport
profile, with both original signed inclusions commuting. -/
def collapseLine : Move (ends A D) X (profileLine (actualProfile X)) where
  whole := (collapse X).thenFamily (asChart (actualProfile X))
  signed side := Map.equal_of_apply_eq fun p =>
    (congrArg (chart (actualProfile X)).forward.apply (collapse_sign X side p)).trans
      ((chart (actualProfile X)).forward_backward _)

theorem collapseLine_marked : Marked (collapseLine X).whole :=
  Marked.thenMap ⟨collapseUniform X⟩ (Marked.ofInverse (chartInverse (actualProfile X)))

theorem line_profile (R : Profile A D) : actualProfile (profileLine R) = R := by
  let S := transportSpan (ends A D) (profileLine R)
  apply Subtype.ext
  apply FamilyMap.equal_of_value_eq
  intro d p
  let name := sectionArrow (ends A D) R.val (involution R)
  let q := name.value.apply p
  have lower : (S.leg false).value.apply q = p :=
    congrArg (fun f => f.value.apply p) (section_reads (ends A D) R.val (involution R) false)
  have upper : (S.leg true).value.apply q = R.val.value.apply p :=
    congrArg (fun f => f.value.apply p) (section_reads (ends A D) R.val (involution R) true)
  have output := congrArg (fun f => f.value.apply q) (read_legs S false)
  exact (congrArg (profile S).val.value.apply lower).symm.trans (output.trans upper)

end Canonical

section NaturalCollapse

variable (X : Line (ends A D)) (Y : Line (ends B E))
  (move : FamilyMap X.whole.family.projection Y.whole.family.projection (cylinderMap f))
  (lowerReads : (X.include false).value.thenMap move.value = lower.value.thenMap (Y.include false).value)

private abbrev P := profile (transportSpan (ends A D) X)
private abbrev Q := profile (transportSpan (ends B E) Y)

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
    (SignatureNativeSetLineCollapse.collapse_natural f lower move lowerReads)
  exact (congrArg (fun cube => (chart q).forward.apply ((lowerAction f lower).value.apply cube))
        ((chart p).backward_forward ((collapse X).value.apply point))).trans
      (congrArg (chart q).forward.apply agrees.symm)

end NaturalCollapse

end
end NatCubical.Glue.Sections.SignatureNativeVaryingSetProfileLines
