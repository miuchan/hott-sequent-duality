import CubicalSignatureNativeRigidLineCollapse
import CubicalSignatureNativeFixedCodeLineRealization
import CubicalSignatureNativeCodeLineMatchingReindex

namespace NatCubical.Glue.Sections.SignatureNativeVaryingRigidProfileLines

open SignatureIdentityCompiler (Context)
open SignatureNativeRigidTransportProfiles (Rigid Profile profile read_legs)
open SignatureNativeFixedCodeLineTransport (Line Move transportSpan)
open SignatureNativeUniverseRoofs (Model Arrow Marked)
open SignatureNativeRigidLineCollapse (Lower collapse collapseUniform collapse_lower collapse_upper lowerAction lowerAction_reads)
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

variable {A : Context.{u}} {ends : Bool → Model A}

/-- Realize a strict endpoint isomorphism by the original signed
realignment of the pullback of the lower display along the clock
projection. -/
def profileLine (R : Profile ends) : Line ends :=
  SignatureNativeFixedCodeLineRealization.realize ends R.val (SignatureNativeRigidTransportProfiles.backward R)

variable {A B : Context.{u}} {ends : Bool → Model A} {target : Bool → Model B} (f : Map A B)
  (lower : FamilyMap (ends false).family.projection (target false).family.projection f)
  (upper : FamilyMap (ends true).family.projection (target true).family.projection f)

section Lines

variable (P : Profile ends) (Q : Profile target) (agrees : P.val.thenFamily upper = lower.thenFamily Q.val)

private abbrev chosenInverse (R : Profile ends) := Classical.choice R.property
private abbrev chart (R : Profile ends) := wholeChart ends R.val (chosenInverse R)
private abbrev drop (ends : Bool → Model A) := ((ends false).family.reindexFamilyMap (intervalDrop A)).value

private theorem forwards_over (R : Profile ends) {d : Nat} (p : (Lower ends).family.total.At d) :
    ((chart R).forward.apply p).1 = p.1 :=
  congrArg (fun m => m.apply p) (wholeChart_over ends R.val (chosenInverse R))

private theorem backwards_over (R : Profile ends) {d : Nat} (p : (profileLine R).whole.family.total.At d) :
    ((chart R).backward.apply p).1 = p.1 :=
  (forwards_over R ((chart R).backward.apply p)).symm.trans (congrArg Sigma.fst ((chart R).forward_backward p))

private theorem lowerAction_identity {A : Context.{u}} {ends : Bool → Model A} (base : Map A A)
    (map : FamilyMap (ends false).family.projection (ends false).family.projection base)
    (baseId : base = Map.identityMap A) (bodyId : map.value = Map.identityMap _) :
    (lowerAction base map).value = Map.identityMap (Lower ends).family.total := by
  apply Map.equal_of_apply_eq
  intro d p
  apply ((ends false).family.reindexLift (intervalDrop A)).ext
  · exact ((lowerAction base map).over p).trans (congrArg (fun m => (cylinderMap m).apply p.1) baseId)
  · exact (lowerAction_reads base map p).trans (congrArg (fun m => m.apply ((drop ends).apply p)) bodyId)

private theorem lowerAction_chain {K : Context.{u}} {last : Bool → Model K} (g : Map B K) (next : Map A K)
    (second : FamilyMap (target false).family.projection (last false).family.projection g)
    (whole : FamilyMap (ends false).family.projection (last false).family.projection next)
    (base : f.thenMap g = next) (named : lower.value.thenMap second.value = whole.value) :
    (lowerAction f lower).value.thenMap (lowerAction g second).value = (lowerAction next whole).value := by
  apply Map.equal_of_apply_eq
  intro d p
  let q := (lowerAction f lower).value.apply p
  apply ((last false).family.reindexLift (intervalDrop K)).ext
  · exact ((lowerAction g second).over q).trans
      ((congrArg (cylinderMap g).apply ((lowerAction f lower).over p)).trans
        ((congrArg (fun m => m.apply p.1) (SignatureNativeCodeLineGeometry.cylinder_comp f g)).symm.trans
          ((congrArg (fun m => (cylinderMap m).apply p.1) base).trans ((lowerAction next whole).over p).symm)))
  · exact (lowerAction_reads g second q).trans
      ((congrArg second.value.apply (lowerAction_reads f lower p)).trans
        ((congrArg (fun m => m.apply ((drop ends).apply p)) named).trans (lowerAction_reads next whole p).symm))

private def decodeSign (R : Profile ends) :
    (side : Bool) → Arrow (ends side) (ends false)
  | false => FamilyMap.identityFamily _
  | true => (chosenInverse R).inv

private theorem chart_sign (R : Profile ends) (side : Bool) {d : Nat} (p : (ends side).family.total.At d) :
    (drop ends).apply ((chart R).backward.apply (((profileLine R).include side).value.apply p)) =
      (decodeSign R side).value.apply p := by
  cases side with
  | false => exact wholeChart_reads_lower ends R.val (chosenInverse R) p
  | true =>
    let name := (chosenInverse R).inv.value.apply p
    have cancel : R.val.value.apply name = p :=
      congrArg (fun arrow => arrow.value.apply p) (chosenInverse R).inv_forward
    exact (congrArg (fun x => (drop ends).apply ((chart R).backward.apply (((profileLine R).include true).value.apply x)))
      cancel.symm).trans (wholeChart_reads_upper ends R.val (chosenInverse R) name)

include agrees in
private theorem inverse_square {d : Nat} (p : (ends true).family.total.At d) :
    lower.value.apply ((chosenInverse P).inv.value.apply p) =
      (chosenInverse Q).inv.value.apply (upper.value.apply p) := by
  let q := (chosenInverse P).inv.value.apply p
  have before := congrArg (fun m => m.value.apply p) (chosenInverse P).inv_forward
  have after := congrArg (fun m => m.value.apply (lower.value.apply q)) (chosenInverse Q).forward_inv
  have square := congrArg (fun m => m.value.apply q) agrees
  exact after.symm.trans (congrArg (chosenInverse Q).inv.value.apply (square.symm.trans (congrArg upper.value.apply before)))

/-- The actual comparison of canonical rigid lines moves the
constant lower display and then restores the full signed realignment. -/
def action : FamilyMap
    (profileLine P).whole.family.projection (profileLine Q).whole.family.projection (cylinderMap f) where
  value := (chart P).backward.thenMap ((lowerAction f lower).value.thenMap (chart Q).forward)
  over p := (forwards_over Q _).trans (((lowerAction f lower).over _).trans
    (congrArg (cylinderMap f).apply (backwards_over P p)))

theorem action_identity {A : Context.{u}} {ends : Bool → Model A} (base : Map A A)
    (map : FamilyMap (ends false).family.projection (ends false).family.projection base) (R : Profile ends)
    (baseId : base = Map.identityMap A) (bodyId : map.value = Map.identityMap _) :
    (action base map R R).value = Map.identityMap (profileLine R).whole.family.total := by
  apply Map.equal_of_apply_eq
  intro d p
  exact (congrArg (fun m => (chart R).forward.apply (m.apply ((chart R).backward.apply p)))
    (lowerAction_identity base map baseId bodyId)).trans ((chart R).forward_backward p)

theorem action_chain {K : Context.{u}} {last : Bool → Model K} (g : Map B K) (next : Map A K)
    (second : FamilyMap (target false).family.projection (last false).family.projection g)
    (whole : FamilyMap (ends false).family.projection (last false).family.projection next)
    (R : Profile last) (base : f.thenMap g = next) (named : lower.value.thenMap second.value = whole.value) :
    (action f lower P Q).value.thenMap (action g second Q R).value = (action next whole P R).value := by
  apply Map.equal_of_apply_eq
  intro d point
  let p := (chart P).backward.apply point
  exact (congrArg (fun e => (chart R).forward.apply ((lowerAction g second).value.apply e))
    ((chart Q).backward_forward ((lowerAction f lower).value.apply p))).trans
      (congrArg (fun m => (chart R).forward.apply (m.apply p)) (lowerAction_chain f lower g next second whole base named))

/-- The exact varying matching map of canonical signed lines
inherits original uniform fillers from its actual lower endpoint map. -/
def actionMatchingUniform (uniform : UniformFillers (over := matching lower) Cofibrations.original) :
    UniformFillers (over := matching (action f lower P Q)) Cofibrations.original := by
  let native := SignatureNativeCodeLineMatchingReindex.uniform lower (intervalDrop A) (intervalDrop B)
    (cylinderMap f) rfl uniform
  let Target := (cylinderMap f).pullback (profileLine Q).whole.family.projection
  let Raw := (cylinderMap f).pullback (Lower target).family.projection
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
    (lower : FamilyMap (ends false).family.projection (target false).family.projection f)
    (upper : FamilyMap (ends true).family.projection (target true).family.projection f) :
    (side : Bool) → FamilyMap (ends side).family.projection (target side).family.projection f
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
    apply ((target false).family.reindexLift (intervalDrop B)).ext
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

variable (X : Line ends) (rigid : Rigid ends)

private abbrev actualProfile := profile (transportSpan ends X) rigid

private def asChart (R : Profile ends) : Arrow (Lower ends) (profileLine R).whole :=
  ⟨(chart R).forward, forwards_over R⟩

private def chartInverse (R : Profile ends) :
    Inverse (E := SignatureNativeUniverseRoofs.category (Cylinder A)) (asChart R) :=
  ⟨⟨(chart R).backward, backwards_over R⟩,
    FamilyMap.equal_of_value_eq (chart R).backward_forward,
    FamilyMap.equal_of_value_eq (chart R).forward_backward⟩

private theorem collapse_sign (side : Bool) {d : Nat} (p : (ends side).family.total.At d) :
    (collapse X).value.apply ((X.include side).value.apply p) =
      (chart (actualProfile X rigid)).backward.apply (((profileLine (actualProfile X rigid)).include side).value.apply p) := by
  let R := actualProfile X rigid
  apply ((ends false).family.reindexLift (intervalDrop A)).ext
  · exact ((collapse X).over _).trans
      (((X.include side).over p).trans
        ((((profileLine R).include side).over p).symm.trans (backwards_over R _).symm))
  · cases side with
    | false => exact (collapse_lower X (rigid false) p).trans (chart_sign R false p).symm
    | true =>
      have named : (chosenInverse R).inv = SignatureNativeRigidTransportProfiles.read (transportSpan ends X) true :=
        Inverse.unique (chosenInverse R) (SignatureNativeRigidTransportProfiles.readInverse (transportSpan ends X) rigid)
      exact (collapse_upper X (rigid false) p).trans (((congrArg (fun m => m.value.apply p) named).symm).trans
        (chart_sign R true p).symm)

/-- Collapse the original whole line to its strict endpoint transport
profile, with both original signed inclusions commuting. -/
def collapseLine : Move ends X (profileLine (actualProfile X rigid)) where
  whole := (collapse X).thenFamily (asChart (actualProfile X rigid))
  signed side := Map.equal_of_apply_eq fun p =>
    (congrArg (chart (actualProfile X rigid)).forward.apply (collapse_sign X rigid side p)).trans
      ((chart (actualProfile X rigid)).forward_backward _)

theorem collapseLine_marked : Marked (collapseLine X rigid).whole :=
  Marked.thenMap ⟨collapseUniform X (rigid false)⟩ (Marked.ofInverse (chartInverse (actualProfile X rigid)))

theorem line_profile (R : Profile ends) : actualProfile (profileLine R) rigid = R := by
  let S := transportSpan ends (profileLine R)
  apply Subtype.ext
  apply FamilyMap.equal_of_value_eq
  intro d p
  let name := sectionArrow ends R.val (chosenInverse R)
  let q := name.value.apply p
  have lower : (S.leg false).value.apply q = p :=
    congrArg (fun f => f.value.apply p) (section_reads ends R.val (chosenInverse R) false)
  have upper : (S.leg true).value.apply q = R.val.value.apply p :=
    congrArg (fun f => f.value.apply p) (section_reads ends R.val (chosenInverse R) true)
  have output := congrArg (fun f => f.value.apply q) (read_legs S false (rigid true))
  exact (congrArg (profile S rigid).val.value.apply lower).symm.trans (output.trans upper)

end Canonical

section NaturalCollapse

variable (X : Line ends) (Y : Line target) (rigid : Rigid ends) (nextRigid : Rigid target)
  (move : FamilyMap X.whole.family.projection Y.whole.family.projection (cylinderMap f))
  (lowerReads : (X.include false).value.thenMap move.value = lower.value.thenMap (Y.include false).value)

private abbrev P := profile (transportSpan ends X) rigid
private abbrev Q := profile (transportSpan target Y) nextRigid

include lowerReads in
/-- The original collapses to canonical transport lines commute with
strictly varying comparisons of the whole rigid endpoint fibres. This is
an equality on full cubes, prior to any localization. -/
theorem collapseLine_square :
    (collapseLine X rigid).whole.thenFamily (action f lower (P X rigid) (Q Y nextRigid)) =
      move.thenFamily (collapseLine Y nextRigid).whole := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  let p := P X rigid
  let q := Q Y nextRigid
  have agrees := congrArg (fun m => m.value.apply point)
    (SignatureNativeRigidLineCollapse.collapse_natural f lower (nextRigid false) move lowerReads)
  exact (congrArg (fun cube => (chart q).forward.apply ((lowerAction f lower).value.apply cube))
        ((chart p).backward_forward ((collapse X).value.apply point))).trans
      (congrArg (chart q).forward.apply agrees.symm)

end NaturalCollapse

end
end NatCubical.Glue.Sections.SignatureNativeVaryingRigidProfileLines
