import CubicalSignatureNativeSignedSpanGlueData

namespace NatCubical.Glue.Sections.SignatureNativeSignedRestriction

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeFixedCodeLineTransport (Line)
open SignatureNativeUniverseRoofs (Model)
open SignatureNativeSignedSpanGlueData (face sign sign_value sign_endpoint endpoint_sign)
open SignatureNativePrefixCodeLineKanRealignment (signFace signFace_iff)
open SignatureNativeClockEndpoints (readSign readSign_end)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A} {ambient : Model (Cylinder A)}

/-- A signed inclusion into an ambient family, before imposing its
    signed restriction on all cubes. -/
abbrev Inclusions (ambient : Model (Cylinder A)) (ends : Bool → Model A) :=
  ∀ side, FamilyMap (ends side).family.projection ambient.family.projection (endpointMap A side)

variable (signed : Inclusions ambient ends)

abbrev Total := ambient.family.total

/-- Each signed restriction is in the image of its prescribed endpoint. -/
def AtSigns {d : Nat} (value : (Total (ambient := ambient)).At d) : Prop :=
  ∀ {e : Nat} (sub : CubeSub d e) (side : Bool), (signFace A side).Holds ((Cylinder A).restrict value.1 sub) →
    ∃ endpoint : (ends side).family.total.At e, (signed side).value.apply endpoint = ambient.family.total.restrict value sub

theorem restrict_atSigns {d e : Nat} (value : (Total (ambient := ambient)).At d)
    (visible : AtSigns signed value) (sub : CubeSub d e) : AtSigns signed (ambient.family.total.restrict value sub) := by
  intro k next side active
  obtain ⟨point, reads⟩ := visible (sub.thenDo next) side (((Cylinder A).compose value.1 sub next) ▸ active)
  exact ⟨point, reads.trans (ambient.family.total.compose value sub next).symm⟩

private theorem fibre_heq {d : Nat} {parameter other : (Cylinder A).At d}
    {x : {value : ambient.family.fibre parameter // AtSigns signed ⟨parameter, value⟩}}
    {y : {value : ambient.family.fibre other // AtSigns signed ⟨other, value⟩}}
    (same : parameter = other) (values : HEq x.val y.val) : HEq x y := by
  cases same
  exact heq_of_eq (Subtype.ext (eq_of_heq values))

/-- The relative carrier stays small as a subtype of each original
    displayed fibre. Its restrictions are the actual ambient restrictions. -/
def display : Displayed.{u+1,u} (Cylinder A) where
  fibre parameter := {value : ambient.family.fibre parameter // AtSigns signed ⟨parameter, value⟩}
  restrict {_d _e parameter} value sub :=
    ⟨ambient.family.restrict value.val sub, restrict_atSigns signed ⟨parameter, value.val⟩ value.property sub⟩
  identity {_d parameter} value :=
    fibre_heq signed ((Cylinder A).identity parameter) (ambient.family.identity value.val)
  compose {_d _e _k parameter} value sub next :=
    fibre_heq signed ((Cylinder A).compose parameter sub next) (ambient.family.compose value.val sub next)
  congruent {_d _e parameter} value _sub _other same :=
    fibre_heq signed ((Cylinder A).congruent parameter same) (ambient.family.congruent value.val same)

def embed : FamilyMap (display signed).projection ambient.family.projection (Map.identityMap (Cylinder A)) :=
  ⟨⟨fun point => ⟨point.1, point.2.val⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

theorem embed_injective {d : Nat} : Function.Injective (@(embed signed).value.apply d) := by
  intro first next same
  obtain ⟨a, i⟩ := first
  obtain ⟨b, j⟩ := next
  change (⟨a, i.val⟩ : ambient.family.total.At d) = ⟨b, j.val⟩ at same
  exact Sigma.ext (Sigma.mk.inj same).1 (fibre_heq signed (Sigma.mk.inj same).1 (Sigma.mk.inj same).2)

def take {d : Nat} (point : ambient.family.total.At d) (visible : AtSigns signed point) :
    (display signed).total.At d := ⟨point.1, ⟨point.2, visible⟩⟩

/-- A map factors through the relative carrier when every image cube
    has the prescribed signed restrictions. -/
def factor {B : Context.{u}} {source : Displayed.{u+1,u} B} {change : Map B (Cylinder A)}
    (map : FamilyMap source.projection ambient.family.projection change)
    (seen : ∀ {d} (point : source.total.At d), AtSigns signed (map.value.apply point)) :
    FamilyMap source.projection (display signed).projection change where
  value := ⟨fun point => take signed (map.value.apply point) (seen point), fun point sub =>
    embed_injective signed (map.value.natural point sub)⟩
  over point := map.over point

theorem factor_reads {B : Context.{u}} {source : Displayed.{u+1,u} B} {change : Map B (Cylinder A)}
    (map : FamilyMap source.projection ambient.family.projection change)
    (seen : ∀ {d} (point : source.total.At d), AtSigns signed (map.value.apply point)) :
    (factor signed map seen).value.thenMap (embed signed).value = map.value := rfl

theorem onFace {d : Nat} (side : Bool) (parameter : A.At d) :
    (signFace A side).Holds ((endpointMap A side).apply parameter) :=
  (signFace_iff A side _).mpr rfl

theorem signedTag {d : Nat} (point : (Cylinder A).At d) (side : Bool)
    (active : (signFace A side).Holds point) : readSign point.2 = side :=
  (congrArg readSign ((signFace_iff A side point).mp active)).trans (readSign_end side)

/-- Every restriction of an inserted endpoint remains in that endpoint. -/
theorem signed_atSigns (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    AtSigns signed ((signed side).value.apply point) := by
  intro e sub tag active
  have name : (Cylinder A).restrict ((signed side).value.apply point).1 sub =
      (endpointMap A side).apply (A.restrict point.1 sub) :=
    (congrArg ((Cylinder A).restrict · sub) ((signed side).over point)).trans
      ((endpointMap A side).natural point.1 sub)
  have same : tag = side := (signedTag _ tag active).symm.trans
    ((congrArg (fun cube : (Cylinder A).At e => readSign cube.2) name).trans (readSign_end side))
  subst tag
  exact ⟨(ends side).family.total.restrict point sub, ((signed side).value.natural point sub).symm⟩

def insert (side : Bool) := factor signed (signed side) (signed_atSigns signed side)

def lineLift (X : Line ends) (side : Bool) : (X.include side).Lift :=
  X.whole.family.realizedLift (endpointMap A side) (congrArg Fibrant.family (X.atEnd side))

theorem signedNamed {d : Nat} (point : (Cylinder A).At d) (side : Bool)
    (active : (signFace A side).Holds point) : (endpointMap A side).apply point.1 = point :=
  Prod.ext rfl ((signFace_iff A side point).mp active).symm

private theorem atIdentity {d : Nat} (side : Bool) (point : (display signed).total.At d)
    (active : (signFace A side).Holds point.1) :
    ∃ value : (ends side).family.total.At d,
      (signed side).value.apply value = (embed signed).value.apply point := by
  obtain ⟨value, reads⟩ := point.2.property CubeSub.identity side
    (((Cylinder A).identity point.1).symm ▸ active)
  exact ⟨value, reads.trans (ambient.family.total.identity _)⟩

private def readInsert {d : Nat} (side : Bool) (parameter : A.At d) (point : (display signed).total.At d)
    (named : point.1 = (endpointMap A side).apply parameter) : (ends side).family.total.At d :=
  Classical.choose (atIdentity signed side point (named.symm ▸ onFace side parameter))

private theorem readInsert_value {d : Nat} (side : Bool) (parameter : A.At d) (point : (display signed).total.At d)
    (named : point.1 = (endpointMap A side).apply parameter) :
    (signed side).value.apply (readInsert signed side parameter point named) = (embed signed).value.apply point :=
  Classical.choose_spec (atIdentity signed side point (named.symm ▸ onFace side parameter))

/-- At a signed cube, the prescribed image determines the complete
    relative cube. This is the actual endpoint pullback. -/
def insertLift (side : Bool) (injective : ∀ {d : Nat}, Function.Injective (@(signed side).value.apply d)) :
    (insert signed side).Lift where
  lift := readInsert signed side
  lift_parameter parameter point named :=
    (congrArg Prod.fst (((signed side).over _).symm.trans
      ((congrArg Sigma.fst (readInsert_value signed side parameter point named)).trans named)))
  lift_value parameter point named := embed_injective signed (readInsert_value signed side parameter point named)
  ext _ agrees := injective (congrArg (embed signed).value.apply agrees)

end
end NatCubical.Glue.Sections.SignatureNativeSignedRestriction
