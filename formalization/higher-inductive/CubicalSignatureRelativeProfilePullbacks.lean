import CubicalSignatureNativeGuardedCellModelsPullbacks
import CubicalSignatureBrownMappingPathFibration
import CubicalPresheafSigmaKan

namespace NatCubical.Glue.Sections.SignatureRelativeProfilePullbacks

open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPathFibration (pullbackKan)
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers)

universe u

variable {X Y Z A B C : Presheaf.{u}}
  (p : Map X A) (q : Map Y B) (r : Map Z C)
  (a : Map X Z) (b : Map Y Z) (i : Map A C) (j : Map B C)
  (first : a.thenMap r = p.thenMap i) (next : b.thenMap r = q.thenMap j)

/-- A relative request retains both the target value and the entire
    prescribed source profile. -/
def matching : Map Y (j.pullback r) := TotalPullback.pair b q next

/-- The square of display projections induces the map on the literal
    pullbacks of the total spaces and their profiles. -/
def literal : Map (b.pullback a) (j.pullback i) where
  apply x := ⟨(p.apply x.val.1, q.apply x.val.2),
    (congrArg (fun m => m.apply x.val.2) next).symm.trans
      ((congrArg r.apply x.property).trans (congrArg (fun m => m.apply x.val.1) first))⟩
  natural x sub := Subtype.ext (Prod.ext (p.natural x.val.1 sub) (q.natural x.val.2 sub))

private abbrev readFirst := j.pullbackProjection i
private abbrev stage := p.pullback (readFirst i j)
private abbrev projection := p.pullbackProjection (readFirst i j)

private def request : Map (stage p i j) (j.pullback r) where
  apply x := ⟨(a.apply x.val.2, x.val.1.val.2),
    x.val.1.property.trans ((congrArg i.apply x.property.symm).trans (congrArg (fun m => m.apply x.val.2) first).symm)⟩
  natural x sub := Subtype.ext (Prod.ext (a.natural x.val.2 sub) rfl)

private abbrev attached := (matching q r b j next).pullback (request p r a i j first)

private def pack : Map (b.pullback a) (attached p q r a b i j first next) where
  apply x := ⟨((⟨((literal p q r a b i j first next).apply x, x.val.1), rfl⟩ : (stage p i j).At _), x.val.2),
    Subtype.ext (Prod.ext x.property rfl)⟩
  natural x sub := Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext ((literal p q r a b i j first next).natural x sub) rfl)) rfl)

private def unpack : Map (attached p q r a b i j first next) (b.pullback a) where
  apply x := ⟨(x.val.1.val.2, x.val.2), congrArg (fun v => v.val.1) x.property⟩
  natural _ _ := rfl

private def chart : Iso (b.pullback a) (attached p q r a b i j first next) where
  forward := pack p q r a b i j first next
  backward := unpack p q r a b i j first next
  backward_forward _ := rfl
  forward_backward x := Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext (Subtype.ext (Prod.ext x.val.1.property
      (congrArg (fun v => v.val.2) x.property))) rfl)) rfl)

/-- Relative matching Kan on the right and the chosen left profile
    Kan produce the actual Kan operation on the profile pullback.
    The relative matching condition uses both complete prescribed values. -/
def literalKan (left : Kan Cofibrations.original p)
    (right : Kan Cofibrations.original (matching q r b j next)) :
    Kan Cofibrations.original (literal p q r a b i j first next) := by
  let e := chart p q r a b i j first next
  let large := ((matching q r b j next).pullbackProjection (request p r a i j first)).thenMap (projection p i j)
  have reads : e.over (literal p q r a b i j first next) = large :=
    Map.equal_of_apply_eq fun x => Subtype.ext (Prod.ext x.val.1.property
      (congrArg (fun v => v.val.2) x.property))
  exact e.readKan _ (reads.symm ▸ DependentSum.composedKan
    (pullbackKan p (readFirst i j) left)
    (pullbackKan (matching q r b j next) (request p r a i j first) right))

variable {P R : Presheaf.{u}} {l : Map P X} {e : Map P Y} {l' : Map R A} {e' : Map R B}
  (totals : TotalPullback a b l e) (profiles : TotalPullback i j l' e')

private def coneIso {P X Y Z : Presheaf.{u}} {a : Map X Z} {b : Map Y Z} {l : Map P X} {e : Map P Y}
    (cone : TotalPullback a b l e) : Iso P (b.pullback a) where
  forward := TotalPullback.pair l e cone.square
  backward := cone.unpack
  backward_forward := cone.unpack_pair
  forward_backward point := Subtype.ext (Prod.ext
    (congrArg (fun m => m.apply point) cone.unpack_left) (congrArg (fun m => m.apply point) cone.unpack_right))

/-- The same chosen filler applies to any two exact pullback charts.
    The projection under test is the actual map with the two given
    profile reads. -/
def jointKan (project : Map P R) (left : project.thenMap l' = l.thenMap p)
    (right : project.thenMap e' = e.thenMap q)
    (leftKan : Kan Cofibrations.original p)
    (rightKan : Kan Cofibrations.original (matching q r b j next)) :
    Kan Cofibrations.original project := by
  let into := (coneIso totals).symm
  let out := (coneIso profiles).symm
  let goal := literal p q r a b i j first next
  have reads : goal.thenMap out.forward = into.forward.thenMap project := by
    apply profiles.hom_ext
    · apply Map.equal_of_apply_eq
      intro d x
      exact (congrArg (fun m => m.apply (goal.apply x)) profiles.unpack_left).trans
        ((congrArg p.apply (congrArg (fun m => m.apply x) totals.unpack_left).symm).trans
          (congrArg (fun m => m.apply (totals.unpack.apply x)) left).symm)
    · apply Map.equal_of_apply_eq
      intro d x
      exact (congrArg (fun m => m.apply (goal.apply x)) profiles.unpack_right).trans
        ((congrArg q.apply (congrArg (fun m => m.apply x) totals.unpack_right).symm).trans
          (congrArg (fun m => m.apply (totals.unpack.apply x)) right).symm)
  let backwards : FamilyMap project goal out.backward := {
    value := into.backward
    over x := (out.backward_forward (goal.apply (into.backward.apply x))).symm.trans
      ((congrArg out.backward.apply (congrArg (fun m => m.apply (into.backward.apply x)) reads)).trans
        (congrArg (fun m => out.backward.apply (project.apply m)) (into.forward_backward x)))
  }
  let lift : backwards.Lift := {
    lift _ x _ := into.forward.apply x
    lift_parameter _ x named :=
      (congrArg (fun m => m.apply x) reads).symm.trans
        ((congrArg out.forward.apply named).trans (out.forward_backward _))
    lift_value _ x _ := into.backward_forward x
    ext _ eq := (into.forward_backward _).symm.trans
      ((congrArg into.forward.apply eq).trans (into.forward_backward _))
  }
  exact lift.liftKan (literalKan p q r a b i j first next leftKan rightKan)

section MatchingPullback

variable (project : Map P R) (left : project.thenMap l' = l.thenMap p)
  (right : project.thenMap e' = e.thenMap q)

private def leftRequest : Map (l'.pullback p) (j.pullback r) where
  apply x := ⟨(a.apply x.val.1, e'.apply x.val.2),
    (congrArg (fun m => m.apply x.val.2) profiles.square).symm.trans
      ((congrArg i.apply x.property).trans (congrArg (fun m => m.apply x.val.1) first).symm)⟩
  natural x sub := Subtype.ext (Prod.ext (a.natural x.val.1 sub) (e'.natural x.val.2 sub))

private abbrev selected := (matching q r b j next).pullback (leftRequest p r a i j first profiles)

private def leftPack : Map P (selected p q r a b i j first next profiles) where
  apply x := ⟨((matching project p l l' left.symm).apply x, e.apply x),
    Subtype.ext (Prod.ext (congrArg (fun m => m.apply x) totals.square).symm
      (congrArg (fun m => m.apply x) right).symm)⟩
  natural x sub := Subtype.ext (Prod.ext ((matching project p l l' left.symm).natural x sub) (e.natural x sub))

private def leftUnpack : Map (selected p q r a b i j first next profiles) P :=
  (⟨fun x => ⟨(x.val.1.val.1, x.val.2), congrArg (fun z => z.val.1) x.property⟩, fun _ _ => rfl⟩ :
    Map (selected p q r a b i j first next profiles) (b.pullback a)).thenMap totals.unpack

include totals in
private theorem leftPack_unpack {d : Nat} (x : (selected p q r a b i j first next profiles).At d) :
    (leftPack p q r a b i j first next totals profiles project left right).apply
      ((leftUnpack p q r a b i j first next totals profiles).apply x) = x := by
  let requested : (b.pullback a).At d :=
    ⟨(x.val.1.val.1, x.val.2), congrArg (fun z => z.val.1) x.property⟩
  let out := totals.unpack.apply requested
  have lx : l.apply out = x.val.1.val.1 := congrArg (fun m => m.apply requested) totals.unpack_left
  have rx : e.apply out = x.val.2 := congrArg (fun m => m.apply requested) totals.unpack_right
  have rp : project.apply out = x.val.1.val.2 := profiles.ext_at
    ((congrArg (fun m => m.apply out) left).trans ((congrArg p.apply lx).trans x.val.1.property.symm))
    ((congrArg (fun m => m.apply out) right).trans
      ((congrArg q.apply rx).trans (congrArg (fun z => z.val.2) x.property)))
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext lx rp)) rx)

/-- The relative matching map of the left pullback projection is
    itself a pullback of the actual relative matching map on the
    right, with the entire profile retained. -/
def matchingIso : Iso P (selected p q r a b i j first next profiles) :=
  ⟨leftPack p q r a b i j first next totals profiles project left right,
    leftUnpack p q r a b i j first next totals profiles,
    totals.unpack_pair, leftPack_unpack p q r a b i j first next totals profiles project left right⟩

def matchingKan (chosen : Kan Cofibrations.original (matching q r b j next)) :
    Kan Cofibrations.original (matching project p l l' left.symm) := by
  let chart := matchingIso p q r a b i j first next totals profiles project left right
  let request := leftRequest p r a i j first profiles
  have reads : chart.over (matching project p l l' left.symm) =
      (matching q r b j next).pullbackProjection request :=
    Map.equal_of_apply_eq fun x => congrArg (fun z => z.val.1) (chart.forward_backward x)
  exact chart.readKan _ (reads.symm ▸ pullbackKan (matching q r b j next) request chosen)

def matchingUniform (chosen : UniformFillers (over := matching q r b j next) Cofibrations.original) :
    UniformFillers (over := matching project p l l' left.symm) Cofibrations.original :=
  let chart := matchingIso p q r a b i j first next totals profiles project left right
  let request := leftRequest p r a i j first profiles
  UniformFillers.retract (larger := (matching q r b j next).pullbackProjection request) {
    intoDomain := chart.forward
    backDomain := chart.backward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare x := congrArg (fun z => z.val.1) (chart.forward_backward x)
    domainCancel := chart.backward_forward
    baseCancel _ := rfl } (chosen.pullback request)

end MatchingPullback
end NatCubical.Glue.Sections.SignatureRelativeProfilePullbacks
