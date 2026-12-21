import CubicalSignatureGuardedDerivedInitiality
import CubicalSignatureGuardedCarrierReflection

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

namespace GuardedCarrierReflection.Localization

open RoofLocalization (Inverse)
open GuardedDerivedInitiality (Initial)

universe u v

variable {D : SortCategory.{u,v}} (marked : ∀ {first next}, D.Hom first next → Prop)
  {start : D.Obj} (centre : ∀ target, (category marked).Hom start target)
  (natural : ∀ {first next} (f : D.Hom first next),
    (category marked).thenDo (centre first) ((includeMaps marked).map f) = centre next)

include natural in
private theorem centre_word {first next : D.Obj} (word : Word marked first next) :
    (category marked).thenDo (centre first) (read marked word) = centre next := by
  induction word with
  | id first => exact (category marked).then_id _
  | send f => exact natural f
  | undo f certified =>
    let inverse := inverts marked f certified
    apply Inverse.cancel_right inverse
    exact ((category marked).assoc _ inverse.inv ((includeMaps marked).map f)).trans
      ((congrArg ((category marked).thenDo (centre _)) inverse.inv_forward).trans
        (((category marked).then_id _).trans (natural f).symm))
  | append first next atFirst atNext =>
    exact ((category marked).assoc (centre _) (read marked first) (read marked next)).symm.trans
      ((congrArg (fun map => (category marked).thenDo map (read marked next)) atFirst).trans atNext)

/-- A cone natural on the original arrows is natural on all localized
    arrows. Its identity component makes its vertex initial. -/
def initialOfCone (atStart : centre start = (category marked).id start) :
    Initial (D := category marked) start where
  arrow := centre
  unique target other := by
    obtain ⟨word, rfl⟩ := Quotient.exists_rep other
    exact ((category marked).id_then (read marked word)).symm.trans
      ((congrArg (fun map => (category marked).thenDo map (read marked word)) atStart.symm).trans
        (centre_word marked centre natural word))

section Replacement

open RoofLocalization (Functor)

variable (replacement : Functor D D) (unit : ∀ target, D.Hom target (replacement.obj target))
  (localizedLift : ∀ target, (category marked).Hom start (replacement.obj target))
  (inverted : ∀ target, Inverse ((includeMaps marked).map (unit target)))
  (unitNatural : ∀ {first next} (f : D.Hom first next),
    D.thenDo (unit first) (replacement.map f) = D.thenDo f (unit next))
  (localizedNatural : ∀ {first next} (f : D.Hom first next),
    (category marked).thenDo (localizedLift first) ((includeMaps marked).map (replacement.map f)) = localizedLift next)

private abbrev replacedCentre (target : D.Obj) : (category marked).Hom start target :=
  (category marked).thenDo (localizedLift target) (inverted target).inv

include unitNatural localizedNatural in
private theorem replacedCentre_natural {first next : D.Obj} (f : D.Hom first next) :
    (category marked).thenDo (replacedCentre marked replacement unit localizedLift inverted first) ((includeMaps marked).map f) =
      replacedCentre marked replacement unit localizedLift inverted next := by
  let L := category marked
  let Q := includeMaps marked
  let v := inverted first
  let w := inverted next
  have square : L.thenDo (Q.map f) (Q.map (unit next)) = L.thenDo (Q.map (unit first)) (Q.map (replacement.map f)) :=
    (Q.map_comp f (unit next)).symm.trans ((congrArg Q.map (unitNatural f).symm).trans (Q.map_comp (unit first) (replacement.map f)))
  apply Inverse.cancel_right w
  have before : L.thenDo (L.thenDo (L.thenDo (localizedLift first) v.inv) (Q.map f)) (Q.map (unit next)) =
      L.thenDo (localizedLift first) (Q.map (replacement.map f)) := calc
    _ =
        L.thenDo (L.thenDo (localizedLift first) v.inv) (L.thenDo (Q.map f) (Q.map (unit next))) := L.assoc _ _ _
    _ = L.thenDo (L.thenDo (localizedLift first) v.inv) (L.thenDo (Q.map (unit first)) (Q.map (replacement.map f))) :=
      congrArg (L.thenDo _) square
    _ = L.thenDo (L.thenDo (L.thenDo (localizedLift first) v.inv) (Q.map (unit first))) (Q.map (replacement.map f)) :=
      (L.assoc _ _ _).symm
    _ = L.thenDo (L.thenDo (localizedLift first) (L.thenDo v.inv (Q.map (unit first)))) (Q.map (replacement.map f)) :=
      congrArg (fun map => L.thenDo map (Q.map (replacement.map f))) (L.assoc _ _ _)
    _ = L.thenDo (localizedLift first) (Q.map (replacement.map f)) :=
      congrArg (fun map => L.thenDo map (Q.map (replacement.map f)))
        ((congrArg (L.thenDo (localizedLift first)) v.inv_forward).trans (L.then_id _))
  exact before.trans ((localizedNatural f).trans
    ((L.assoc _ _ _).trans ((congrArg (L.thenDo (localizedLift next)) w.inv_forward).trans (L.then_id _))).symm)

/-- A replacement with invertible units can carry a cone whose legs are
    already localized maps, including maps produced by earlier stages. -/
def initialOfLocalizedReplacement (atStart : localizedLift start = (includeMaps marked).map (unit start)) :
    Initial (D := category marked) start :=
  initialOfCone marked (replacedCentre marked replacement unit localizedLift inverted)
    (replacedCentre_natural marked replacement unit localizedLift inverted unitNatural localizedNatural)
    ((congrArg (fun map => (category marked).thenDo map (inverted start).inv) atStart).trans (inverted start).forward_inv)

omit localizedLift localizedNatural in
/-- A strict cone gives the same result by including its arrows. -/
def initialOfReplacement (lift : ∀ target, D.Hom start (replacement.obj target))
    (inverted : ∀ target, Inverse ((includeMaps marked).map (unit target)))
    (unitNatural : ∀ {first next} (f : D.Hom first next),
      D.thenDo (unit first) (replacement.map f) = D.thenDo f (unit next))
    (liftNatural : ∀ {first next} (f : D.Hom first next), D.thenDo (lift first) (replacement.map f) = lift next)
    (atStart : (includeMaps marked).map (lift start) = (includeMaps marked).map (unit start)) :
    Initial (D := category marked) start :=
  initialOfLocalizedReplacement marked replacement unit (fun target => (includeMaps marked).map (lift target)) inverted unitNatural
    (fun f => ((includeMaps marked).map_comp _ _).symm.trans (congrArg (includeMaps marked).map (liftNatural f))) atStart

end Replacement

/-- In the localization a marked arrow and any other arrow with the
    same strict section give the same map. -/
theorem equal_of_marked_section {source target : D.Obj} (first next : D.Hom source target)
    (sectionMap : D.Hom target source) (certified : marked first)
    (left : D.thenDo sectionMap first = D.id target) (right : D.thenDo sectionMap next = D.id target) :
    (includeMaps marked).map first = (includeMaps marked).map next := by
  let L := category marked
  let Q := includeMaps marked
  let cap := Q.map sectionMap
  let a := Q.map first
  let b := Q.map next
  let inv := inverts marked first certified
  have cap_a : L.thenDo cap a = L.id target :=
    (Q.map_comp sectionMap first).symm.trans ((congrArg Q.map left).trans (Q.map_id target))
  have cap_b : L.thenDo cap b = L.id target :=
    (Q.map_comp sectionMap next).symm.trans ((congrArg Q.map right).trans (Q.map_id target))
  have a_cap : L.thenDo a cap = L.id source := by
    apply Inverse.cancel_right inv
    exact (L.assoc a cap a).trans
      ((congrArg (L.thenDo a) cap_a).trans ((L.then_id a).trans (L.id_then a).symm))
  exact Inverse.cancel_left ⟨a, cap_a, a_cap⟩ (cap_a.trans cap_b.symm)

end GuardedCarrierReflection.Localization
end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
