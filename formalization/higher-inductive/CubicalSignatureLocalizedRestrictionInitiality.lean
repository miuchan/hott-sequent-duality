import CubicalSignatureLocalizedInitialCone

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection.Localization

open RoofLocalization (Functor Transformation Inverse)
open GuardedDerivedInitiality (Initial)
open PrincipalMatching (SortCategory)

universe u v w x

noncomputable section

variable {C : SortCategory.{u,v}} {D : SortCategory.{w,x}}
  (cMark : ∀ {X Y}, C.Hom X Y → Prop) (dMark : ∀ {X Y}, D.Hom X Y → Prop)
  (extend : Functor C D) (restrict : Functor D C)
  (invertsRestriction : ∀ {X Y} (f : D.Hom X Y), dMark f → Inverse ((includeMaps cMark).map (restrict.map f)))

private abbrev CLoc := category cMark
private abbrev DLoc := category dMark
private abbrev CMaps := includeMaps cMark
private abbrev DMaps := includeMaps dMark
private abbrev localizedRestriction := descend dMark (restrict.comp (CMaps cMark)) invertsRestriction

variable (unit : ∀ X, C.Hom X (restrict.obj (extend.obj X)))
  (unitNatural : ∀ {X Y} (f : C.Hom X Y), C.thenDo (unit X) (restrict.map (extend.map f)) = C.thenDo f (unit Y))
  (unitInverse : ∀ X, Inverse ((CMaps cMark).map (unit X)))
  {start : D.Obj} (initial : Initial (D := DLoc dMark) start)

private abbrev incoming (X : C.Obj) := initial.arrow (extend.obj X)
private abbrev leg (X : C.Obj) := (localizedRestriction cMark dMark restrict invertsRestriction).map (incoming dMark extend initial X)

private theorem leg_natural {X Y : C.Obj} (f : C.Hom X Y) :
    (CLoc cMark).thenDo (leg cMark dMark extend restrict invertsRestriction initial X) ((CMaps cMark).map (restrict.map (extend.map f))) =
      leg cMark dMark extend restrict invertsRestriction initial Y := by
  let U := localizedRestriction cMark dMark restrict invertsRestriction
  let next := (DMaps dMark).map (extend.map f)
  exact (U.map_comp (incoming dMark extend initial X) next).symm.trans (congrArg U.map (initial.unique _ _))

variable {finish : D.Obj} (comparison : D.Hom (extend.obj (restrict.obj start)) finish)
  (designated : D.Hom start finish)
  (designatedInverse : Inverse ((CMaps cMark).map (restrict.map designated)))
  (agrees : C.thenDo (unit (restrict.obj start)) (restrict.map comparison) = restrict.map designated)

include unitInverse designatedInverse agrees in
private theorem leg_at_start :
    leg cMark dMark extend restrict invertsRestriction initial (restrict.obj start) = (CMaps cMark).map (unit (restrict.obj start)) := by
  let L := CLoc cMark
  let Q := CMaps cMark
  let U := localizedRestriction cMark dMark restrict invertsRestriction
  let v := Q.map (restrict.map comparison)
  let u := Q.map (unit (restrict.obj start))
  let after := Q.map (restrict.map designated)
  let inv := unitInverse (restrict.obj start)
  have commute : L.thenDo u v = after := (Q.map_comp _ _).symm.trans (congrArg Q.map agrees)
  let opposite := L.thenDo designatedInverse.inv u
  have right : L.thenDo opposite v = L.id _ :=
    (L.assoc _ _ _).trans ((congrArg (L.thenDo designatedInverse.inv) commute).trans designatedInverse.inv_forward)
  have left : L.thenDo v opposite = L.id _ := by
    apply Inverse.cancel_left inv
    exact (L.assoc _ _ _).symm.trans
      ((congrArg (fun map => L.thenDo map opposite) commute).trans
        ((L.assoc _ _ _).symm.trans ((congrArg (fun map => L.thenDo map u) designatedInverse.forward_inv).trans
          ((L.id_then u).trans (L.then_id u).symm))))
  have arrives : (DLoc dMark).thenDo (incoming dMark extend initial (restrict.obj start)) ((DMaps dMark).map comparison) =
      (DMaps dMark).map designated := (initial.unique _ _).trans (initial.unique _ _).symm
  apply Inverse.cancel_right (arrow := v) ⟨opposite, left, right⟩
  exact (U.map_comp (incoming dMark extend initial (restrict.obj start)) ((DMaps dMark).map comparison)).symm.trans
    ((congrArg U.map arrives).trans commute.symm)

/-- A strict extension and a marked restriction transport localized
    initiality when their unit is inverted and the comparison at the
    initial model factors an invertible restricted map. -/
def restrictInitial : Initial (D := CLoc cMark) (restrict.obj start) :=
  initialOfLocalizedReplacement cMark (extend.comp restrict) unit
    (leg cMark dMark extend restrict invertsRestriction initial) unitInverse unitNatural
    (leg_natural cMark dMark extend restrict invertsRestriction initial)
    (leg_at_start cMark dMark extend restrict invertsRestriction unit unitInverse initial comparison designated designatedInverse agrees)

end
end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection.Localization
