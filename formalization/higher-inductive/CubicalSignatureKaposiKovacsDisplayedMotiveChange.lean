import CubicalPresheafSigmaBaseChange
import CubicalSignatureKaposiKovacsDisplayedRulesJ
import CubicalSignatureKaposiKovacsDisplayedGeneralMotive

namespace NatCubical.Glue.Sections

universe u v w x y z q

namespace FamilyMap

variable {N : Presheaf.{u}} {O : Presheaf.{v}} {A : Presheaf.{w}} {B : Presheaf.{x}}
  {K : Presheaf.{y}} {L : Presheaf.{z}}
  {newOver : Map N A} {oldOver : Map O B} {base : Map A B}
  (map : FamilyMap newOver oldOver base)
  (left : Map K A) (right : Map L B) (change : Map K L)
  (square : left.thenMap base = change.thenMap right)

/-- Compare the chosen pullbacks along a commuting parameter square. -/
def pullbackChange :
    FamilyMap (newOver.pullbackProjection left) (oldOver.pullbackProjection right) change where
  value := {
    apply := fun each => ⟨(change.apply each.val.1, map.value.apply each.val.2),
      (map.over each.val.2).trans ((congrArg base.apply each.property).trans
        (congrArg (fun route => route.apply each.val.1) square))⟩
    natural := fun each sub => Subtype.ext (Prod.ext (change.natural each.val.1 sub)
      (map.value.natural each.val.2 sub)) }
  over _ := rfl

theorem pullbackChange_projects :
    (pullbackChange map left right change square).value.thenMap (oldOver.pullbackForget right) =
      (newOver.pullbackForget left).thenMap map.value := rfl

theorem pullbackChange_preserves {cof : Cofibrations} {newKan : Kan cof newOver} {oldKan : Kan cof oldOver}
    (preserves : map.Preserves newKan oldKan) :
    (pullbackChange map left right change square).Preserves
      ((newOver.pullbackLift left).liftKan newKan) ((oldOver.pullbackLift right).liftKan oldKan) := by
  intro d box allowed
  let changeFamily := pullbackChange map left right change square
  let sourceKan := (newOver.pullbackLift left).liftKan newKan
  let targetKan := (oldOver.pullbackLift right).liftKan oldKan
  let restricted := changeFamily.mapBox box
  apply (oldOver.pullbackLift right).ext
  · exact (changeFamily.over _).trans ((congrArg change.apply (sourceKan.atUpper box allowed)).trans
      ((changeFamily.mapBox_upper box).trans (targetKan.atUpper restricted allowed).symm))
  · have compare : map.mapBox ((newOver.pullbackFamilyMap left).mapBox box) =
        (oldOver.pullbackFamilyMap right).mapBox restricted := by
      apply Box.ext_components
      · exact congrArg (fun route => route.apply box.parameter) square
      · rfl
      · rfl
      · intros; rfl
    have sourceRead := (newOver.pullbackLift left).liftKan_preserves newKan box allowed
    have targetRead := (oldOver.pullbackLift right).liftKan_preserves oldKan restricted allowed
    change map.value.apply ((newOver.pullbackForget left).apply (sourceKan.compose box allowed)) =
      (oldOver.pullbackForget right).apply (targetKan.compose restricted allowed)
    exact (congrArg map.value.apply sourceRead).trans ((preserves ((newOver.pullbackFamilyMap left).mapBox box) allowed).trans
      ((oldKan.compose_equal compare allowed allowed).trans targetRead.symm))

end FamilyMap

namespace SignatureKaposiKovacsDisplayedMotiveChange

open BasedIdentity (PointedFamily PointedMap Motive MotiveMap)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsDisplayedRulesJ (liftedPointed pointedProjection MotiveDisplay)

variable {A B : Context.{u}}
  {oldPointed : PointedFamily.{u+1,u+1} A} {newPointed : PointedFamily.{u+1,u+1} B}
  {oldPredicate : Fibrant.{u+1,q} oldPointed.total} {newPredicate : Fibrant.{u+1,q} newPointed.total}
  {oldLift : Map A oldPredicate.family.total} {newLift : Map B newPredicate.family.total}
  {oldStarts : ∀ {d} (x : A.At d), oldPredicate.family.projection.apply (oldLift.apply x) = oldPointed.point.apply x}
  {newStarts : ∀ {d} (x : B.At d), newPredicate.family.projection.apply (newLift.apply x) = newPointed.point.apply x}
  {change : Map B A} {base : PointedMap newPointed oldPointed change}
  {old : Motive.{u+1,u+1,u+1} oldPointed} {next : Motive.{u+1,u+1,u+1} newPointed}
  (underlying : MotiveMap base next old)
  (shown : PointedMap (liftedPointed newPointed newPredicate newLift newStarts)
    (liftedPointed oldPointed oldPredicate oldLift oldStarts) change)

private abbrev oldProjection := pointedProjection oldPointed oldPredicate oldLift oldStarts
private abbrev newProjection := pointedProjection newPointed newPredicate newLift newStarts

variable (square : newProjection.basedMap.thenMap base.basedMap = shown.basedMap.thenMap oldProjection.basedMap)

/-- A joint value carries both the displayed proof and the ordinary
motive value along the same commuting square of based contexts. -/
abbrev jointMap := underlying.values.pullbackChange newProjection.basedMap oldProjection.basedMap shown.basedMap square

variable (oldDisplay : MotiveDisplay oldPointed oldPredicate oldLift oldStarts old)
  (nextDisplay : MotiveDisplay newPointed newPredicate newLift newStarts next)
  (displayed : FamilyMap nextDisplay.family.family.projection oldDisplay.family.family.projection
    (jointMap underlying shown square).value)
  (displayPreserves : displayed.Preserves nextDisplay.family.kan oldDisplay.family.kan)
  (method : nextDisplay.method.thenMap displayed.value = change.thenMap oldDisplay.method)

/-- The comparison preserves the two chosen compositions and the
actual method of the total displayed motive. -/
def totalMap : MotiveMap shown nextDisplay.totalMotive oldDisplay.totalMotive where
  values := DependentSum.changeFamily (jointMap underlying shown square) displayed
  preserves := DependentSum.change_preserves _ _
    (underlying.values.pullbackChange_preserves newProjection.basedMap oldProjection.basedMap shown.basedMap square underlying.preserves)
    displayPreserves
  method parameter := congrArg (fun name => name.apply parameter) method

include displayPreserves method in
theorem eliminate_along {E : Context.{u}}
    (arguments : Map E (liftedPointed newPointed newPredicate newLift newStarts).based) :
    (arguments.thenMap nextDisplay.totalMotive.eliminateMap).thenMap displayed.value =
      (arguments.thenMap shown.basedMap).thenMap oldDisplay.totalMotive.eliminateMap :=
  Map.equal_of_apply_eq fun point =>
    (totalMap underlying shown square oldDisplay nextDisplay displayed displayPreserves method).eliminate (arguments.apply point)

end SignatureKaposiKovacsDisplayedMotiveChange

namespace SignatureKaposiKovacsDisplayedMotiveChange

open SignatureIdentityCompiler (Context)
open BasedIdentity (PointedFamily PointedMap Motive MotiveMap)
open SignatureKaposiKovacsDisplayedGeneralMotive (pullMotive)

variable {A B P Q : Context.{u}}
  {nativeOld : PointedFamily.{u+1,u+1} A} {nativeNext : PointedFamily.{u+1,u+1} B}
  {relativeOld : PointedFamily.{u+1,u+1} P} {relativeNext : PointedFamily.{u+1,u+1} Q}
  {nativeChange : Map B A} {change : Map Q P} {oldErase : Map P A} {nextErase : Map Q B}
  {nativeBase : PointedMap nativeNext nativeOld nativeChange}
  {old : Motive.{u+1,u+1,u+1} nativeOld} {next : Motive.{u+1,u+1,u+1} nativeNext}
  (ordinary : MotiveMap nativeBase next old)
  (oldProjection : PointedMap relativeOld nativeOld oldErase) (nextProjection : PointedMap relativeNext nativeNext nextErase)
  (relative : PointedMap relativeNext relativeOld change)
  (onParameters : nextErase.thenMap nativeChange = change.thenMap oldErase)
  (square : nextProjection.basedMap.thenMap nativeBase.basedMap = relative.basedMap.thenMap oldProjection.basedMap)

/-- Compare two pulled motives along the same native and displayed
parameter maps, with their actual methods at reflexivity. -/
def pullMotiveChange : MotiveMap relative (pullMotive nextProjection next) (pullMotive oldProjection old) where
  values := ordinary.values.pullbackChange nextProjection.basedMap oldProjection.basedMap relative.basedMap square
  preserves := ordinary.values.pullbackChange_preserves nextProjection.basedMap oldProjection.basedMap relative.basedMap
    square ordinary.preserves
  method parameter := Subtype.ext (Prod.ext (relative.refl parameter)
    ((ordinary.method (nextErase.apply parameter)).trans
      (congrArg old.method.apply (congrArg (fun map => map.apply parameter) onParameters))))

end SignatureKaposiKovacsDisplayedMotiveChange
end NatCubical.Glue.Sections
