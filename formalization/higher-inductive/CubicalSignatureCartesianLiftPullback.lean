import CubicalSignatureMarkedRowCartesianLifts
import CubicalSignatureOperationalHypercovers

namespace NatCubical.Glue.Sections.SignatureCartesianLiftPullback

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open OperationalHypercovers (Pullback)
open SignatureMarkedRowCartesianLifts (Lift baseArrow baseArrow_comp)

universe u v

variable {C : SortCategory.{u,u}} {B : SortCategory.{v,v}} (p : Functor C B)
  {X Z : C.Obj} {y : B.Obj} {w : B.Hom y (p.obj Z)}
  (incoming : C.Hom X Z) (rightLift : Lift p Z rfl w)
  (base : Pullback (p.map incoming) w) (leftLift : Lift p X rfl base.left)

private theorem fits : baseArrow p leftLift.read rfl (C.thenDo leftLift.project incoming) = B.thenDo base.right w :=
  (baseArrow_comp p leftLift.read rfl rfl _ _).trans
    ((congrArg (fun m => B.thenDo m (p.map incoming)) leftLift.projects).trans base.square)

private def right : C.Hom leftLift.source rightLift.source :=
  rightLift.factor leftLift.read base.right (C.thenDo leftLift.project incoming) (fits p incoming base leftLift)

private theorem right_base : baseArrow p leftLift.read rightLift.read (right p incoming rightLift base leftLift) = base.right :=
  rightLift.factor_base _ _ _ _

private theorem right_reads :
    C.thenDo (right p incoming rightLift base leftLift) rightLift.project = C.thenDo leftLift.project incoming :=
  rightLift.factor_project _ _ _ _

section Cone

variable {T : C.Obj} (a : C.Hom T X) (b : C.Hom T rightLift.source)
  (square : C.thenDo a incoming = C.thenDo b rightLift.project)

include square in
private theorem earlierSquare : B.thenDo (p.map a) (p.map incoming) = B.thenDo (baseArrow p rfl rightLift.read b) w :=
  (p.map_comp a incoming).symm.trans ((congrArg p.map square).trans
    ((baseArrow_comp p rfl rightLift.read rfl b rightLift.project).trans
      (congrArg (B.thenDo (baseArrow p rfl rightLift.read b)) rightLift.projects)))

private def earlierLift : B.Hom (p.obj T) base.apex :=
  base.lift (p.map a) (baseArrow p rfl rightLift.read b) (earlierSquare p incoming rightLift a b square)

private theorem nameLeft : B.thenDo (earlierLift p incoming rightLift base a b square) base.left = p.map a :=
  base.lift_left _ _ _

private theorem nameRight : B.thenDo (earlierLift p incoming rightLift base a b square) base.right =
    baseArrow p rfl rightLift.read b := base.lift_right _ _ _

private def through : C.Hom T leftLift.source :=
  leftLift.factor rfl (earlierLift p incoming rightLift base a b square) a (nameLeft p incoming rightLift base a b square).symm

private theorem through_left : C.thenDo (through p incoming rightLift base leftLift a b square) leftLift.project = a :=
  leftLift.factor_project _ _ _ _

private theorem through_base : baseArrow p rfl leftLift.read (through p incoming rightLift base leftLift a b square) =
    earlierLift p incoming rightLift base a b square := leftLift.factor_base _ _ _ _

private theorem through_right : C.thenDo (through p incoming rightLift base leftLift a b square)
    (right p incoming rightLift base leftLift) = b := by
  let candidate := C.thenDo (through p incoming rightLift base leftLift a b square) (right p incoming rightLift base leftLift)
  have reads : C.thenDo candidate rightLift.project = C.thenDo b rightLift.project :=
    (C.assoc _ _ _).trans ((congrArg (C.thenDo (through p incoming rightLift base leftLift a b square))
      (right_reads p incoming rightLift base leftLift)).trans ((C.assoc _ _ _).symm.trans
        ((congrArg (fun m => C.thenDo m incoming) (through_left p incoming rightLift base leftLift a b square)).trans square)))
  have earlier : baseArrow p rfl rightLift.read candidate = baseArrow p rfl rightLift.read b :=
    (baseArrow_comp p rfl leftLift.read rightLift.read _ _).trans
      ((congrArg (fun m => B.thenDo m (baseArrow p leftLift.read rightLift.read (right p incoming rightLift base leftLift)))
        (through_base p incoming rightLift base leftLift a b square)).trans
        ((congrArg (B.thenDo (earlierLift p incoming rightLift base a b square)) (right_base p incoming rightLift base leftLift)).trans
          (nameRight p incoming rightLift base a b square)))
  have fit : p.map (C.thenDo b rightLift.project) = B.thenDo (baseArrow p rfl rightLift.read b) w :=
    (baseArrow_comp p rfl rightLift.read rfl _ _).trans
      (congrArg (B.thenDo (baseArrow p rfl rightLift.read b)) rightLift.projects)
  exact (rightLift.factor_unique rfl _ _ fit candidate earlier reads).trans
    (rightLift.factor_unique rfl _ _ fit b rfl rfl).symm

private theorem through_unique (candidate : C.Hom T leftLift.source)
    (first : C.thenDo candidate leftLift.project = a) (last : C.thenDo candidate (right p incoming rightLift base leftLift) = b) :
    candidate = through p incoming rightLift base leftLift a b square := by
  let earlier := baseArrow p rfl leftLift.read candidate
  have left : B.thenDo earlier base.left = p.map a :=
    (congrArg (B.thenDo earlier) leftLift.projects).symm.trans
      ((baseArrow_comp p rfl leftLift.read rfl _ _).symm.trans (congrArg p.map first))
  have tail : B.thenDo earlier base.right = baseArrow p rfl rightLift.read b :=
    (congrArg (B.thenDo earlier) (right_base p incoming rightLift base leftLift)).symm.trans
      ((baseArrow_comp p rfl leftLift.read rightLift.read _ _).symm.trans
        (congrArg (baseArrow p rfl rightLift.read) last))
  exact leftLift.factor_unique rfl _ a (nameLeft p incoming rightLift base a b square).symm candidate
    (base.unique _ _ _ earlier left tail) first

end Cone

/-- Pull a Cartesian lift back along an arbitrary strict arrow by
    pulling back its base arrow and choosing the left Cartesian lift.
    The right base leg and every leading refiner are arbitrary. -/
def pullback : Pullback incoming rightLift.project where
  apex := leftLift.source
  left := leftLift.project
  right := right p incoming rightLift base leftLift
  square := (right_reads p incoming rightLift base leftLift).symm
  lift := through p incoming rightLift base leftLift
  lift_left := through_left p incoming rightLift base leftLift
  lift_right := through_right p incoming rightLift base leftLift
  unique := through_unique p incoming rightLift base leftLift

end NatCubical.Glue.Sections.SignatureCartesianLiftPullback
