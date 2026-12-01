import CubicalRussellUaOperationHomotopy
import CubicalRelativeEquivalenceReindex
import CubicalRussellMovingExtension

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub)

universe u

namespace RelativeMapHomotopy

variable {context : Presheaf.{0}} {source target : Fibrant.{0,u} context}
variable (hom : RelativeMapHomotopy source.family.projection target.family.projection)

private abbrev drop := intervalDrop context
private abbrev sourceMap := source.family.toPullback (intervalDrop context)
private abbrev targetMap := target.family.toPullback (intervalDrop context)
private abbrev targetLift := target.family.toPullbackLift (intervalDrop context)

private def rawForwardAt {e : Nat} (member : (source.reindex (intervalDrop context)).family.total.At e) :
    hom.intervalData.Base.At e :=
  (hom.intervalHomotopy.atEnd true).value.apply ((sourceMap (source := source)).value.apply member)

private theorem rawForwardAt_over {e : Nat} (member : (source.reindex (intervalDrop context)).family.total.At e) :
    hom.intervalData.baseOver.apply (hom.rawForwardAt member) = member.1 :=
  (hom.intervalHomotopy.atEnd true).over ((sourceMap (source := source)).value.apply member)

private def displayedForwardAt {e : Nat} (member : (source.reindex (intervalDrop context)).family.total.At e) :
    (target.reindex (intervalDrop context)).family.total.At e :=
  (targetLift (target := target)).lift member.1 (hom.rawForwardAt member) (hom.rawForwardAt_over member)

private theorem displayedForwardAt_value {e : Nat} (member : (source.reindex (intervalDrop context)).family.total.At e) :
    (targetMap (target := target)).value.apply (hom.displayedForwardAt member) = hom.rawForwardAt member :=
  (targetLift (target := target)).lift_value member.1 _ (hom.rawForwardAt_over member)

def displayedIntervalForward : FamilyMap (source.reindex (intervalDrop context)).family.projection
    (target.reindex (intervalDrop context)).family.projection (Map.identityMap (intervalBase context)) where
  value := {
    apply := hom.displayedForwardAt
    natural := by
      intro e f member sub
      let lift := (targetLift (target := target))
      let moved := (source.reindex (intervalDrop context)).family.total.restrict member sub
      apply lift.ext
      · exact ((target.reindex (intervalDrop context)).family.projection.natural (hom.displayedForwardAt member) sub).symm.trans
          ((congrArg (fun parameter => (intervalBase context).restrict parameter sub)
            (lift.lift_parameter member.1 _ (hom.rawForwardAt_over member))).trans
              (lift.lift_parameter moved.1 _ (hom.rawForwardAt_over moved)).symm)
      · exact ((targetMap (target := target)).value.natural (hom.displayedForwardAt member) sub).symm.trans
          ((congrArg (fun value => hom.intervalData.Base.restrict value sub) (hom.displayedForwardAt_value member)).trans
            (((hom.intervalHomotopy.atEnd true).value.natural
              ((sourceMap (source := source)).value.apply member) sub).trans
              ((congrArg (hom.intervalHomotopy.atEnd true).value.apply
                ((sourceMap (source := source)).value.natural member sub)).trans
                (hom.displayedForwardAt_value moved).symm)))
  }
  over member := (targetLift (target := target)).lift_parameter member.1 _ (hom.rawForwardAt_over member)

def displayedIntervalComparison :
    Data.GlueComparison (Data.fullFibreData hom.displayedIntervalForward) hom.intervalData (Map.identityMap (intervalBase context)) where
  face _ := Iff.rfl
  base := targetMap
  part := sourceMap
  forward := hom.displayedForwardAt_value

/-- The moving equivalence operation on the actual displayed families
    over the parameter interval. -/
def displayedInterval
    (extension : Data.FibreExtension (data := hom.intervalData) (cof := Cofibrations.original)) :
    RelativeEquivalence (source.reindex (intervalDrop context)) (target.reindex (intervalDrop context)) where
  forward := hom.displayedIntervalForward
  fibreExtension := hom.displayedIntervalComparison.liftExtension
    (targetLift (target := target)) (source.family.toPullbackLift (intervalDrop context)) extension

theorem displayedInterval_preserves
    (extension : Data.FibreExtension (data := hom.intervalData) (cof := Cofibrations.original)) :
    hom.displayedIntervalComparison.PreservesFibreExtension (hom.displayedInterval extension).fibreExtension extension :=
  hom.displayedIntervalComparison.liftExtension_preserves
    (targetLift (target := target)) (source.family.toPullbackLift (intervalDrop context)) extension

end RelativeMapHomotopy

namespace Russell

open BoundSides (Dimension)

def newestTime (d : Nat) : Map (representable (d+1)) (representable 1) :=
  cubeMap (fun _ => .literal 0 true)

def intervalRectangle (d : Nat) : Map (representable (d+1)) (RelativeMapHomotopy.intervalBase (representable d)) where
  apply name := ((uaExterior d).apply name, (newestTime d).apply name)
  natural name sub := Prod.ext ((uaExterior d).natural name sub) ((newestTime d).natural name sub)

private def insertDimension {d e : Nat} (name : CubeSub d e) (time : CubeSub 1 e) : CubeSub (d+1) e :=
  Fin.cases (time 0) name

private theorem insertDimension_equiv {d e : Nat} {left right : CubeSub d e} {time other : CubeSub 1 e}
    (names : CubeEquivalent left right) (position : CubeEquivalent time other) :
    CubeEquivalent (insertDimension left time) (insertDimension right other) :=
  fun index => Fin.cases (position 0) names index

def intervalRectangleInv (d : Nat) : Map (RelativeMapHomotopy.intervalBase (representable d)) (representable (d+1)) where
  apply {e} point := Quot.lift (fun name : CubeSub d e =>
    Quot.lift (fun time : CubeSub 1 e => Quot.mk _ (insertDimension name time))
      (fun first next same => Quot.sound (insertDimension_equiv (fun _ _ => rfl) same)) point.2)
    (fun first next same => by
      induction point.2 using Quot.ind with
      | mk time => exact Quot.sound (insertDimension_equiv same (fun _ _ => rfl))) point.1
  natural point sub := by
    rcases point with ⟨name, time⟩
    induction name using Quot.ind with
    | mk outer =>
      induction time using Quot.ind with
      | mk inner =>
        apply congrArg (Quot.mk _)
        funext index
        exact Fin.cases rfl (fun coordinate => rfl) index

theorem intervalRectangle_left {d e : Nat} (name : (representable (d+1)).At e) :
    (intervalRectangleInv d).apply ((intervalRectangle d).apply name) = name := by
  induction name using Quot.ind with
  | mk sub =>
    apply congrArg (Quot.mk _)
    funext index
    exact Fin.cases rfl (fun coordinate => rfl) index

theorem intervalRectangle_right {d e : Nat}
    (point : (RelativeMapHomotopy.intervalBase (representable d)).At e) :
    (intervalRectangle d).apply ((intervalRectangleInv d).apply point) = point := by
  rcases point with ⟨name, time⟩
  induction name using Quot.ind with
  | mk outer =>
    induction time using Quot.ind with
    | mk inner =>
      apply Prod.ext
      · rfl
      · apply congrArg (Quot.mk _)
        funext coordinate
        exact Fin.cases rfl (fun empty => Fin.elim0 empty) coordinate

theorem intervalRectangle_drop (d : Nat) :
    (intervalRectangle d).thenMap (RelativeMapHomotopy.intervalDrop (representable d)) = uaExterior d :=
  Map.equal_of_apply_eq (fun _ => rfl)

theorem intervalRectangle_end (d : Nat) (side : Bool) :
    (cubeMap (CubeSub.close side)).thenMap (intervalRectangle d) = RelativeMapHomotopy.intervalEnd (representable d) side := by
  apply Map.equal_of_apply_eq
  intro e name
  induction name using Quot.ind with
  | mk sub =>
    apply Prod.ext
    · exact congrArg (Quot.mk _) (exteriorMap_close side sub)
    · apply congrArg (Quot.mk _)
      funext coordinate
      refine Fin.cases ?_ (fun impossible => Fin.elim0 impossible) coordinate
      cases side <;> rfl

namespace UATransport

variable {d : Nat} (A B : RussellCode.{u} d)
variable (forward : FamilyMap A.family.projection B.family.projection (Map.identityMap (representable d)))
variable (equivalence : Data.FibreExtension (data := Data.fullFibreData forward) (cof := Cofibrations.original))

/-- The operation homotopy as an actual relative equivalence between
    the two displayed types over the larger representable cube. -/
noncomputable def rectangleOperationHomotopy :=
  ((relativeTransportHomotopy A B forward equivalence).displayedInterval
    (operationHomotopy A B forward equivalence)).reindex (intervalRectangle d)

theorem rectangle_source (type : RussellCode.{u} d) :
    (type.reindex (RelativeMapHomotopy.intervalDrop (representable d))).reindex (intervalRectangle d) =
    type.reindex (uaExterior d) :=
  (type.reindex_compose _ _).trans (congrArg type.reindex (intervalRectangle_drop d))

end UATransport
end Russell
end NatCubical.Glue.Sections
