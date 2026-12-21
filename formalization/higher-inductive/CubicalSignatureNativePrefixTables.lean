import CubicalSignatureNativeArityMotionTables
import CubicalSignatureNativePrefixExpressions

namespace NatCubical.Glue.Sections.SignatureNativePrefixTables

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativeArityMotionTables (Tables parameter mapTables maps_equal mapTables_id mapTables_comp
  motionTables motion_endpoint motion_graph motion_parameter mapTables_evaluate motion_evaluate)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths applyPaths constant)

universe u x y

noncomputable section

variable {B K Q : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : RoofLocalization.Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  (q : Map Q K) {S : Shape P} (coordinate : Morphism S (external P Q))

private theorem coordinate_change {X Y : C.Obj} (f : C.Hom X Y) :
    (S.change f).thenMap (coordinate.map Y) = coordinate.map X :=
  (coordinate.natural f).symm

private theorem coordinate_change_comp {X Y Z : C.Obj} (first : C.Hom X Y) (next : C.Hom Y Z) :
    ((S.change first).thenMap (S.change next)).thenMap (coordinate.map Z) = coordinate.map X :=
  (congrArg (fun move => (S.change first).thenMap move) (coordinate_change coordinate next)).trans
    (coordinate_change coordinate first)

private theorem coordinate_motion {X Y : C.Obj} (f : C.Hom X Y) :
    (S.motion f).thenMap (applyPaths (coordinate.map Y)) =
      (coordinate.map (P f).apex).thenMap (constant Q) :=
  (coordinate.preserves f).symm

/-- Generalized sections above the fixed external map form a path-evaluated
    arity, with its old parameter and each prescribed external slot retained. -/
def tabulate : Shape P where
  space X := Tables q (coordinate.map X)
  change f := mapTables q (S.change f) (coordinate_change coordinate f)
  change_id X :=
    (maps_equal q (S.change_id X)).trans (mapTables_id q)
  change_comp first next :=
    (maps_equal q (S.change_comp first next)).trans
      (mapTables_comp q (S.change first) (coordinate_change coordinate first)
        (S.change next) (coordinate_change coordinate next)
        (coordinate_change_comp coordinate first next))
  motion f := motionTables q (S.motion f) (coordinate_motion coordinate f)
  motion_lower f :=
    (motion_endpoint q _ (coordinate_change_comp coordinate (P f).left f) _ _ false (S.motion_lower f)).trans
      (mapTables_comp q _ (coordinate_change coordinate (P f).left) _
        (coordinate_change coordinate f) (coordinate_change_comp coordinate (P f).left f))
  motion_upper f := motion_endpoint q _ _ _ _ true (S.motion_upper f)
  motion_graph f := motion_graph q _ _ _ _ _ _ (S.motion_graph f)

/-- Reading the actual parameter commutes with the whole motion. -/
def tabulateParameter : Morphism (tabulate q coordinate) (external P K) where
  map X := parameter (a := coordinate.map X) q
  natural _ := rfl
  preserves f := (motion_parameter q (S.motion f) (coordinate_motion coordinate f)).symm

section Evaluate

variable {T : Shape P}
  (table : Morphism T (tabulate q coordinate))
  (slot : Morphism T (external P Q))
  (fits : ∀ X, (slot.map X).thenMap q = (table.map X).thenMap (parameter q))

include fits in
private theorem slot_named {X : C.Obj} {d : Nat} (point : (T.space X).At d) :
    q.apply ((slot.map X).apply point) = ((table.map X).apply point).1 :=
  congrArg (fun move => move.apply point) (fits X)

private def readSlotMap (X : C.Obj) : Map (T.space X) (S.space X) where
  apply point := DependentProduct.evaluate ((table.map X).apply point) ((slot.map X).apply point)
    (slot_named q coordinate table slot fits point)
  natural point sub := by
    let value := (table.map X).apply point
    let namedSlot := (slot.map X).apply point
    let namedAt := slot_named q coordinate table slot fits point
    have after : q.apply (Q.restrict namedSlot sub) = ((Tables q (coordinate.map X)).restrict value sub).1 :=
      ((q.natural namedSlot sub).symm.trans (congrArg (fun k => K.restrict k sub) namedAt))
    exact (DependentProduct.evaluate_natural value namedSlot namedAt sub after).trans
      (DependentProduct.evaluate_eq ((table.map X).natural point sub) ((slot.map X).natural point sub)
        after (slot_named q coordinate table slot fits (T.space X |>.restrict point sub)))

/-- A compatible slot expression reads the actual value named by the table,
    with no loss of its whole motion. -/
def readSlot : Morphism T S where
  map := readSlotMap q coordinate table slot fits
  natural {X Y} f := by
    apply Map.equal_of_apply_eq
    intro d point
    let value := (table.map X).apply point
    let namedSlot := (slot.map X).apply point
    let namedAt := slot_named q coordinate table slot fits point
    let after := (T.change f).apply point
    exact (mapTables_evaluate q (S.change f) (coordinate_change coordinate f) value namedSlot namedAt).symm.trans
      (DependentProduct.evaluate_eq (congrArg (fun move => move.apply point) (table.natural f))
        (congrArg (fun move => move.apply point) (slot.natural f)) namedAt
        (slot_named q coordinate table slot fits after))
  preserves {_X Y} f := by
    apply Map.equal_of_apply_eq
    intro d point
    let value := (table.map (P f).apex).apply point
    let namedSlot := (slot.map (P f).apex).apply point
    let namedAt := slot_named q coordinate table slot fits point
    let after := (T.motion f).apply point
    exact (motion_evaluate q (S.motion f) (coordinate_motion coordinate f) value namedSlot namedAt).symm.trans
      (DependentProduct.evaluate_eq (congrArg (fun move => move.apply point) (table.preserves f))
        (congrArg (fun move => move.apply point) (slot.preserves f)) _
        (slot_named q coordinate table slot fits after))

theorem readSlot_coordinate (X : C.Obj) :
    ((readSlot q coordinate table slot fits).map X).thenMap (coordinate.map X) = slot.map X :=
  Map.equal_of_apply_eq fun point =>
    DependentProduct.evaluate_at ((table.map X).apply point) ((slot.map X).apply point)
      (slot_named q coordinate table slot fits point)

end Evaluate

end
end NatCubical.Glue.Sections.SignatureNativePrefixTables
