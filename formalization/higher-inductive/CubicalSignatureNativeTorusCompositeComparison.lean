import CubicalSignatureNativeTorusRelation

namespace NatCubical.Glue.Sections.SignatureNativeTorusCells

open BoundSides (CubeSub)
open SquareAxes

universe u v

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context} {d : Nat}
  {parameter : context.At d} (kan : Kan Cofibrations.original over) {loops : Loops over parameter}

/-- The whole evaluation of a composite records the original method
    underneath and the whole argument on its right boundary. -/
structure CompositeFiller (loops : Loops over parameter) where
  value : family.At ((d+1)+1)
  atBase : over.apply value = context.restrict parameter (dropBoth d)
  method : family.restrict value (CubeSub.close false) = loops.first
  sides : ∀ j, family.restrict value (closeJ d j) =
    if j then loops.next else family.restrict loops.point CubeSub.weaken

namespace CompositeFiller

variable (selected : CompositeFiller loops)

abbrev result := family.restrict selected.value (CubeSub.close true)

private theorem namedAt : over.apply selected.value = context.restrict loops.box.line CubeSub.weaken.lift :=
  selected.atBase.trans (context.compose parameter CubeSub.weaken CubeSub.weaken.lift).symm

private theorem namedSide (j : Bool) : family.restrict selected.value (closeJ d j) = loops.box.walls j :=
  (selected.sides j).trans (loops.box_side j).symm

/-- Two readings of this whole original horn give a boundary-fixed
    homotopy of their results. No equality of their chosen fillers is needed. -/
def compareChosen : BasedSquare over parameter loops.point (loops.composite kan) selected.result where
  value := loops.box.compareFiller kan selected.value selected.namedAt selected.method selected.namedSide
  atBase := (loops.box.compareFiller_at kan _ _ _ _).trans (congrArg (fun site => context.restrict site (dropBoth d))
    (restrict_weaken_close context parameter true))
  lower := (loops.box.compareFiller_kZero kan _ _ _ _).trans (kan.cchmFilling.upper loops.box.box loops.box.allowed)
  upper := loops.box.compareFiller_kOne kan _ _ _ _
  side j := (loops.box.compareFiller_j kan _ _ _ _ j).trans (by
    rw [loops.box_side]
    cases j
    · exact congrArg (fun point => family.restrict point CubeSub.weaken) (restrict_weaken_close family loops.point true)
    · exact congrArg (fun point => family.restrict point CubeSub.weaken) (loops.nextEnd true))

end CompositeFiller

variable (first : CompositeFiller loops) (next : CompositeFiller loops.swap)

/-- Change from the canonical composite charts to two actual supplied
    evaluations, keeping the original base point and the same fixed edges. -/
def Cell.relationWith (cell : Cell loops) : BasedSquare over parameter loops.point first.result next.result :=
  BasedSquare.thenDo kan (first.compareChosen kan).reverse (BasedSquare.thenDo kan (cell.relation kan) (next.compareChosen kan))

def cellOfRelationWith (witness : BasedSquare over parameter loops.point first.result next.result) : Cell loops :=
  Relation.cell kan (BasedSquare.thenDo kan (first.compareChosen kan) (BasedSquare.thenDo kan witness (next.compareChosen kan).reverse))

include kan in
theorem cell_iff_relation_with :
    Nonempty (Cell loops) ↔ Nonempty (BasedSquare over parameter loops.point first.result next.result) :=
  ⟨fun ⟨cell⟩ => ⟨cell.relationWith kan first next⟩, fun ⟨witness⟩ => ⟨cellOfRelationWith kan first next witness⟩⟩

end NatCubical.Glue.Sections.SignatureNativeTorusCells
