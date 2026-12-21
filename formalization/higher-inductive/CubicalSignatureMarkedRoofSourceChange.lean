import CubicalSignatureOperationalHypercovers
import CubicalSignatureAdaptiveRoofRowImage

namespace NatCubical.Glue.Sections.SignatureMarkedRoofSourceChange

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle HypercoverSystem Pullback)
open RoofLocalization (Functor Transformation)
open RoofNerves

universe u v

variable {C : SortCategory.{u,v}} (marked : ∀ {X Y}, C.Hom X Y → Prop)
  (covers : HypercoverSystem (D := C) marked) {A B : C.Obj}
  (arrow : C.Hom A B) (covered : marked arrow) (target : C.Obj)

private abbrev From := Cocycle.category marked A target
private abbrev Into := Cocycle.category marked B target

/-- Change the source by composing the old left leg with the specified
    mark. The apex, right leg and actual refinement are retained. -/
def push : Functor (From marked target (A := A)) (Into marked target (B := B)) where
  obj roof := ⟨roof.apex, C.thenDo roof.left arrow, roof.right, covers.composition roof.cover covered⟩
  map move := ⟨move.value, (C.assoc _ _ _).symm.trans
    (congrArg (fun f => C.thenDo f arrow) move.left), move.right⟩
  map_id _ := Cocycle.Refinement.ext marked rfl
  map_comp _ _ := Cocycle.Refinement.ext marked rfl

variable {target}

/-- Pull back the marked left leg of the roof along the new source map.
    The new left mark is supplied by the original hypercover system. -/
def square (roof : Cocycle marked B target) := covers.baseChange arrow roof.left roof.cover

private abbrev pullback (roof : Cocycle marked B target) := (square marked covers arrow roof).val

private def pullRoof (roof : Cocycle marked B target) : Cocycle marked A target :=
  let p := pullback marked covers arrow roof
  ⟨p.apex, p.left, C.thenDo p.right roof.right, (square marked covers arrow roof).property⟩

private theorem pullback_ext {X Y Z R : C.Obj} {f : C.Hom X Z} {g : C.Hom Y Z} (p : Pullback f g)
    {first next : C.Hom R p.apex} (left : C.thenDo first p.left = C.thenDo next p.left)
    (right : C.thenDo first p.right = C.thenDo next p.right) : first = next := by
  have agrees := (C.assoc first p.left f).trans
    ((congrArg (C.thenDo first) p.square).trans (C.assoc first p.right g).symm)
  exact (p.unique _ _ agrees first rfl rfl).trans (p.unique _ _ agrees next left.symm right.symm).symm

variable {first next : Cocycle marked B target} (move : Cocycle.Refinement marked first next)

private theorem across : C.thenDo (pullback marked covers arrow first).left arrow =
    C.thenDo (C.thenDo (pullback marked covers arrow first).right move.value) next.left :=
  (pullback marked covers arrow first).square.trans
    ((congrArg (C.thenDo (pullback marked covers arrow first).right) move.left).symm.trans (C.assoc _ _ _).symm)

private def pullMap : Cocycle.Refinement marked (pullRoof marked covers arrow first) (pullRoof marked covers arrow next) :=
  let toFirst := pullback marked covers arrow first
  let toNext := pullback marked covers arrow next
  let value := toNext.lift toFirst.left (C.thenDo toFirst.right move.value) (across marked covers arrow move)
  ⟨value, toNext.lift_left _ _ _,
    (C.assoc _ _ _).symm.trans ((congrArg (fun f => C.thenDo f next.right) (toNext.lift_right _ _ _)).trans
      ((C.assoc _ _ _).trans (congrArg (C.thenDo toFirst.right) move.right)))⟩

private theorem pullMap_left : C.thenDo (pullMap marked covers arrow move).value (pullback marked covers arrow next).left =
    (pullback marked covers arrow first).left :=
  (pullMap marked covers arrow move).left

private theorem pullMap_right : C.thenDo (pullMap marked covers arrow move).value (pullback marked covers arrow next).right =
    C.thenDo (pullback marked covers arrow first).right move.value :=
  (pullback marked covers arrow next).lift_right _ _ _

variable (target)

def pull : Functor (Into marked target (B := B)) (From marked target (A := A)) where
  obj := pullRoof marked covers arrow
  map := pullMap marked covers arrow
  map_id roof := by
    apply Cocycle.Refinement.ext marked
    apply pullback_ext (pullback marked covers arrow roof)
    · exact (pullMap_left marked covers arrow _).trans (C.id_then _).symm
    · exact (pullMap_right marked covers arrow _).trans ((C.then_id _).trans (C.id_then _).symm)
  map_comp first next := by
    apply Cocycle.Refinement.ext marked
    apply pullback_ext (pullback marked covers arrow _)
    · exact (pullMap_left marked covers arrow _).trans
        (((C.assoc _ _ _).trans ((congrArg (C.thenDo _) (pullMap_left marked covers arrow next)).trans
          (pullMap_left marked covers arrow first))).symm)
    · exact (pullMap_right marked covers arrow _).trans
        (((C.assoc _ _ _).trans ((congrArg (C.thenDo _) (pullMap_right marked covers arrow next)).trans
          ((C.assoc _ _ _).symm.trans
            ((congrArg (fun f => C.thenDo f next.value) (pullMap_right marked covers arrow first)).trans
              (C.assoc _ _ _))))).symm)

/-- The second projection refines a pulled and pushed roof back to its
    original apex. -/
def counit : Transformation ((pull marked covers arrow target).comp (push marked covers arrow covered target))
    (Nerve.identity (Into marked target (B := B))) where
  component roof := ⟨(pullback marked covers arrow roof).right, (pullback marked covers arrow roof).square.symm, rfl⟩
  natural f := Cocycle.Refinement.ext marked (pullMap_right marked covers arrow f)

private def graph (roof : Cocycle marked A target) : Cocycle.Refinement marked roof
    (pullRoof marked covers arrow ((push marked covers arrow covered target).obj roof)) :=
  let p := pullback marked covers arrow ((push marked covers arrow covered target).obj roof)
  let agreement : C.thenDo roof.left arrow = C.thenDo (C.id roof.apex) (C.thenDo roof.left arrow) := (C.id_then _).symm
  let value := p.lift roof.left (C.id roof.apex) agreement
  ⟨value, p.lift_left _ _ _, (C.assoc _ _ _).symm.trans
    ((congrArg (fun f => C.thenDo f roof.right) (p.lift_right _ _ _)).trans (C.id_then _))⟩

private theorem graph_right (roof : Cocycle marked A target) :
    C.thenDo (graph marked covers arrow covered target roof).value
      (pullback marked covers arrow ((push marked covers arrow covered target).obj roof)).right = C.id roof.apex :=
  (pullback marked covers arrow ((push marked covers arrow covered target).obj roof)).lift_right _ _ _

/-- The graph into the pullback retains the exact earlier left leg and
    the full old right leg. Naturality compares every original refinement. -/
def unit : Transformation (Nerve.identity (From marked target (A := A)))
    ((push marked covers arrow covered target).comp (pull marked covers arrow target)) where
  component := graph marked covers arrow covered target
  natural {first next} move := by
    let pushed := (push marked covers arrow covered target).map move
    apply Cocycle.Refinement.ext marked
    apply pullback_ext (pullback marked covers arrow ((push marked covers arrow covered target).obj next))
    · exact ((C.assoc _ _ _).trans ((congrArg (C.thenDo _) (graph marked covers arrow covered target next).left).trans move.left)).trans
        (((C.assoc _ _ _).trans ((congrArg (C.thenDo _) (pullMap_left marked covers arrow _)).trans
          (graph marked covers arrow covered target _).left)).symm)
    · exact ((C.assoc _ _ _).trans ((congrArg (C.thenDo _) (graph_right marked covers arrow covered target next)).trans
        (C.then_id _))).trans
        (((C.assoc _ _ _).trans ((congrArg (C.thenDo _) (pullMap_right marked covers arrow pushed)).trans
          ((C.assoc _ _ _).symm.trans ((congrArg (fun f => C.thenDo f pushed.value) (graph_right marked covers arrow covered target first)).trans
            (C.id_then _))))).symm)

end NatCubical.Glue.Sections.SignatureMarkedRoofSourceChange
