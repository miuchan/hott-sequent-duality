import CubicalGlueComparisonKan
import CubicalGlueFibreBaseChange

namespace NatCubical.Glue.Sections.Data.GlueComparison

open BoundSides (CubeSub)

universe u v w z

variable {source : Presheaf.{w}} {target : Presheaf.{z}}
variable {sourceFace : Face source} {targetFace : Face target}
variable {first : Data.{w,u} source sourceFace} {next : Data.{z,v} target targetFace}
variable {change : Map source target} (compare : GlueComparison first next change)
variable (baseLift : compare.base.Lift) (partLift : compare.part.Lift)

private theorem projectedActive {d : Nat} (base : first.Base.At d)
    (active : sourceFace.holds (first.baseOver.apply base)) :
    targetFace.holds (next.baseOver.apply (compare.base.value.apply base)) :=
  (compare.base.over base).symm ▸ (compare.face _).mp active

section Chosen

variable {d : Nat} {base : first.Base.At d}
variable (point : FibrePoint (data := next) (compare.base.value.apply base))

def liftFibrePoint : FibrePoint (data := first) base := by
  let root := first.baseOver.apply base
  have sourceAt : next.partOver.apply point.piece = change.apply root :=
    point.pieceAt.trans (compare.base.over base)
  have pathAt : next.baseOver.apply point.path = change.apply (source.restrict root CubeSub.weaken) :=
    point.pathAt.trans
      ((congrArg (fun parameter => target.restrict parameter CubeSub.weaken) (compare.base.over base)).trans
        (change.natural root CubeSub.weaken))
  let chosen := partLift.lift root point.piece sourceAt
  let path := baseLift.lift (source.restrict root CubeSub.weaken) point.path pathAt
  refine ⟨chosen, path, baseLift.lift_parameter _ _ _, ?_, ?_⟩
  · apply baseLift.ext
    · exact (first.baseOver.natural path (CubeSub.close false)).symm.trans
        ((congrArg (fun parameter => source.restrict parameter (CubeSub.close false)) (baseLift.lift_parameter _ _ _)).trans
          (restrict_weaken_close source root false))
    · exact (compare.base.value.natural path (CubeSub.close false)).symm.trans
        ((congrArg (fun value => next.Base.restrict value (CubeSub.close false)) (baseLift.lift_value _ _ _)).trans point.lower)
  · apply baseLift.ext
    · exact (first.baseOver.natural path (CubeSub.close true)).symm.trans
        ((congrArg (fun parameter => source.restrict parameter (CubeSub.close true)) (baseLift.lift_parameter _ _ _)).trans
          ((restrict_weaken_close source root true).trans
            ((partLift.lift_parameter _ _ _).symm.trans (first.over chosen).symm)))
    · exact (compare.base.value.natural path (CubeSub.close true)).symm.trans
        ((congrArg (fun value => next.Base.restrict value (CubeSub.close true)) (baseLift.lift_value _ _ _)).trans
          (point.upper.trans ((congrArg next.forward.apply (partLift.lift_value _ _ _)).symm.trans
            (compare.forward chosen).symm)))

theorem liftFibrePoint_piece :
    compare.part.value.apply (compare.liftFibrePoint baseLift partLift point).piece = point.piece := by
  unfold liftFibrePoint
  exact partLift.lift_value _ _ _

theorem liftFibrePoint_path :
    compare.base.value.apply (compare.liftFibrePoint baseLift partLift point).path = point.path := by
  unfold liftFibrePoint
  exact baseLift.lift_value _ _ _

end Chosen

private theorem mapBoundary_pull {d e : Nat} {base : first.Base.At d} {extent : Extent d}
    (boundary : FibreBoundary (data := first) base extent) (sub : CubeSub d e) :
    HEq ((compare.mapFibreBoundary boundary).pull sub) (compare.mapFibreBoundary (boundary.pull sub)) := by
  apply FibreBoundary.heq_fields (compare.base.value.natural base sub) rfl
  · intros
    rfl
  · intros
    rfl

section Extension

variable {cof : Cofibrations} (extension : FibreExtension (data := next) (cof := cof))
variable {d : Nat} {base : first.Base.At d} {extent : Extent d}
variable (active : sourceFace.holds (first.baseOver.apply base))
variable (allowed : cof.allows extent)
variable (boundary : FibreBoundary (data := first) base extent)

abbrev projectedSelection :=
  extension.extend (compare.base.value.apply base) extent (compare.projectedActive base active) allowed
    (compare.mapFibreBoundary boundary)

private theorem selected_piece_natural {e : Nat} (sub : CubeSub d e)
    (after : sourceFace.holds (first.baseOver.apply (first.Base.restrict base sub))) :
    next.Part.restrict (compare.projectedSelection extension active allowed boundary).piece sub =
      (compare.projectedSelection extension after (cof.pull allowed sub) (boundary.pull sub)).piece := by
  have baseEq := compare.base.value.natural base sub
  have current := compare.projectedActive (first.Base.restrict base sub) after
  have moved : targetFace.holds (next.baseOver.apply (next.Base.restrict (compare.base.value.apply base) sub)) :=
    (congrArg next.baseOver.apply baseEq).symm ▸ current
  exact (extension.pieceNatural _ _ _ allowed _ sub moved).trans
    (extension.piece_congr baseEq rfl (compare.mapBoundary_pull boundary sub) moved current
      (cof.pull allowed sub) (cof.pull allowed sub))

private theorem selected_path_natural {e : Nat} (sub : CubeSub d e)
    (after : sourceFace.holds (first.baseOver.apply (first.Base.restrict base sub))) :
    next.Base.restrict (compare.projectedSelection extension active allowed boundary).path sub.lift =
      (compare.projectedSelection extension after (cof.pull allowed sub) (boundary.pull sub)).path := by
  have baseEq := compare.base.value.natural base sub
  have current := compare.projectedActive (first.Base.restrict base sub) after
  have moved : targetFace.holds (next.baseOver.apply (next.Base.restrict (compare.base.value.apply base) sub)) :=
    (congrArg next.baseOver.apply baseEq).symm ▸ current
  exact (extension.pathNatural _ _ _ allowed _ sub moved).trans
    (extension.path_congr baseEq rfl (compare.mapBoundary_pull boundary sub) moved current
      (cof.pull allowed sub) (cof.pull allowed sub))

end Extension

/-- Pull a chosen relative fibre extension back along an exact comparison
    of both component families. Both coordinates lift uniquely. -/
def liftExtension {cof : Cofibrations} (extension : FibreExtension (data := next) (cof := cof)) :
    FibreExtension (data := first) (cof := cof) where
  extend _ _ active allowed boundary :=
    compare.liftFibrePoint baseLift partLift (compare.projectedSelection extension active allowed boundary)
  pieceBoundary base extent active allowed boundary sub visible := by
    let point := compare.projectedSelection extension active allowed boundary
    let current := compare.liftFibrePoint baseLift partLift point
    apply partLift.ext
    · exact (first.partOver.natural current.piece sub).symm.trans
        ((congrArg (fun names => source.restrict names sub) current.pieceAt).trans (boundary.pieceAt sub visible).symm)
    · exact (compare.part.value.natural current.piece sub).symm.trans
        ((congrArg (fun member => next.Part.restrict member sub) (compare.liftFibrePoint_piece baseLift partLift point)).trans
          (extension.pieceBoundary _ _ _ allowed _ sub visible))
  pathBoundary base extent active allowed boundary sub visible := by
    let point := compare.projectedSelection extension active allowed boundary
    let current := compare.liftFibrePoint baseLift partLift point
    apply baseLift.ext
    · exact (first.baseOver.natural current.path sub.lift).symm.trans
        ((congrArg (fun names => source.restrict names sub.lift) current.pathAt).trans
          ((source.compose _ _ _).trans ((congrArg (source.restrict (first.baseOver.apply base)) (weaken_lift sub)).trans
            (boundary.pathAt sub visible).symm)))
    · exact (compare.base.value.natural current.path sub.lift).symm.trans
        ((congrArg (fun member => next.Base.restrict member sub.lift) (compare.liftFibrePoint_path baseLift partLift point)).trans
          (extension.pathBoundary _ _ _ allowed _ sub visible))
  pieceNatural base extent active allowed boundary sub after := by
    let point := compare.projectedSelection extension active allowed boundary
    let moved := compare.projectedSelection extension after (cof.pull allowed sub) (boundary.pull sub)
    let current := compare.liftFibrePoint baseLift partLift point
    let following := compare.liftFibrePoint baseLift partLift moved
    apply partLift.ext
    · exact (first.partOver.natural current.piece sub).symm.trans
        ((congrArg (fun name => source.restrict name sub) current.pieceAt).trans
          ((first.baseOver.natural base sub).trans following.pieceAt.symm))
    · exact (compare.part.value.natural current.piece sub).symm.trans
        ((congrArg (fun member => next.Part.restrict member sub) (compare.liftFibrePoint_piece baseLift partLift point)).trans
          ((compare.selected_piece_natural extension active allowed boundary sub after).trans
            (compare.liftFibrePoint_piece baseLift partLift moved).symm))
  pathNatural base extent active allowed boundary sub after := by
    let point := compare.projectedSelection extension active allowed boundary
    let moved := compare.projectedSelection extension after (cof.pull allowed sub) (boundary.pull sub)
    let current := compare.liftFibrePoint baseLift partLift point
    let following := compare.liftFibrePoint baseLift partLift moved
    apply baseLift.ext
    · exact (first.baseOver.natural current.path sub.lift).symm.trans
        ((congrArg (fun site => source.restrict site sub.lift) current.pathAt).trans
          ((restrict_weaken_lift source (first.baseOver.apply base) sub).trans
            ((congrArg (fun site => source.restrict site CubeSub.weaken) (first.baseOver.natural base sub)).trans
              following.pathAt.symm)))
    · exact (compare.base.value.natural current.path sub.lift).symm.trans
        ((congrArg (fun member => next.Base.restrict member sub.lift) (compare.liftFibrePoint_path baseLift partLift point)).trans
          ((compare.selected_path_natural extension active allowed boundary sub after).trans
            (compare.liftFibrePoint_path baseLift partLift moved).symm))

/-- Comparison sends a literal partial fibre value to the corresponding
    literal partial fibre value over the changed parameter. -/
def mapPartAt {d : Nat} {parameter : source.At d} (part : first.PartAt parameter) : next.PartAt (change.apply parameter) :=
  ⟨compare.part.value.apply part.val, (compare.part.over part.val).trans (congrArg change.apply part.property)⟩

theorem map_fromPart {d : Nat} {parameter : source.At d} (part : first.PartAt parameter) :
    compare.value (first.fromPart part) = next.fromPart (compare.mapPartAt part) := by
  apply Data.Value.ext_components (compare.forward part.val)
  intro e sub active
  exact (compare.part.value.natural part.val sub).symm


end NatCubical.Glue.Sections.Data.GlueComparison
