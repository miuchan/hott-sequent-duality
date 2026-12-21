import CubicalRelativeTypes
import CubicalGlueFibreExtension

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub)

universe u w

def Face.full (context : Presheaf.{w}) : Face context :=
  ⟨fun _ => True, fun _ _ => True.intro⟩

namespace Data

variable {context : Presheaf.{w}} {source : Presheaf.{u}} {target : Presheaf.{u}}
variable {sourceOver : Map source context} {targetOver : Map target context}

/-- The ordinary fibre-extension datum of a relative map, with its
    partial type supported on the entire context. -/
def fullFibreData (forward : FamilyMap sourceOver targetOver (Map.identityMap context)) :
    Data.{w,u} context (Face.full context) where
  Base := target
  Part := source
  baseOver := targetOver
  partOver := sourceOver
  supported _ := True.intro
  forward := forward.value
  over := forward.over

abbrev identityFibreData (over : Map source context) :=
  fullFibreData (FamilyMap.identityFamily over)

namespace IdentityFibre

variable (over : Map source context)
variable {base : source.At d} {extent : Extent d}
variable (boundary : FibreBoundary (data := identityFibreData over) base extent)

def box : Box over d where
  parameter := context.restrict (over.apply base) CubeSub.weaken
  extent := extent
  cap := base
  side := boundary.path
  capAt := (restrict_weaken_close context _ false).symm
  sideAt sub active := by
    change over.apply (boundary.path.value sub active) = context.restrict
      (context.restrict (over.apply base) CubeSub.weaken) sub.lift
    rw [context.compose, weaken_lift]
    exact boundary.pathAt sub active
  lower sub active := boundary.lower sub active

theorem box_pull (sub : CubeSub d e) :
    (box over boundary).pull sub = box over (boundary.pull sub) := by
  apply Box.ext_components
  · change context.restrict (context.restrict (over.apply base) CubeSub.weaken) sub.lift =
      context.restrict (over.apply (source.restrict base sub)) CubeSub.weaken
    rw [restrict_weaken_lift, over.natural]
  · rfl
  · rfl
  · intros
    rfl

variable {cof : Cofibrations} {kan : Kan cof over} (filling : Filling kan)
variable (allowed : cof.allows extent)

def point : FibrePoint (data := identityFibreData over) base where
  piece := source.restrict (filling.fill (box over boundary) allowed) (CubeSub.close true)
  path := filling.fill (box over boundary) allowed
  pathAt := filling.atParameter _ _
  lower := filling.lower _ _
  upper := rfl

theorem point_path_natural (sub : CubeSub d e) :
    source.restrict (point over boundary filling allowed).path sub.lift =
      (point over (boundary.pull sub) filling (cof.pull allowed sub)).path :=
  (filling.natural (box over boundary) allowed sub).trans
    (filling.fill_equal (box_pull over boundary sub) _ _)

end IdentityFibre

/-- Extend the actual path of the identity fibre by relative Kan filling
    over the constant parameter, taking its far endpoint as the piece. -/
def identityFibreExtension {cof : Cofibrations} {kan : Kan cof sourceOver} (filling : Filling kan) :
    FibreExtension (data := identityFibreData sourceOver) (cof := cof) where
  extend _ _ _ allowed boundary := IdentityFibre.point sourceOver boundary filling allowed
  pieceBoundary _ _ _ allowed boundary sub visible := by
    change source.restrict (source.restrict (filling.fill (IdentityFibre.box sourceOver boundary) allowed)
      (CubeSub.close true)) sub = _
    exact (Box.end_restrict _ sub true).trans
      ((congrArg (fun path => source.restrict path (CubeSub.close true))
        (filling.onSide (IdentityFibre.box sourceOver boundary) allowed sub visible)).trans
          (boundary.upper sub visible))
  pathBoundary _ _ _ allowed boundary sub visible :=
    filling.onSide (IdentityFibre.box sourceOver boundary) allowed sub visible
  pieceNatural _ _ _ allowed boundary sub _ := by
    change source.restrict (source.restrict (filling.fill (IdentityFibre.box sourceOver boundary) allowed)
      (CubeSub.close true)) sub = _
    exact (Box.end_restrict _ sub true).trans
      (congrArg (fun path => source.restrict path (CubeSub.close true))
        (IdentityFibre.point_path_natural sourceOver boundary filling allowed sub))
  pathNatural _ _ _ allowed boundary sub _ :=
    IdentityFibre.point_path_natural sourceOver boundary filling allowed sub

end Data

end NatCubical.Glue.Sections
