import CubicalSignatureNativeTorusCheckedFillers
import CubicalSignatureNativeSquareBoundaryTime

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusBoundaryFamilies

open BoundSides (CubeSub)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeTorusCompositeSource (PrefixRead)
open SignatureNativeTorusCheckedFillers (data loop loopsAt filler swappedFiller filler_natural)
open SignatureNativeTorusCells (Loops CompositeFiller Boundary BoundaryMotion)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} (prefixRead : PrefixRead host scope)
variable {d e : Nat} (parameter : scope.total.At d)

abbrev original : Boundary (data prefixRead).over parameter :=
  BoundaryMotion.original (loopsAt prefixRead false parameter)

abbrev adjacent : Boundary (data prefixRead).over parameter :=
  BoundaryMotion.adjacent (filler prefixRead false parameter) (swappedFiller prefixRead parameter)

abbrev globular : Boundary (data prefixRead).over parameter :=
  BoundaryMotion.globular (filler prefixRead false parameter) (swappedFiller prefixRead parameter)

abbrev collapse : BoundaryMotion (original prefixRead parameter) (adjacent prefixRead parameter) :=
  BoundaryMotion.collapse (filler prefixRead false parameter) (swappedFiller prefixRead parameter)

abbrev rotate : BoundaryMotion (adjacent prefixRead parameter) (globular prefixRead parameter) :=
  BoundaryMotion.rotate (filler prefixRead false parameter) (swappedFiller prefixRead parameter)

variable (sub : CubeSub d e)

/-- Pulling the two stored loop proofs preserves the entire named
    lines, their shared parameter and their common point. -/
theorem loops_pull (side : Bool) :
    (loopsAt prefixRead side parameter).pull sub =
      loopsAt prefixRead side (scope.total.restrict parameter sub) :=
  Loops.ext ((data prefixRead).point.natural parameter sub)
    ((loop prefixRead side).natural parameter sub)
    ((loop prefixRead (!side)).natural parameter sub)

theorem result_pull (side : Bool) :
    (data prefixRead).total.restrict (filler prefixRead side parameter).result sub.lift =
      (filler prefixRead side (scope.total.restrict parameter sub)).result :=
  ((filler prefixRead side parameter).result_reindex sub).trans
    (congrArg (fun value => (data prefixRead).total.restrict value (CubeSub.close true))
      (filler_natural prefixRead side parameter sub))

theorem original_pull :
    HEq ((original prefixRead parameter).pull sub) (original prefixRead (scope.total.restrict parameter sub)) :=
  heq_of_eq (Boundary.ext (fun _ => (loop prefixRead false).natural parameter sub)
    (fun _ => (loop prefixRead true).natural parameter sub))

theorem adjacent_pull :
    HEq ((adjacent prefixRead parameter).pull sub) (adjacent prefixRead (scope.total.restrict parameter sub)) := by
  have stationary := (restrict_weaken_lift (data prefixRead).total ((data prefixRead).point.apply parameter) sub).trans
    (congrArg (fun point => (data prefixRead).total.restrict point CubeSub.weaken)
      ((data prefixRead).point.natural parameter sub))
  apply heq_of_eq
  refine Boundary.ext ?_ ?_
  · intro side
    cases side
    · exact result_pull prefixRead parameter sub false
    · exact stationary
  · intro side
    cases side
    · exact result_pull prefixRead parameter sub true
    · exact stationary

theorem globular_pull :
    HEq ((globular prefixRead parameter).pull sub) (globular prefixRead (scope.total.restrict parameter sub)) := by
  have stationary := (restrict_weaken_lift (data prefixRead).total ((data prefixRead).point.apply parameter) sub).trans
    (congrArg (fun point => (data prefixRead).total.restrict point CubeSub.weaken)
      ((data prefixRead).point.natural parameter sub))
  apply heq_of_eq
  refine Boundary.ext ?_ (fun _ => stationary)
  intro side
  cases side
  · exact result_pull prefixRead parameter sub false
  · exact result_pull prefixRead parameter sub true

/-- A read from the two selected horns depends only on the common loop
    triple and the two whole horn values. -/
private theorem congr_selected {atParameter : scope.total.At e} {old new : Loops (data prefixRead).over atParameter}
    {first : CompositeFiller old} {next : CompositeFiller old.swap}
    {newFirst : CompositeFiller new} {newNext : CompositeFiller new.swap}
    {Q : Sort v} (read : ∀ {loops : Loops (data prefixRead).over atParameter},
      CompositeFiller loops → CompositeFiller loops.swap → Q)
    (same : old = new) (left : first.value = newFirst.value) (right : next.value = newNext.value) :
    read first next = read newFirst newNext := by
  cases same
  cases CompositeFiller.ext left
  cases CompositeFiller.ext right
  rfl

theorem collapse_atTime_pull :
    HEq ((collapse prefixRead parameter).atTime.pull sub.lift)
      (collapse prefixRead (scope.total.restrict parameter sub)).atTime :=
  (BoundaryMotion.collapse_atTime_pull (filler prefixRead false parameter)
    (swappedFiller prefixRead parameter) sub).trans
    (heq_of_eq (congr_selected prefixRead (fun first next => (BoundaryMotion.collapse first next).atTime)
      (loops_pull prefixRead parameter sub false) (filler_natural prefixRead false parameter sub)
      (filler_natural prefixRead true parameter sub)))

theorem rotate_atTime_pull :
    HEq ((rotate prefixRead parameter).atTime.pull sub.lift)
      (rotate prefixRead (scope.total.restrict parameter sub)).atTime :=
  (BoundaryMotion.rotate_atTime_pull (filler prefixRead false parameter)
    (swappedFiller prefixRead parameter) sub).trans
    (heq_of_eq (congr_selected prefixRead (fun first next => (BoundaryMotion.rotate first next).atTime)
      (loops_pull prefixRead parameter sub false) (filler_natural prefixRead false parameter sub)
      (filler_natural prefixRead true parameter sub)))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusBoundaryFamilies
