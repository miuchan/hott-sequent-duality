import CubicalSignatureNativeTorusBoundaryMotions

namespace NatCubical.Glue.Sections.SignatureNativeTorusCells

open BoundSides (CubeSub)
open SquareAxes (dropBoth closeJ swapFresh dropBoth_swap closeJ_lift swap_close swap_close_lift swap_lift_lift)

universe u v

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context} {d e : Nat}

namespace Boundary

variable {parameter : context.At d}

/-- The literal edge names determine the exact four-wall boundary. -/
theorem ext {first next : Boundary over parameter}
    (k : ∀ side, first.k side = next.k side) (j : ∀ side, first.j side = next.j side) : first = next := by
  have bothK := funext k
  have bothJ := funext j
  cases first
  cases next
  cases bothK
  cases bothJ
  rfl

theorem heq_ext {other : context.At d} {first : Boundary over parameter} {next : Boundary over other}
    (base : parameter = other) (k : ∀ side, first.k side = next.k side) (j : ∀ side, first.j side = next.j side) :
    HEq first next := by
  cases base
  exact heq_of_eq (ext k j)

/-- Pull all four named edges along the actual exterior substitution. -/
def pull (boundary : Boundary over parameter) (sub : CubeSub d e) : Boundary over (context.restrict parameter sub) where
  k side := family.restrict (boundary.k side) sub.lift
  j side := family.restrict (boundary.j side) sub.lift
  kAt side := ((over.natural (boundary.k side) sub.lift).symm.trans
    (congrArg (fun value => context.restrict value sub.lift) (boundary.kAt side))).trans
      (restrict_weaken_lift context parameter sub)
  jAt side := ((over.natural (boundary.j side) sub.lift).symm.trans
    (congrArg (fun value => context.restrict value sub.lift) (boundary.jAt side))).trans
      (restrict_weaken_lift context parameter sub)
  corner kSide jSide := (Box.end_restrict (boundary.k kSide) sub jSide).symm.trans
    ((congrArg (fun value => family.restrict value sub) (boundary.corner kSide jSide)).trans
      (Box.end_restrict (boundary.j jSide) sub kSide))

end Boundary

namespace BoundaryMotion

variable {parameter : context.At d} {before after : Boundary over parameter} (motion : BoundaryMotion before after)

private theorem atTime_base {wall : family.At ((d+1)+1)}
    (named : over.apply wall = context.restrict parameter (dropBoth d)) :
    over.apply (family.restrict wall (swapFresh d)) = context.restrict (context.restrict parameter CubeSub.weaken) CubeSub.weaken :=
  (over.natural wall (swapFresh d)).symm.trans
    ((congrArg (fun point => context.restrict point (swapFresh d)) named).trans
      ((context.compose parameter (dropBoth d) (swapFresh d)).trans
        ((congrArg (context.restrict parameter) (dropBoth_swap d)).trans
          (context.compose parameter CubeSub.weaken CubeSub.weaken).symm)))

/-- Exchange the inner edge and motion time. The original time is now
    an exterior parameter of a whole four-edge boundary. -/
def atTime : Boundary over (context.restrict parameter CubeSub.weaken) where
  k side := family.restrict (motion.k side) (swapFresh d)
  j side := family.restrict (motion.j side) (swapFresh d)
  kAt side := atTime_base (motion.kAt side)
  jAt side := atTime_base (motion.jAt side)
  corner kSide jSide :=
    ((family.compose (motion.k kSide) (swapFresh d) (CubeSub.close jSide)).trans
      (congrArg (family.restrict (motion.k kSide)) (swap_close d jSide))).trans
      ((motion.corner kSide jSide).trans
        ((family.compose (motion.j jSide) (swapFresh d) (CubeSub.close kSide)).trans
          (congrArg (family.restrict (motion.j jSide)) (swap_close d kSide))).symm)

theorem atTime_k_end (edge time : Bool) : (motion.atTime.pull (CubeSub.close time)).k edge =
    (if time then after else before).k edge :=
  ((family.compose (motion.k edge) (swapFresh d) (CubeSub.close time).lift).trans
    (congrArg (family.restrict (motion.k edge)) (swap_close_lift d time))).trans (motion.kEnd edge time)

theorem atTime_j_end (edge time : Bool) : (motion.atTime.pull (CubeSub.close time)).j edge =
    (if time then after else before).j edge :=
  ((family.compose (motion.j edge) (swapFresh d) (CubeSub.close time).lift).trans
    (congrArg (family.restrict (motion.j edge)) (swap_close_lift d time))).trans (motion.jEnd edge time)

/-- Both signed reads return the original literal boundary, over the
    corresponding exact name of the degenerate exterior parameter. -/
theorem atTime_end (time : Bool) : HEq (motion.atTime.pull (CubeSub.close time))
    (if time then after else before) :=
  Boundary.heq_ext (restrict_weaken_close context parameter time)
    (fun edge => motion.atTime_k_end edge time) (fun edge => motion.atTime_j_end edge time)

/-- Substitute the older exterior variables in an actual boundary
    motion, leaving both the edge and time coordinates in place. -/
def pull (sub : CubeSub d e) : BoundaryMotion (before.pull sub) (after.pull sub) where
  k side := family.restrict (motion.k side) sub.lift.lift
  j side := family.restrict (motion.j side) sub.lift.lift
  kAt side := ((over.natural (motion.k side) sub.lift.lift).symm.trans
    (congrArg (fun value => context.restrict value sub.lift.lift) (motion.kAt side))).trans
      (SquareAxes.restrict_dropBoth_liftLift context parameter sub)
  jAt side := ((over.natural (motion.j side) sub.lift.lift).symm.trans
    (congrArg (fun value => context.restrict value sub.lift.lift) (motion.jAt side))).trans
      (SquareAxes.restrict_dropBoth_liftLift context parameter sub)
  kEnd edge time := by
    refine (Box.end_restrict (motion.k edge) sub.lift time).symm.trans ?_
    cases time <;> exact congrArg (fun value => family.restrict value sub.lift) (motion.kEnd edge _)
  jEnd edge time := by
    refine (Box.end_restrict (motion.j edge) sub.lift time).symm.trans ?_
    cases time <;> exact congrArg (fun value => family.restrict value sub.lift) (motion.jEnd edge _)
  corner kSide jSide := by
    have commute (wall : family.At ((d+1)+1)) (sign : Bool) :
        family.restrict (family.restrict wall sub.lift.lift) (closeJ e sign) =
          family.restrict (family.restrict wall (closeJ d sign)) sub.lift := by
      rw [family.compose, family.compose, closeJ_lift sub sign]
    exact (commute (motion.k kSide) jSide).trans
      ((congrArg (fun value => family.restrict value sub.lift) (motion.corner kSide jSide)).trans
        (commute (motion.j jSide) kSide).symm)

theorem atTime_k_pull (sub : CubeSub d e) (edge : Bool) :
    (motion.atTime.pull sub.lift).k edge = ((motion.pull sub).atTime).k edge :=
  (family.compose (motion.k edge) (swapFresh d) sub.lift.lift).trans
    ((congrArg (family.restrict (motion.k edge)) (swap_lift_lift sub)).trans
      (family.compose (motion.k edge) sub.lift.lift (swapFresh e)).symm)

theorem atTime_j_pull (sub : CubeSub d e) (edge : Bool) :
    (motion.atTime.pull sub.lift).j edge = ((motion.pull sub).atTime).j edge :=
  (family.compose (motion.j edge) (swapFresh d) sub.lift.lift).trans
    ((congrArg (family.restrict (motion.j edge)) (swap_lift_lift sub)).trans
      (family.compose (motion.j edge) sub.lift.lift (swapFresh e)).symm)

/-- Reinterpreting time commutes with the actual exterior substitution.
    At the level of complete square fillers this substitution lifts three times. -/
theorem atTime_pull (sub : CubeSub d e) : HEq (motion.atTime.pull sub.lift) (motion.pull sub).atTime :=
  Boundary.heq_ext (restrict_weaken_lift context parameter sub)
    (fun edge => motion.atTime_k_pull sub edge) (fun edge => motion.atTime_j_pull sub edge)


section Selected

variable {loops : Loops over parameter} (first : CompositeFiller loops) (next : CompositeFiller loops.swap)

/-- The original chosen collapse boundary with time as an exterior
    variable is natural on the entire pair of selected horns. -/
theorem collapse_atTime_pull (sub : CubeSub d e) :
    HEq ((collapse first next).atTime.pull sub.lift) ((collapse (first.reindex sub) (next.reindex sub)).atTime) :=
  Boundary.heq_ext (restrict_weaken_lift context parameter sub)
    (fun edge => ((collapse first next).atTime_k_pull sub edge).trans
      (congrArg (fun wall => family.restrict wall (swapFresh e)) (collapse_k_reindex first next sub edge)))
    (fun edge => ((collapse first next).atTime_j_pull sub edge).trans
      (congrArg (fun wall => family.restrict wall (swapFresh e)) (collapse_j_reindex first next sub edge)))

/-- The original chosen rotation boundary with time as an exterior
    variable is natural on the same selected pair of horns. -/
theorem rotate_atTime_pull (sub : CubeSub d e) :
    HEq ((rotate first next).atTime.pull sub.lift) ((rotate (first.reindex sub) (next.reindex sub)).atTime) :=
  Boundary.heq_ext (restrict_weaken_lift context parameter sub)
    (fun edge => ((rotate first next).atTime_k_pull sub edge).trans
      (congrArg (fun wall => family.restrict wall (swapFresh e)) (rotate_k_reindex first next sub edge)))
    (fun edge => ((rotate first next).atTime_j_pull sub edge).trans
      (congrArg (fun wall => family.restrict wall (swapFresh e)) (rotate_j_reindex first next sub edge)))

end Selected

end BoundaryMotion
end NatCubical.Glue.Sections.SignatureNativeTorusCells
