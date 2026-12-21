import CubicalSignatureNativeTorusCompositeComparison

namespace NatCubical.Glue.Sections.SignatureNativeTorusCells

open BoundSides (CubeSub Dimension)
open SquareAxes

universe u v

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context} {d : Nat}

/-- The four named boundary edges, with their exact common exterior
    index and four corner equations. -/
structure Boundary (over : Map family context) (parameter : context.At d) where
  k : Bool → family.At (d+1)
  j : Bool → family.At (d+1)
  kAt : ∀ side, over.apply (k side) = context.restrict parameter CubeSub.weaken
  jAt : ∀ side, over.apply (j side) = context.restrict parameter CubeSub.weaken
  corner : ∀ kSide jSide,
    family.restrict (k kSide) (CubeSub.close jSide) = family.restrict (j jSide) (CubeSub.close kSide)

/-- Each boundary wall is a full cube with newest coordinate the
    homotopy time. Adjacent walls share the whole corner trajectory. -/
structure BoundaryMotion {parameter : context.At d} (before after : Boundary over parameter) where
  k : Bool → family.At ((d+1)+1)
  j : Bool → family.At ((d+1)+1)
  kAt : ∀ side, over.apply (k side) = context.restrict parameter (dropBoth d)
  jAt : ∀ side, over.apply (j side) = context.restrict parameter (dropBoth d)
  kEnd : ∀ edge time,
    family.restrict (k edge) (CubeSub.close time) = (if time then after else before).k edge
  jEnd : ∀ edge time,
    family.restrict (j edge) (CubeSub.close time) = (if time then after else before).j edge
  corner : ∀ kSide jSide,
    family.restrict (k kSide) (closeJ d jSide) = family.restrict (j jSide) (closeJ d kSide)

namespace CompositeFiller

variable {parameter : context.At d} {loops : Loops over parameter}

/-- The selected whole horn is determined by its square value. -/
theorem ext {first next : CompositeFiller loops} (same : first.value = next.value) : first = next := by
  cases first
  cases next
  cases same
  rfl

/-- Pull the supplied whole horn, preserving its exact method and the
    two signed walls of the actual selected loop argument. -/
def reindex (fill : CompositeFiller loops) {e : Nat} (sub : CubeSub d e) : CompositeFiller (loops.pull sub) where
  value := family.restrict fill.value sub.lift.lift
  atBase := ((over.natural fill.value sub.lift.lift).symm.trans
    (congrArg (fun p => context.restrict p sub.lift.lift) fill.atBase)).trans
      (restrict_dropBoth_liftLift context parameter sub)
  method := (Box.end_restrict fill.value sub.lift false).symm.trans
    (congrArg (fun p => family.restrict p sub.lift) fill.method)
  sides side := by
    rw [family.compose, ← closeJ_lift, ← family.compose, fill.sides side]
    cases side
    · exact restrict_weaken_lift family loops.point sub
    · rfl

theorem result_reindex (fill : CompositeFiller loops) {e : Nat} (sub : CubeSub d e) :
    family.restrict fill.result sub.lift = (fill.reindex sub).result :=
  Box.end_restrict fill.value sub.lift true

end CompositeFiller

namespace BoundaryMotion

variable {parameter : context.At d} {loops : Loops over parameter}

private abbrev still (point : family.At d) := family.restrict point CubeSub.weaken
private abbrev stillWall (point : family.At d) := family.restrict point (dropBoth d)

private theorem still_at {point : family.At d} (atPoint : over.apply point = parameter) :
    over.apply (still point) = context.restrict parameter CubeSub.weaken :=
  (over.natural point CubeSub.weaken).symm.trans (congrArg (fun p => context.restrict p CubeSub.weaken) atPoint)

private theorem stillWallAt {point : family.At d} (atPoint : over.apply point = parameter) :
    over.apply (stillWall point) = context.restrict parameter (dropBoth d) :=
  (over.natural point (dropBoth d)).symm.trans (congrArg (fun p => context.restrict p (dropBoth d)) atPoint)

private theorem stillWall_time (point : family.At d) (sign : Bool) :
    family.restrict (stillWall point) (CubeSub.close sign) = still point :=
  family.compose point (dropBoth d) (CubeSub.close sign)

private theorem stillWall_edge (point : family.At d) (sign : Bool) :
    family.restrict (stillWall point) (closeJ d sign) = still point :=
  family.compose point (dropBoth d) (closeJ d sign)

private theorem resultBase {loops : Loops over parameter} (fill : CompositeFiller loops) :
    over.apply fill.result = context.restrict parameter CubeSub.weaken :=
  (over.natural fill.value (CubeSub.close true)).symm.trans
    ((congrArg (fun p => context.restrict p (CubeSub.close true)) fill.atBase).trans
      (context.compose parameter (dropBoth d) (CubeSub.close true)))

private theorem resultEnd {loops : Loops over parameter} (fill : CompositeFiller loops) (side : Bool) :
    family.restrict fill.result (CubeSub.close side) = loops.point := by
  have corner := Box.end_restrict fill.value (CubeSub.close side) true
  change family.restrict (family.restrict fill.value (CubeSub.close true)) (CubeSub.close side) = loops.point
  refine corner.trans ((congrArg (fun p => family.restrict p (CubeSub.close true)) (fill.sides side)).trans ?_)
  cases side
  · exact restrict_weaken_close family loops.point true
  · exact loops.nextEnd true

private inductive Sweep
  | collapse
  | trim
  | expose

private def advance (mode : Sweep) (d : Nat) : CubeSub (d+1) ((d+1)+1) :=
  Fin.cases (match mode with
    | .collapse => .join (.literal 1 true) (.literal 0 true)
    | .trim => .meet (.literal 1 true) (.literal 0 false)
    | .expose => .join (.literal 1 true) (.literal 0 false))
    (fun coordinate => .literal coordinate.succ.succ true)

private abbrev wall (mode : Sweep) (line : family.At (d+1)) : family.At ((d+1)+1) :=
  family.restrict line (advance mode d)

private abbrev fixed (d : Nat) (side : Bool) : CubeSub (d+1) (d+1) :=
  (CubeSub.close side).thenDo CubeSub.weaken

private def timeRead (mode : Sweep) (sign : Bool) : CubeSub (d+1) (d+1) :=
  match mode, sign with
  | .collapse, false | .trim, false | .expose, true => CubeSub.identity
  | .collapse, true | .expose, false => fixed d true
  | .trim, true => fixed d false

private def edgeRead (mode : Sweep) (sign : Bool) : CubeSub (d+1) (d+1) :=
  match mode, sign with
  | .collapse, false => CubeSub.identity
  | .collapse, true | .expose, true => fixed d true
  | .trim, false => fixed d false
  | .trim, true | .expose, false => reverseLineSub d

private theorem time_eq (mode : Sweep) (sign : Bool) :
    CubeEquivalent ((advance mode d).thenDo (CubeSub.close sign)) (timeRead (d := d) mode sign) := by
  intro axis valuation
  cases mode <;> cases sign <;> refine Fin.cases ?_ (fun _ => rfl) axis
  · exact Bool.or_false _
  · exact Bool.or_true _
  · exact Bool.and_true _
  · exact Bool.and_false _
  · exact Bool.or_true _
  · exact Bool.or_false _

private theorem edge_eq (mode : Sweep) (sign : Bool) :
    CubeEquivalent ((advance mode d).thenDo (closeJ d sign)) (edgeRead (d := d) mode sign) := by
  intro axis valuation
  cases mode <;> cases sign <;> exact Fin.cases rfl (fun _ => rfl) axis

private theorem wall_time (mode : Sweep) (line : family.At (d+1)) (sign : Bool) :
    family.restrict (wall mode line) (CubeSub.close sign) = family.restrict line (timeRead mode sign) :=
  (family.compose line (advance mode d) (CubeSub.close sign)).trans (family.congruent line (time_eq mode sign))

private theorem wall_edge (mode : Sweep) (line : family.At (d+1)) (sign : Bool) :
    family.restrict (wall mode line) (closeJ d sign) = family.restrict line (edgeRead mode sign) :=
  (family.compose line (advance mode d) (closeJ d sign)).trans (family.congruent line (edge_eq mode sign))

private theorem fixedPoint {point : family.At d} {line : family.At (d+1)}
    (ends : ∀ side, family.restrict line (CubeSub.close side) = point) (side : Bool) :
    family.restrict line (fixed d side) = still point :=
  (family.compose line (CubeSub.close side) CubeSub.weaken).symm.trans
    (congrArg (fun p => family.restrict p CubeSub.weaken) (ends side))

private theorem wall_at (mode : Sweep) (line : family.At (d+1))
    (atLine : over.apply line = context.restrict parameter CubeSub.weaken) :
    over.apply (wall mode line) = context.restrict parameter (dropBoth d) :=
  (over.natural line (advance mode d)).symm.trans
    ((congrArg (fun p => context.restrict p (advance mode d)) atLine).trans
      (context.compose parameter CubeSub.weaken (advance mode d)))

/-- The original four torus edges. The k faces repeat p and the j faces
    repeat q, with the original orientation on both axes. -/
def original (loops : Loops over parameter) : Boundary over parameter where
  k _ := loops.first
  j _ := loops.next
  kAt _ := loops.firstAt
  jAt _ := loops.nextAt
  corner k j := (loops.firstEnd j).trans (loops.nextEnd k).symm

variable (first : CompositeFiller loops) (next : CompositeFiller loops.swap)

/-- The intermediate adjacent-edge presentation of the literal
    selected composites. The other two edges are the fixed vertex. -/
def adjacent : Boundary over parameter where
  k side := if side then still loops.point else first.result
  j side := if side then still loops.point else next.result
  kAt side := by cases side; exact resultBase first; exact still_at loops.pointAt
  jAt side := by cases side; exact resultBase next; exact still_at loops.pointAt
  corner kSide jSide := by
    cases kSide <;> cases jSide
    · exact (resultEnd first false).trans (resultEnd next false).symm
    · exact (resultEnd first true).trans (restrict_weaken_close family loops.point false).symm
    · exact (restrict_weaken_close family loops.point false).trans (resultEnd next true).symm
    · exact (restrict_weaken_close family loops.point true).trans (restrict_weaken_close family loops.point true).symm

/-- The two actual written composites are the horizontal edges and
    the shared original point gives both fixed side edges. -/
def globular : Boundary over parameter where
  k side := if side then next.result else first.result
  j _ := still loops.point
  kAt side := by cases side; exact resultBase first; exact resultBase next
  jAt _ := still_at loops.pointAt
  corner kSide jSide := by
    cases kSide
    · exact (resultEnd first jSide).trans (restrict_weaken_close family loops.point false).symm
    · exact (resultEnd next jSide).trans (restrict_weaken_close family loops.point true).symm

/-- Two chosen concatenation horns move the bottom and left edges.
    The other edges run along the original loop at max(edge,time).
    The bottom-right and top-left vertices keep their whole tracks. -/
def collapse : BoundaryMotion (original loops) (adjacent first next) where
  k side := if side then wall .collapse loops.first else first.value
  j side := if side then wall .collapse loops.next else next.value
  kAt side := by cases side; exact first.atBase; exact wall_at .collapse loops.first loops.firstAt
  jAt side := by cases side; exact next.atBase; exact wall_at .collapse loops.next loops.nextAt
  kEnd edge time := by
    cases edge <;> cases time
    · exact first.method
    · rfl
    · exact (wall_time .collapse loops.first false).trans (family.identity _)
    · exact (wall_time .collapse loops.first true).trans (fixedPoint loops.firstEnd true)
  jEnd edge time := by
    cases edge <;> cases time
    · exact next.method
    · rfl
    · exact (wall_time .collapse loops.next false).trans (family.identity _)
    · exact (wall_time .collapse loops.next true).trans (fixedPoint loops.nextEnd true)
  corner kSide jSide := by
    cases kSide <;> cases jSide
    · exact (first.sides false).trans (next.sides false).symm
    · exact (first.sides true).trans ((wall_edge .collapse loops.next false).trans (family.identity _)).symm
    · exact ((wall_edge .collapse loops.first false).trans (family.identity _)).trans (next.sides true).symm
    · exact ((wall_edge .collapse loops.first true).trans (fixedPoint loops.firstEnd true)).trans
        (((wall_edge .collapse loops.next true).trans (fixedPoint loops.nextEnd true)).symm)

/-- Move the transposed composite through the shared upper-left
    vertex from the left edge to the top. The bottom and the right
    edge stay fixed throughout this entire square of boundary data. -/
def rotate : BoundaryMotion (adjacent first next) (globular first next) where
  k side := if side then wall .expose next.result else family.restrict first.result CubeSub.weaken
  j side := if side then stillWall loops.point else wall .trim next.result
  kAt side := by
    cases side
    · exact ((over.natural first.result CubeSub.weaken).symm.trans
        (congrArg (fun p => context.restrict p CubeSub.weaken) (resultBase first))).trans
        (context.compose parameter CubeSub.weaken CubeSub.weaken)
    · exact wall_at .expose next.result (resultBase next)
  jAt side := by cases side; exact wall_at .trim next.result (resultBase next); exact stillWallAt loops.pointAt
  kEnd edge time := by
    cases edge
    · cases time <;> exact restrict_weaken_close family first.result _
    · cases time
      · exact (wall_time .expose next.result false).trans (fixedPoint (resultEnd next) true)
      · exact (wall_time .expose next.result true).trans (family.identity _)
  jEnd edge time := by
    cases edge
    · cases time
      · exact (wall_time .trim next.result false).trans (family.identity _)
      · exact (wall_time .trim next.result true).trans (fixedPoint (resultEnd next) false)
    · cases time <;> exact stillWall_time loops.point _
  corner kSide jSide := by
    have fixedBottom (side : Bool) :
        family.restrict (family.restrict first.result CubeSub.weaken) (closeJ d side) = still loops.point :=
      (family.compose first.result CubeSub.weaken (closeJ d side)).trans (fixedPoint (resultEnd first) side)
    cases kSide <;> cases jSide
    · exact (fixedBottom false).trans
        ((wall_edge .trim next.result false).trans (fixedPoint (resultEnd next) false)).symm
    · exact (fixedBottom true).trans (stillWall_edge loops.point false).symm
    · exact (wall_edge .expose next.result false).trans (wall_edge .trim next.result true).symm
    · exact ((wall_edge .expose next.result true).trans (fixedPoint (resultEnd next) true)).trans
        (stillWall_edge loops.point true).symm

section Reindex

variable {e : Nat} (sub : CubeSub d e)

private theorem advance_lift (mode : Sweep) :
    (advance mode d).thenDo sub.lift.lift = sub.lift.thenDo (advance mode e) := by
  funext axis
  refine Fin.cases ?_ (fun old => ?_) axis
  · cases mode <;> rfl
  · change ((sub old).subst CubeSub.weaken).subst CubeSub.weaken =
      ((sub old).subst CubeSub.weaken).subst (advance mode e)
    rw [Dimension.subst_compose, Dimension.subst_compose]
    rfl

private theorem wall_reindex (mode : Sweep) (line : family.At (d+1)) :
    family.restrict (wall mode line) sub.lift.lift = wall mode (family.restrict line sub.lift) :=
  (family.compose line (advance mode d) sub.lift.lift).trans
    ((congrArg (family.restrict line) (advance_lift sub mode)).trans
      (family.compose line sub.lift (advance mode e)).symm)

theorem collapse_k_reindex (side : Bool) :
    family.restrict ((collapse first next).k side) sub.lift.lift =
      (collapse (first.reindex sub) (next.reindex sub)).k side := by
  cases side
  · rfl
  · exact wall_reindex sub .collapse loops.first

theorem collapse_j_reindex (side : Bool) :
    family.restrict ((collapse first next).j side) sub.lift.lift =
      (collapse (first.reindex sub) (next.reindex sub)).j side := by
  cases side
  · rfl
  · exact wall_reindex sub .collapse loops.next

theorem rotate_k_reindex (side : Bool) :
    family.restrict ((rotate first next).k side) sub.lift.lift =
      (rotate (first.reindex sub) (next.reindex sub)).k side := by
  cases side
  · exact (restrict_weaken_lift family first.result sub.lift).trans
      (congrArg (fun line => family.restrict line CubeSub.weaken) (first.result_reindex sub))
  · exact (wall_reindex sub .expose next.result).trans (congrArg (wall .expose) (next.result_reindex sub))

theorem rotate_j_reindex (side : Bool) :
    family.restrict ((rotate first next).j side) sub.lift.lift =
      (rotate (first.reindex sub) (next.reindex sub)).j side := by
  cases side
  · exact (wall_reindex sub .trim next.result).trans (congrArg (wall .trim) (next.result_reindex sub))
  · exact restrict_dropBoth_liftLift family loops.point sub

end Reindex
end BoundaryMotion
end NatCubical.Glue.Sections.SignatureNativeTorusCells
