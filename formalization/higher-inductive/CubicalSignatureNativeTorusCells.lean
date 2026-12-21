import CubicalPathConcatenationAssociativity
import CubicalPresheafLineNaturality

namespace NatCubical.Glue.Sections.SignatureNativeTorusCells

open BoundSides (CubeSub Dimension)
open SquareAxes

universe u v

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context} {d : Nat}

private abbrev constant (value : family.At d) : family.At (d+1) := family.restrict value CubeSub.weaken

/-- Two actual lines at a common point of one constant family. -/
structure Loops (over : Map family context) (parameter : context.At d) where
  point : family.At d
  pointAt : over.apply point = parameter
  first : family.At (d+1)
  next : family.At (d+1)
  firstAt : over.apply first = context.restrict parameter CubeSub.weaken
  nextAt : over.apply next = context.restrict parameter CubeSub.weaken
  firstEnd : ∀ side, family.restrict first (CubeSub.close side) = point
  nextEnd : ∀ side, family.restrict next (CubeSub.close side) = point

variable {parameter : context.At d} (loops : Loops over parameter)

theorem Loops.ext {first next : Loops over parameter}
    (point : first.point = next.point) (left : first.first = next.first) (right : first.next = next.next) : first = next := by
  cases first
  cases next
  cases point
  cases left
  cases right
  rfl

def Loops.swap : Loops over parameter :=
  ⟨loops.point, loops.pointAt, loops.next, loops.first, loops.nextAt, loops.firstAt, loops.nextEnd, loops.firstEnd⟩

private theorem joined : family.restrict loops.first (CubeSub.close true) = family.restrict loops.next (CubeSub.close false) :=
  (loops.firstEnd true).trans (loops.nextEnd false).symm

def Loops.box : TwoWallBox over d :=
  Kan.concatenateBox parameter loops.first loops.next loops.firstAt loops.nextAt (joined loops)

theorem Loops.box_side (side : Bool) :
    loops.box.walls side = if side then loops.next else constant loops.point := by
  cases side
  · exact congrArg constant (loops.firstEnd false)
  · rfl

variable (kan : Kan Cofibrations.original over)

abbrev Loops.composite : family.At (d+1) :=
  kan.concatenate parameter loops.first loops.next loops.firstAt loops.nextAt (joined loops)

theorem Loops.composite_end (side : Bool) : family.restrict (loops.composite kan) (CubeSub.close side) = loops.point :=
  (kan.concatenate_end parameter loops.first loops.next loops.firstAt loops.nextAt (joined loops) side).trans (by
    cases side
    · exact loops.firstEnd false
    · exact loops.nextEnd true)

/-- The literal four-faced cell. The two axes retain the names of
    both original loops in every exterior cube. -/
structure Cell (loops : Loops over parameter) where
  value : family.At ((d+1)+1)
  atBase : over.apply value = context.restrict parameter (dropBoth d)
  horizontal : ∀ side, family.restrict value (CubeSub.close side) = loops.first
  vertical : ∀ side, family.restrict value (closeJ d side) = loops.next

variable {loops} (cell : Cell loops)

theorem Cell.ext {first next : Cell loops} (same : first.value = next.value) : first = next := by
  cases first
  cases next
  cases same
  rfl

def Cell.swap : Cell loops.swap where
  value := family.restrict cell.value (swapFresh d)
  atBase := by rw [← over.natural, cell.atBase, context.compose, dropBoth_swap]
  horizontal side := by rw [family.compose, swap_close]; exact cell.vertical side
  vertical side := by
    rw [family.compose]
    change family.restrict cell.value ((swapFresh d).thenDo (CubeSub.close side).lift) = _
    rw [swap_close_lift]
    exact cell.horizontal side

private def duplicate (d : Nat) : CubeSub ((d+1)+1) (d+1) :=
  Fin.cases (.literal 0 true) (Fin.cases (.literal 0 true) (fun name => .literal name.succ true))

def Cell.diagonal : family.At (d+1) := family.restrict cell.value (duplicate d)

theorem Cell.diagonal_swap : cell.swap.diagonal = cell.diagonal := by
  unfold Cell.diagonal Cell.swap
  rw [family.compose]
  congr 1
  funext name
  exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) name

private def triangle (d : Nat) : CubeSub ((d+1)+1) ((d+1)+1) :=
  Connection.meetAt (.literal 0 true)

private theorem triangle_bottom : CubeEquivalent ((triangle d).thenDo (CubeSub.close false)) (CubeSub.close false) :=
  Connection.meetAt_lower (.literal 0 true)

private theorem triangle_top : CubeEquivalent ((triangle d).thenDo (CubeSub.close true)) (duplicate d) := by
  intro name valuation
  refine Fin.cases ?_ (Fin.cases rfl (fun _ => rfl)) name
  change (true && valuation (0, true)) = valuation (0, true)
  rfl

private theorem triangle_left : CubeEquivalent ((triangle d).thenDo (closeJ d false))
    ((CubeSub.close false).thenDo ((CubeSub.close false).thenDo CubeSub.weaken)) := by
  intro name valuation
  refine Fin.cases ?_ (Fin.cases rfl (fun _ => rfl)) name
  change (valuation (0, true) && false) = false
  exact Bool.and_false _

private theorem triangle_right : CubeEquivalent ((triangle d).thenDo (closeJ d true)) (closeJ d true) := by
  intro name valuation
  refine Fin.cases ?_ (Fin.cases rfl (fun _ => rfl)) name
  change (valuation (0, true) && true) = valuation (0, true)
  exact Bool.and_true _

private def lowerTriangle : family.At ((d+1)+1) := family.restrict cell.value (triangle d)

private theorem base_repeat :
    context.restrict (context.restrict parameter CubeSub.weaken) CubeSub.weaken.lift =
      context.restrict parameter (dropBoth d) := context.compose _ _ _

private theorem lowerTriangle_at :
    over.apply (lowerTriangle cell) = context.restrict loops.box.line CubeSub.weaken.lift := by
  unfold lowerTriangle
  rw [← over.natural, cell.atBase, context.compose]
  change context.restrict parameter ((dropBoth d).thenDo (triangle d)) =
    context.restrict (context.restrict parameter CubeSub.weaken) CubeSub.weaken.lift
  rw [base_repeat]
  rfl

private theorem lowerTriangle_bottom : family.restrict (lowerTriangle cell) (CubeSub.close false) = loops.box.cap :=
  (family.compose _ _ _).trans ((family.congruent _ triangle_bottom).trans (cell.horizontal false))

private theorem lowerTriangle_top : family.restrict (lowerTriangle cell) (CubeSub.close true) = cell.diagonal :=
  (family.compose _ _ _).trans (family.congruent _ triangle_top)

private theorem lowerTriangle_wall (side : Bool) :
    family.restrict (lowerTriangle cell) (closeJ d side) = loops.box.walls side := by
  unfold lowerTriangle
  rw [family.compose, loops.box_side]
  cases side
  · refine (family.congruent _ triangle_left).trans ?_
    rw [← family.compose, cell.horizontal false, ← family.compose, loops.firstEnd]
    rfl
  · exact (family.congruent _ triangle_right).trans (cell.vertical true)

/-- Compare a chosen composite with the actual diagonal by using the
    triangle obtained from the lower half of the original cell. -/
def Cell.compareDiagonal : family.At ((d+1)+1) :=
  loops.box.compareFiller kan (lowerTriangle cell) (lowerTriangle_at cell) (lowerTriangle_bottom cell) (lowerTriangle_wall cell)

theorem Cell.compareDiagonal_lower : family.restrict (cell.compareDiagonal kan) (CubeSub.close false) = loops.composite kan :=
  (loops.box.compareFiller_kZero kan _ _ _ _).trans (kan.cchmFilling.upper loops.box.box loops.box.allowed)

theorem Cell.compareDiagonal_upper : family.restrict (cell.compareDiagonal kan) (CubeSub.close true) = cell.diagonal :=
  (loops.box.compareFiller_kOne kan _ _ _ _).trans (lowerTriangle_top cell)

theorem Cell.compareDiagonal_at : over.apply (cell.compareDiagonal kan) = context.restrict parameter (dropBoth d) :=
  (loops.box.compareFiller_at kan _ _ _ _).trans (congrArg (fun value => context.restrict value (dropBoth d))
    (restrict_weaken_close context parameter true))

theorem Cell.compareDiagonal_side (side : Bool) : family.restrict (cell.compareDiagonal kan) (closeJ d side) = constant loops.point := by
  refine (loops.box.compareFiller_j kan _ _ _ _ side).trans ?_
  rw [loops.box_side]
  cases side
  · exact congrArg constant (restrict_weaken_close family loops.point true)
  · exact congrArg constant (loops.nextEnd true)

variable {e : Nat} (sub : CubeSub d e)

def Loops.pull (loops : Loops over parameter) : Loops over (context.restrict parameter sub) where
  point := family.restrict loops.point sub
  pointAt := (over.natural loops.point sub).symm.trans (congrArg (fun site => context.restrict site sub) loops.pointAt)
  first := family.restrict loops.first sub.lift
  next := family.restrict loops.next sub.lift
  firstAt := ((over.natural loops.first sub.lift).symm.trans
    (congrArg (fun site => context.restrict site sub.lift) loops.firstAt)).trans (restrict_weaken_lift context parameter sub)
  nextAt := ((over.natural loops.next sub.lift).symm.trans
    (congrArg (fun site => context.restrict site sub.lift) loops.nextAt)).trans (restrict_weaken_lift context parameter sub)
  firstEnd side := (Box.end_restrict loops.first sub side).symm.trans
    (congrArg (fun point => family.restrict point sub) (loops.firstEnd side))
  nextEnd side := (Box.end_restrict loops.next sub side).symm.trans
    (congrArg (fun point => family.restrict point sub) (loops.nextEnd side))

theorem Loops.swap_pull (loops : Loops over parameter) : loops.swap.pull sub = (loops.pull sub).swap := rfl

theorem Loops.box_pull (loops : Loops over parameter) : loops.box.pull sub = (loops.pull sub).box := by
  apply TwoWallBox.eq_fields
  · exact restrict_weaken_lift context parameter sub
  · rfl
  · intro j
    have reads := congrArg (fun path => family.restrict path sub.lift) (loops.box_side j)
    cases j
    · exact reads.trans ((restrict_weaken_lift family loops.point sub).trans ((loops.pull sub).box_side false).symm)
    · exact reads.trans ((loops.pull sub).box_side true).symm

theorem Loops.composite_pull (loops : Loops over parameter) :
    family.restrict (loops.composite kan) sub.lift = (loops.pull sub).composite kan :=
  kan.concatenate_natural parameter loops.first loops.next loops.firstAt loops.nextAt (joined loops) sub
    (loops.pull sub).firstAt (loops.pull sub).nextAt (joined (loops.pull sub))

theorem Loops.fill_pull (loops : Loops over parameter) :
    family.restrict (loops.box.fill kan) sub.lift.lift = (loops.pull sub).box.fill kan :=
  (loops.box.fill_natural kan sub).trans (congrArg (fun box : TwoWallBox over e => box.fill kan) (loops.box_pull sub))

def Cell.pull : Cell (loops.pull sub) where
  value := family.restrict cell.value sub.lift.lift
  atBase := ((over.natural cell.value sub.lift.lift).symm.trans
    (congrArg (fun site => context.restrict site sub.lift.lift) cell.atBase)).trans (restrict_dropBoth_liftLift context parameter sub)
  horizontal side := (Box.end_restrict cell.value sub.lift side).symm.trans
    (congrArg (fun line => family.restrict line sub.lift) (cell.horizontal side))
  vertical side := by
    rw [family.compose, ← closeJ_lift, ← family.compose, cell.vertical]
    rfl

theorem Cell.swap_pull : family.restrict cell.swap.value sub.lift.lift = (cell.pull sub).swap.value := by
  change family.restrict (family.restrict cell.value (swapFresh d)) sub.lift.lift =
    family.restrict (family.restrict cell.value sub.lift.lift) (swapFresh e)
  rw [family.compose, family.compose, swap_lift_lift]

private theorem duplicate_lift : (duplicate d).thenDo sub.lift = sub.lift.lift.thenDo (duplicate e) := by
  funext name
  refine Fin.cases rfl (Fin.cases rfl (fun old => ?_)) name
  change (sub old).subst CubeSub.weaken = (((sub old).subst CubeSub.weaken).subst CubeSub.weaken).subst (duplicate e)
  rw [Dimension.subst_compose, Dimension.subst_compose]
  rfl

theorem Cell.diagonal_pull : family.restrict cell.diagonal sub.lift = (cell.pull sub).diagonal := by
  unfold Cell.diagonal
  rw [family.compose, duplicate_lift, ← family.compose]
  rfl

private theorem triangle_pull : (triangle d).thenDo sub.lift.lift = sub.lift.lift.thenDo (triangle e) :=
  Connection.meetAt_lift (.literal 0 true) sub.lift

private theorem lowerTriangle_pull : family.restrict (lowerTriangle cell) sub.lift.lift = lowerTriangle (cell.pull sub) := by
  unfold lowerTriangle
  rw [family.compose, triangle_pull sub, ← family.compose]
  rfl

private theorem compare_box_pull :
    (loops.box.compareFillerBox kan (lowerTriangle cell) (lowerTriangle_at cell) (lowerTriangle_bottom cell)
      (lowerTriangle_wall cell)).pull sub =
    (loops.pull sub).box.compareFillerBox kan (lowerTriangle (cell.pull sub)) (lowerTriangle_at (cell.pull sub))
      (lowerTriangle_bottom (cell.pull sub)) (lowerTriangle_wall (cell.pull sub)) := by
  apply FourWallBox.eq_fields
  · exact restrict_weaken_lift context parameter sub
  · exact restrict_weaken_lift family loops.first sub.lift
  · intro side
    cases side
    · exact loops.fill_pull kan sub
    · exact lowerTriangle_pull cell sub
  · intro side
    exact (restrict_weakenLift_liftLift family (loops.box.walls side) sub).trans
      (congrArg (fun line => family.restrict line CubeSub.weaken.lift)
        (congrArg (fun box : TwoWallBox over e => box.walls side) (loops.box_pull sub)))

/-- The comparison retains the actual cubical substitution on the
    exterior parameter and on all original endpoints. -/
theorem Cell.compareDiagonal_pull :
    family.restrict (cell.compareDiagonal kan) sub.lift.lift = (cell.pull sub).compareDiagonal kan :=
  (FourWallBox.composite_natural _ kan sub).trans
    (congrArg (fun box : FourWallBox over e => box.composite kan) (compare_box_pull kan cell sub))

end NatCubical.Glue.Sections.SignatureNativeTorusCells
