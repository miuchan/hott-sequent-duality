import CubicalSignatureNativeTorusCells

namespace NatCubical.Glue.Sections.SignatureNativeTorusCells

open BoundSides (CubeSub)
open SquareAxes

universe u v

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context} {d : Nat}

private abbrev constant (value : family.At d) : family.At (d+1) := family.restrict value CubeSub.weaken

private abbrev endEdge (value : family.At ((d+1)+1)) (side : Bool) := family.restrict value (CubeSub.close side)

private abbrev sideEdge (value : family.At ((d+1)+1)) (side : Bool) := family.restrict value (closeJ d side)

private theorem edge_corner (value : family.At ((d+1)+1)) (k j : Bool) :
    family.restrict (endEdge value k) (CubeSub.close j) = family.restrict (sideEdge value j) (CubeSub.close k) :=
  Box.end_restrict value (CubeSub.close j) k

private theorem endEdge_pull {e : Nat} (value : family.At ((d+1)+1)) (sub : CubeSub d e) (k : Bool) :
    endEdge (family.restrict value sub.lift.lift) k = family.restrict (endEdge value k) sub.lift :=
  (Box.end_restrict value sub.lift k).symm

private theorem sideEdge_pull {e : Nat} (value : family.At ((d+1)+1)) (sub : CubeSub d e) (j : Bool) :
    sideEdge (family.restrict value sub.lift.lift) j = family.restrict (sideEdge value j) sub.lift := by
  unfold sideEdge
  rw [family.compose, family.compose, closeJ_lift]

variable {parameter : context.At d}

private theorem repeated_base : context.restrict (context.restrict parameter CubeSub.weaken) CubeSub.weaken.lift =
    context.restrict parameter (dropBoth d) := context.compose _ _ _

private theorem edge_at {value : family.At ((d+1)+1)}
    (atBase : over.apply value = context.restrict parameter (dropBoth d))
    (cut : CubeSub ((d+1)+1) (d+1)) (stationary : (dropBoth d).thenDo cut = CubeSub.weaken) :
    over.apply (family.restrict value cut) = context.restrict parameter CubeSub.weaken := by
  rw [← over.natural, atBase, context.compose, stationary]

private theorem wall_at {value : family.At ((d+1)+1)}
    (atBase : over.apply value = context.restrict parameter (dropBoth d))
    (cut : CubeSub ((d+1)+1) (d+1)) (stationary : (dropBoth d).thenDo cut = CubeSub.weaken) :
    over.apply (constant (family.restrict value cut)) = context.restrict parameter (dropBoth d) := by
  rw [← over.natural, edge_at atBase cut stationary, context.compose]

/-- A whole motion of one horizontal side of a square, fixed at the
    two corners of that side and over the original exterior parameter. -/
structure HorizontalChange (over : Map family context) (parameter : context.At d)
    (value : family.At ((d+1)+1)) (side : Bool) where
  atBase : over.apply value = context.restrict parameter (dropBoth d)
  motion : family.At ((d+1)+1)
  motionAt : over.apply motion = context.restrict parameter (dropBoth d)
  starts : endEdge motion false = endEdge value side
  fixed : ∀ j, sideEdge motion j = constant (family.restrict (sideEdge value j) (CubeSub.close side))

namespace HorizontalChange

variable {value : family.At ((d+1)+1)} {side : Bool} (change : HorizontalChange over parameter value side)

private def wall (k : Bool) : family.At ((d+1)+1) :=
  if k = side then change.motion else constant (endEdge value k)

private def box : FourWallBox over d where
  line := context.restrict parameter CubeSub.weaken
  cap := value
  capAt := change.atBase.trans
    (congrArg (fun point => context.restrict point (dropBoth d)) (restrict_weaken_close context parameter false)).symm
  wallsK := change.wall
  wallsJ j := constant (sideEdge value j)
  wallKAt k := by
    unfold wall
    rw [repeated_base]
    split
    · exact change.motionAt
    · exact wall_at change.atBase _ rfl
  wallJAt j := (wall_at change.atBase (closeJ d j) rfl).trans repeated_base.symm
  wallKLower k := by
    unfold wall
    split
    · rename_i same
      exact change.starts.trans (congrArg (endEdge value) same.symm)
    · exact restrict_weaken_close family _ false
  wallJLower _ := restrict_weaken_close family _ false
  corners k j := by
    unfold wall
    rw [restrict_weaken_lift family (sideEdge value j) (CubeSub.close k)]
    by_cases same : k = side
    · subst k
      rw [ite_eq_left rfl]
      exact change.fixed j
    · rw [ite_eq_right same, restrict_weaken_lift family (endEdge value k) (CubeSub.close j)]
      exact congrArg constant (edge_corner value k j)

variable (kan : Kan Cofibrations.original over)

/-- The opposite horizontal face and both vertical faces remain literal. -/
def result : family.At ((d+1)+1) := change.box.composite kan

theorem result_at : over.apply (change.result kan) = context.restrict parameter (dropBoth d) :=
  (kan.atUpper change.box.box change.box.allowed).trans
    ((Box.end_restrict (context.restrict parameter CubeSub.weaken) (dropBoth d) true).symm.trans
      (congrArg (fun point => context.restrict point (dropBoth d)) (restrict_weaken_close context parameter true)))

theorem result_changed : endEdge (change.result kan) side = endEdge change.motion true := by
  have same := change.box.composite_k kan side
  refine same.trans ?_
  change endEdge (change.wall side) true = _
  rw [wall, ite_eq_left rfl]

theorem result_fixed {k : Bool} (different : k ≠ side) : endEdge (change.result kan) k = endEdge value k := by
  refine (change.box.composite_k kan k).trans ?_
  change endEdge (change.wall k) true = _
  rw [wall, ite_eq_right different]
  exact restrict_weaken_close family _ true

theorem result_side (j : Bool) : sideEdge (change.result kan) j = sideEdge value j :=
  (change.box.composite_j kan j).trans (restrict_weaken_close family _ true)

theorem result_pull {e : Nat} (sub : CubeSub d e) {moved : family.At ((e+1)+1)}
    (after : HorizontalChange over (context.restrict parameter sub) moved side)
    (same : family.restrict value sub.lift.lift = moved)
    (motion : family.restrict change.motion sub.lift.lift = after.motion) :
    family.restrict (change.result kan) sub.lift.lift = after.result kan := by
  have boxes : change.box.pull sub = after.box := by
    apply FourWallBox.eq_fields
    · exact restrict_weaken_lift context parameter sub
    · exact same
    · intro k
      change family.restrict (change.wall k) sub.lift.lift = after.wall k
      unfold wall
      by_cases reads : k = side
      · rw [ite_eq_left reads, ite_eq_left reads]
        exact motion
      · rw [ite_eq_right reads, ite_eq_right reads]
        exact (restrict_weaken_lift family (endEdge value k) sub.lift).trans
          (congrArg constant ((endEdge_pull value sub k).symm.trans (congrArg (fun s => endEdge s k) same)))
    · intro j
      exact (restrict_weaken_lift family (sideEdge value j) sub.lift).trans
        (congrArg constant ((sideEdge_pull value sub j).symm.trans (congrArg (fun s => sideEdge s j) same)))
  exact (change.box.composite_natural kan sub).trans (congrArg (fun box : FourWallBox over e => box.composite kan) boxes)

end HorizontalChange

private abbrev reverse (value : family.At ((d+1)+1)) := family.restrict value (reverseLineSub (d+1))

private theorem reverse_at {value : family.At ((d+1)+1)}
    (atBase : over.apply value = context.restrict parameter (dropBoth d)) :
    over.apply (reverse value) = context.restrict parameter (dropBoth d) := by
  rw [← over.natural, atBase, context.compose]
  rfl

private theorem reverse_side {value : family.At ((d+1)+1)} {corner : family.At d} (j : Bool)
    (atSide : sideEdge value j = constant corner) : sideEdge (reverse value) j = constant corner := by
  change family.restrict (reverse value) (CubeSub.close j).lift = _
  rw [restrict_reverseLine_lift family value (CubeSub.close j)]
  change family.restrict (sideEdge value j) (reverseLineSub d) = _
  rw [atSide, family.compose, reverseLine_weaken]

/-- A whole comparison of two based paths with the exterior base and
    both endpoint edges fixed. -/
structure BasedSquare (over : Map family context) (parameter : context.At d)
    (point : family.At d) (first next : family.At (d+1)) where
  value : family.At ((d+1)+1)
  atBase : over.apply value = context.restrict parameter (dropBoth d)
  lower : endEdge value false = first
  upper : endEdge value true = next
  side : ∀ j, sideEdge value j = constant point

namespace BasedSquare

variable {point : family.At d} {first mid next : family.At (d+1)}

theorem ext {left right : BasedSquare over parameter point first next} (same : left.value = right.value) : left = right := by
  cases left
  cases right
  cases same
  rfl

def reverse (data : BasedSquare over parameter point first next) : BasedSquare over parameter point next first where
  value := family.restrict data.value (reverseLineSub (d+1))
  atBase := reverse_at data.atBase
  lower := (restrict_reverseLine_close family _ false).trans data.upper
  upper := (restrict_reverseLine_close family _ true).trans data.lower
  side j := reverse_side j (data.side j)

private def changeEnd (left : BasedSquare over parameter point first mid)
    (right : BasedSquare over parameter point mid next) : HorizontalChange over parameter left.value true where
  atBase := left.atBase
  motion := right.value
  motionAt := right.atBase
  starts := right.lower.trans left.upper.symm
  fixed j := (right.side j).trans
    (congrArg constant ((congrArg (fun edge => family.restrict edge (CubeSub.close true))
      (left.side j)).trans (restrict_weaken_close family point true))).symm

def thenDo (kan : Kan Cofibrations.original over) (left : BasedSquare over parameter point first mid)
    (right : BasedSquare over parameter point mid next) : BasedSquare over parameter point first next where
  value := (changeEnd left right).result kan
  atBase := (changeEnd left right).result_at kan
  lower := ((changeEnd left right).result_fixed kan (by decide)).trans left.lower
  upper := ((changeEnd left right).result_changed kan).trans right.upper
  side j := ((changeEnd left right).result_side kan j).trans (left.side j)

def pull {e : Nat} (data : BasedSquare over parameter point first next) (sub : CubeSub d e) :
    BasedSquare over (context.restrict parameter sub) (family.restrict point sub)
      (family.restrict first sub.lift) (family.restrict next sub.lift) where
  value := family.restrict data.value sub.lift.lift
  atBase := ((over.natural data.value sub.lift.lift).symm.trans
    (congrArg (fun site => context.restrict site sub.lift.lift) data.atBase)).trans (restrict_dropBoth_liftLift context parameter sub)
  lower := (endEdge_pull data.value sub false).trans (congrArg (fun path => family.restrict path sub.lift) data.lower)
  upper := (endEdge_pull data.value sub true).trans (congrArg (fun path => family.restrict path sub.lift) data.upper)
  side j := (sideEdge_pull data.value sub j).trans
    ((congrArg (fun path => family.restrict path sub.lift) (data.side j)).trans (restrict_weaken_lift family point sub))

theorem thenDo_pull {e : Nat} (kan : Kan Cofibrations.original over) (sub : CubeSub d e)
    (left : BasedSquare over parameter point first mid) (right : BasedSquare over parameter point mid next)
    {first' mid' next' : family.At (e+1)}
    (left' : BasedSquare over (context.restrict parameter sub) (family.restrict point sub) first' mid')
    (right' : BasedSquare over (context.restrict parameter sub) (family.restrict point sub) mid' next')
    (fixedLeft : family.restrict left.value sub.lift.lift = left'.value)
    (fixedRight : family.restrict right.value sub.lift.lift = right'.value) :
    family.restrict (thenDo kan left right).value sub.lift.lift = (thenDo kan left' right').value :=
  (changeEnd left right).result_pull kan sub (changeEnd left' right') fixedLeft fixedRight

end BasedSquare

variable (kan : Kan Cofibrations.original over) {loops : Loops over parameter}

/-- The actual globular relation between the two selected composites. -/
abbrev Relation (loops : Loops over parameter) (kan : Kan Cofibrations.original over) :=
  BasedSquare over parameter loops.point (loops.composite kan) (loops.swap.composite kan)

private def toDiagonal (cell : Cell loops) : BasedSquare over parameter loops.point (loops.composite kan) cell.diagonal :=
  ⟨cell.compareDiagonal kan, cell.compareDiagonal_at kan, cell.compareDiagonal_lower kan, cell.compareDiagonal_upper kan,
    cell.compareDiagonal_side kan⟩

private def fromDiagonal (cell : Cell loops) : BasedSquare over parameter loops.point cell.diagonal (loops.swap.composite kan) where
  value := (toDiagonal kan cell.swap).reverse.value
  atBase := (toDiagonal kan cell.swap).reverse.atBase
  lower := (toDiagonal kan cell.swap).reverse.lower.trans cell.diagonal_swap
  upper := (toDiagonal kan cell.swap).reverse.upper
  side j := (toDiagonal kan cell.swap).reverse.side j

/-- A literal four-edge cell supplies the globular commutation square
    with exactly the original two chosen concatenations. -/
def Cell.relation (cell : Cell loops) : Relation loops kan :=
  BasedSquare.thenDo kan (toDiagonal kan cell) (fromDiagonal kan cell)

theorem Cell.relation_pull {e : Nat} (cell : Cell loops) (sub : CubeSub d e) :
    family.restrict (cell.relation kan).value sub.lift.lift = ((cell.pull sub).relation kan).value := by
  apply BasedSquare.thenDo_pull kan sub (toDiagonal kan cell) (fromDiagonal kan cell)
    (toDiagonal kan (cell.pull sub)) (fromDiagonal kan (cell.pull sub))
  · exact cell.compareDiagonal_pull kan sub
  · change family.restrict (reverse (cell.swap.compareDiagonal kan)) sub.lift.lift =
      reverse ((cell.pull sub).swap.compareDiagonal kan)
    rw [restrict_reverseLine_lift family _ sub.lift, cell.swap.compareDiagonal_pull kan sub]
    have moved : cell.swap.pull sub = (cell.pull sub).swap := Cell.ext (cell.swap_pull sub)
    rw [moved]
    rfl

private def upperSweep (d : Nat) : CubeSub ((d+1)+1) ((d+1)+1) :=
  Fin.cases (.join (.literal 1 true) (.literal 0 true)) (fun name => .literal name.succ true)

private def rightSweep (d : Nat) : CubeSub ((d+1)+1) ((d+1)+1) :=
  Fin.cases (.literal 1 true) (Fin.cases (.join (.literal 1 true) (.literal 0 true)) (fun name => .literal name.succ.succ true))

private theorem upperSweep_top : CubeEquivalent ((upperSweep d).thenDo (CubeSub.close true)) (CubeSub.close true) := by
  intro name valuation
  refine Fin.cases ?_ (fun _ => rfl) name
  change (valuation (0, true) || true) = true
  exact Bool.or_true _

private theorem upperSweep_left : CubeEquivalent ((upperSweep d).thenDo (closeJ d false)) (closeJ d false) := by
  intro name valuation
  refine Fin.cases ?_ (fun _ => rfl) name
  change (false || valuation (0, true)) = valuation (0, true)
  rfl

private abbrev cornerAtUpper (d : Nat) : CubeSub ((d+1)+1) (d+1) :=
  (CubeSub.close true).thenDo ((CubeSub.close true).thenDo CubeSub.weaken)

private theorem upperSweep_right : CubeEquivalent ((upperSweep d).thenDo (closeJ d true)) (cornerAtUpper d) := by
  intro name valuation
  exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) name

private theorem rightSweep_left : CubeEquivalent ((rightSweep d).thenDo (closeJ d false)) (CubeSub.close false) := by
  intro name valuation
  exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) name

private theorem rightSweep_right : CubeEquivalent ((rightSweep d).thenDo (closeJ d true)) (cornerAtUpper d) := by
  intro name valuation
  exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) name

private theorem rightSweep_top : CubeEquivalent ((rightSweep d).thenDo (CubeSub.close true)) (closeJ d true) := by
  intro name valuation
  refine Fin.cases rfl (Fin.cases ?_ (fun _ => rfl)) name
  change (valuation (0, true) || true) = true
  exact Bool.or_true _

private theorem sweep_diagonals : CubeEquivalent ((rightSweep d).thenDo (CubeSub.close false))
    ((upperSweep d).thenDo (CubeSub.close false)) := by
  intro name valuation
  refine Fin.cases ?_ (Fin.cases ?_ (fun _ => rfl)) name
  · change valuation (0, true) = (valuation (0, true) || false)
    exact (Bool.or_false _).symm
  · change (valuation (0, true) || false) = valuation (0, true)
    exact Bool.or_false _

private theorem twoWall_at (loops : Loops over parameter) :
    over.apply (loops.box.fill kan) = context.restrict parameter (dropBoth d) :=
  (loops.box.fill_at kan).trans repeated_base

private theorem twoWall_end (loops : Loops over parameter) :
    endEdge (loops.box.fill kan) true = loops.composite kan :=
  kan.cchmFilling.upper loops.box.box loops.box.allowed

private theorem twoWall_side (loops : Loops over parameter) (j : Bool) :
    sideEdge (loops.box.fill kan) j = if j then loops.next else constant loops.point :=
  (loops.box.fill_wall kan j).trans (loops.box_side j)

private theorem upper_corner (loops : Loops over parameter) :
    family.restrict (loops.box.fill kan) (cornerAtUpper d) = constant loops.point := by
  rw [cornerAtUpper, ← family.compose, ← family.compose]
  exact congrArg constant ((congrArg (fun edge => family.restrict edge (CubeSub.close true))
    (twoWall_end kan loops)).trans (loops.composite_end kan true))

private abbrev swappedFill := loops.swap.box.fill kan

private abbrev toUpper := family.restrict (swappedFill (loops := loops) kan) (upperSweep d)

private abbrev toRight := family.restrict (swappedFill (loops := loops) kan) (rightSweep d)

private theorem sweptAt (reindex : CubeSub ((d+1)+1) ((d+1)+1))
    (stationary : (dropBoth d).thenDo reindex = dropBoth d) :
    over.apply (family.restrict (swappedFill (loops := loops) kan) reindex) = context.restrict parameter (dropBoth d) := by
  rw [← over.natural, twoWall_at, context.compose, stationary]

private theorem toUpper_top : endEdge (toUpper (loops := loops) kan) true = loops.swap.composite kan :=
  (family.compose _ _ _).trans ((family.congruent _ upperSweep_top).trans (twoWall_end kan loops.swap))

private theorem toUpper_side (j : Bool) : sideEdge (toUpper (loops := loops) kan) j = constant loops.point := by
  change family.restrict (family.restrict (swappedFill kan) (upperSweep d)) (closeJ d j) = _
  rw [family.compose]
  cases j
  · exact (family.congruent _ upperSweep_left).trans (twoWall_side kan loops.swap false)
  · exact (family.congruent _ upperSweep_right).trans (upper_corner kan loops.swap)

private theorem toRight_side (j : Bool) :
    sideEdge (toRight (loops := loops) kan) j = if j then constant loops.point else loops.next := by
  change family.restrict (family.restrict (swappedFill kan) (rightSweep d)) (closeJ d j) = _
  rw [family.compose]
  cases j
  · exact (family.congruent _ rightSweep_left).trans (loops.swap.box.fill_lower kan)
  · exact (family.congruent _ rightSweep_right).trans (upper_corner kan loops.swap)

private theorem toRight_top : endEdge (toRight (loops := loops) kan) true = loops.first :=
  (family.compose _ _ _).trans ((family.congruent _ rightSweep_top).trans (twoWall_side kan loops.swap true))

private theorem fromSameDiagonal : endEdge (toRight (loops := loops) kan) false = endEdge (toUpper (loops := loops) kan) false :=
  (family.compose _ _ _).trans ((family.congruent _ sweep_diagonals).trans (family.compose _ _ _).symm)

private def toOriginalComposite (witness : Relation loops kan) :
    HorizontalChange over parameter (toUpper (loops := loops) kan) true where
  atBase := sweptAt kan (upperSweep d) rfl
  motion := reverse witness.value
  motionAt := reverse_at witness.atBase
  starts := (restrict_reverseLine_close family _ false).trans (witness.upper.trans (toUpper_top kan).symm)
  fixed j := (reverse_side j (witness.side j)).trans
    (congrArg constant ((congrArg (fun line => family.restrict line (CubeSub.close true))
      (toUpper_side kan j)).trans (restrict_weaken_close family loops.point true))).symm

private theorem toOriginalComposite_end (witness : Relation loops kan) :
    endEdge ((toOriginalComposite kan witness).result kan) true = loops.composite kan :=
  ((toOriginalComposite kan witness).result_changed kan).trans ((restrict_reverseLine_close family _ true).trans witness.lower)

private def rightCorrection (witness : Relation loops kan) : HorizontalChange over parameter (toRight (loops := loops) kan) false where
  atBase := sweptAt kan (rightSweep d) rfl
  motion := (toOriginalComposite kan witness).result kan
  motionAt := (toOriginalComposite kan witness).result_at kan
  starts := ((toOriginalComposite kan witness).result_fixed kan (by decide)).trans (fromSameDiagonal kan).symm
  fixed j := ((toOriginalComposite kan witness).result_side kan j).trans ((toUpper_side kan j).trans (by
    apply congrArg constant
    rw [toRight_side]
    cases j
    · exact (loops.nextEnd false).symm
    · exact (restrict_weaken_close family loops.point false).symm))

private abbrev topWall (witness : Relation loops kan) := (rightCorrection kan witness).result kan

private theorem topWall_lower (witness : Relation loops kan) : endEdge (topWall kan witness) false = loops.composite kan :=
  ((rightCorrection kan witness).result_changed kan).trans (toOriginalComposite_end kan witness)

private theorem topWall_upper (witness : Relation loops kan) : endEdge (topWall kan witness) true = loops.first :=
  ((rightCorrection kan witness).result_fixed kan (by decide)).trans (toRight_top kan)

private theorem topWall_side (witness : Relation loops kan) (j : Bool) :
    sideEdge (topWall kan witness) j = if j then constant loops.point else loops.next :=
  ((rightCorrection kan witness).result_side kan j).trans (toRight_side kan j)

private abbrev leftWall (loops : Loops over parameter) := family.restrict loops.next (Connection.diagonal d)

private theorem constant_path_at {path : family.At (d+1)}
    (along : over.apply path = context.restrict parameter CubeSub.weaken) :
    over.apply (constant path) = context.restrict parameter (dropBoth d) := by
  rw [← over.natural, along, context.compose]

private theorem leftWall_at : over.apply (leftWall loops) = context.restrict parameter (dropBoth d) := by
  unfold leftWall
  rw [← over.natural, loops.nextAt, context.compose]
  rfl

private theorem leftWall_lower : endEdge (leftWall loops) false = constant loops.point := by
  change family.restrict (family.restrict loops.next (Connection.diagonal d)) (CubeSub.close false) = _
  rw [family.compose]
  exact (family.congruent _ Connection.diagonal_lower).trans ((family.compose _ _ _).symm.trans
    (congrArg constant (loops.nextEnd false)))

private theorem leftWall_upper : endEdge (leftWall loops) true = loops.next :=
  (family.compose _ _ _).trans ((family.congruent _ Connection.diagonal_upper).trans (family.identity _))

private theorem leftWall_side_lower : sideEdge (leftWall loops) false = constant loops.point := by
  have corner : CubeEquivalent ((Connection.diagonal d).thenDo (closeJ d false))
      ((CubeSub.close false).thenDo CubeSub.weaken) := by
    intro name valuation
    refine Fin.cases ?_ (fun _ => rfl) name
    change (valuation (0, true) && false) = false
    exact Bool.and_false _
  exact (family.compose _ _ _).trans ((family.congruent _ corner).trans ((family.compose _ _ _).symm.trans
    (congrArg constant (loops.nextEnd false))))

private theorem leftWall_side_upper : sideEdge (leftWall loops) true = loops.next :=
  (family.compose _ _ _).trans ((family.congruent _ Connection.diagonal_close_lift_upper).trans (family.identity _))

private theorem constant_side {path : family.At (d+1)} (j : Bool) :
    sideEdge (constant path) j = constant (family.restrict path (CubeSub.close j)) :=
  restrict_weaken_lift family path (CubeSub.close j)

private def closingBox (witness : Relation loops kan) : FourWallBox over d where
  line := context.restrict parameter CubeSub.weaken
  cap := loops.box.fill kan
  capAt := (twoWall_at kan loops).trans
    (congrArg (fun point => context.restrict point (dropBoth d)) (restrict_weaken_close context parameter false)).symm
  wallsK k := if k then topWall kan witness else constant loops.first
  wallsJ j := if j then constant loops.next else leftWall loops
  wallKAt k := by
    cases k
    · exact (constant_path_at loops.firstAt).trans repeated_base.symm
    · exact ((rightCorrection kan witness).result_at kan).trans repeated_base.symm
  wallJAt j := by
    cases j
    · exact (leftWall_at (loops := loops)).trans repeated_base.symm
    · exact (constant_path_at loops.nextAt).trans repeated_base.symm
  wallKLower k := by
    cases k
    · exact (restrict_weaken_close family loops.first false).trans (loops.box.fill_lower kan).symm
    · exact (topWall_lower kan witness).trans (twoWall_end kan loops).symm
  wallJLower j := by
    cases j
    · exact leftWall_lower.trans (twoWall_side kan loops false).symm
    · exact (restrict_weaken_close family loops.next false).trans (twoWall_side kan loops true).symm
  corners k j := by
    cases k <;> cases j
    · exact (constant_side false).trans ((congrArg constant (loops.firstEnd false)).trans leftWall_side_lower.symm)
    · exact (constant_side true).trans ((congrArg constant ((loops.firstEnd true).trans (loops.nextEnd false).symm)).trans
        (constant_side false).symm)
    · exact (topWall_side kan witness false).trans leftWall_side_upper.symm
    · exact (topWall_side kan witness true).trans ((constant_side true).trans (congrArg constant (loops.nextEnd true))).symm

/-- From an actual relative equality of the two composites, reconstruct
    a cubical cell keeping the four originally named loop faces. -/
def Relation.cell (witness : Relation loops kan) : Cell loops where
  value := (closingBox kan witness).composite kan
  atBase := (kan.atUpper (closingBox kan witness).box (closingBox kan witness).allowed).trans
    ((Box.end_restrict (context.restrict parameter CubeSub.weaken) (dropBoth d) true).symm.trans
      (congrArg (fun point => context.restrict point (dropBoth d)) (restrict_weaken_close context parameter true)))
  horizontal k := ((closingBox kan witness).composite_k kan k).trans (by
    cases k
    · exact restrict_weaken_close family loops.first true
    · exact topWall_upper kan witness)
  vertical j := ((closingBox kan witness).composite_j kan j).trans (by
    cases j
    · exact leftWall_upper
    · exact restrict_weaken_close family loops.next true)

section ChangeOfParameter

open BoundSides (Dimension)

variable {e : Nat} (sub : CubeSub d e) (witness : Relation loops kan)

def Relation.pull : Relation (loops.pull sub) kan :=
  let pulled := BasedSquare.pull witness sub
  ⟨pulled.value, pulled.atBase, pulled.lower.trans (loops.composite_pull kan sub),
    pulled.upper.trans (loops.swap.composite_pull kan sub), pulled.side⟩

private theorem upperSweep_lift : (upperSweep d).thenDo sub.lift.lift = sub.lift.lift.thenDo (upperSweep e) := by
  funext name
  refine Fin.cases rfl (Fin.cases rfl (fun old => ?_)) name
  change ((sub old).subst CubeSub.weaken).subst CubeSub.weaken =
    (((sub old).subst CubeSub.weaken).subst CubeSub.weaken).subst (upperSweep e)
  rw [Dimension.subst_compose, Dimension.subst_compose]
  rfl

private theorem rightSweep_lift : (rightSweep d).thenDo sub.lift.lift = sub.lift.lift.thenDo (rightSweep e) := by
  funext name
  refine Fin.cases rfl (Fin.cases rfl (fun old => ?_)) name
  change ((sub old).subst CubeSub.weaken).subst CubeSub.weaken =
    (((sub old).subst CubeSub.weaken).subst CubeSub.weaken).subst (rightSweep e)
  rw [Dimension.subst_compose, Dimension.subst_compose]
  rfl

private theorem toUpper_pull :
    family.restrict (toUpper (loops := loops) kan) sub.lift.lift = toUpper (loops := loops.pull sub) kan := by
  change family.restrict (family.restrict (loops.swap.box.fill kan) (upperSweep d)) sub.lift.lift =
    family.restrict ((loops.pull sub).swap.box.fill kan) (upperSweep e)
  rw [family.compose, upperSweep_lift sub, ← family.compose, loops.swap.fill_pull kan sub, Loops.swap_pull]

private theorem toRight_pull :
    family.restrict (toRight (loops := loops) kan) sub.lift.lift = toRight (loops := loops.pull sub) kan := by
  change family.restrict (family.restrict (loops.swap.box.fill kan) (rightSweep d)) sub.lift.lift =
    family.restrict ((loops.pull sub).swap.box.fill kan) (rightSweep e)
  rw [family.compose, rightSweep_lift sub, ← family.compose, loops.swap.fill_pull kan sub, Loops.swap_pull]

private theorem compositeMotion_pull :
    family.restrict ((toOriginalComposite kan witness).result kan) sub.lift.lift =
      (toOriginalComposite kan (Relation.pull kan sub witness)).result kan :=
  (toOriginalComposite kan witness).result_pull kan sub (toOriginalComposite kan (Relation.pull kan sub witness))
    (toUpper_pull kan sub) (restrict_reverseLine_lift family witness.value sub.lift)

private theorem topWall_pull :
    family.restrict (topWall kan witness) sub.lift.lift = topWall kan (Relation.pull kan sub witness) :=
  (rightCorrection kan witness).result_pull kan sub (rightCorrection kan (Relation.pull kan sub witness))
    (toRight_pull kan sub) (compositeMotion_pull kan sub witness)

private theorem leftWall_pull : family.restrict (leftWall loops) sub.lift.lift = leftWall (loops.pull sub) := by
  change family.restrict (family.restrict loops.next (Connection.diagonal d)) sub.lift.lift =
    family.restrict (family.restrict loops.next sub.lift) (Connection.diagonal e)
  rw [family.compose, family.compose, Connection.diagonal_lift]

private theorem closingBox_pull : (closingBox kan witness).pull sub = closingBox kan (Relation.pull kan sub witness) := by
  apply FourWallBox.eq_fields
  · exact restrict_weaken_lift context parameter sub
  · exact loops.fill_pull kan sub
  · intro k
    cases k
    · exact restrict_weaken_lift family loops.first sub.lift
    · exact topWall_pull kan sub witness
  · intro j
    cases j
    · exact leftWall_pull sub
    · exact restrict_weaken_lift family loops.next sub.lift

/-- The recovered cell commutes with every exterior cubical substitution. -/
theorem Relation.cell_pull : family.restrict (Relation.cell kan witness).value sub.lift.lift =
    (Relation.cell kan (Relation.pull kan sub witness)).value :=
  ((closingBox kan witness).composite_natural kan sub).trans
    (congrArg (fun box : FourWallBox over e => box.composite kan) (closingBox_pull kan sub witness))

theorem Relation.cell_pull_with {next : Loops over (context.restrict parameter sub)} (sameLoops : loops.pull sub = next)
    (nextWitness : Relation next kan) (sameValue : family.restrict witness.value sub.lift.lift = nextWitness.value) :
    family.restrict (Relation.cell kan witness).value sub.lift.lift = (Relation.cell kan nextWitness).value := by
  subst next
  exact (Relation.cell_pull kan sub witness).trans
    (congrArg (fun related : Relation (loops.pull sub) kan => (Relation.cell kan related).value) (BasedSquare.ext sameValue))

end ChangeOfParameter

/-- The two boundary readings characterize existence in each exterior
    cubical degree, with the original base point and loops fixed. -/
theorem cell_iff_relation : Nonempty (Cell loops) ↔ Nonempty (Relation loops kan) :=
  ⟨fun ⟨cell⟩ => ⟨cell.relation kan⟩, fun ⟨relation⟩ => ⟨relation.cell kan⟩⟩

end NatCubical.Glue.Sections.SignatureNativeTorusCells
