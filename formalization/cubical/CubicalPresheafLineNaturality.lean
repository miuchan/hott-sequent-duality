import CubicalPresheafLineContraction

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub Dimension)
open SquareAxes

namespace SquareAxes

theorem dropBoth_lift (sub : CubeSub d e) :
    (dropBoth d).thenDo sub.lift.lift = sub.thenDo (dropBoth e) := by
  unfold dropBoth dropK
  rw [cube_compose, weaken_lift, ← cube_compose, weaken_lift, cube_compose]

theorem closeJ_lift (sub : CubeSub d e) (side : Bool) :
    (closeJ d side).thenDo sub.lift = sub.lift.lift.thenDo (closeJ e side) := by
  unfold closeJ
  rw [CubeSub.lift_compose, CubeSub.lift_compose, CubeSub.lift_close]

theorem onK_lift (side : Bool) (sub : CubeSub d e) (next : CubeSub ((e+1)+1) f) :
    (onK d side).holds (sub.lift.lift.thenDo next) ↔ (onK e side).holds next := by
  exact (Extent.newest_holds side (sub.lift.lift.thenDo next)).trans (Extent.newest_holds side next).symm

theorem onJ_lift (side : Bool) (sub : CubeSub d e) (next : CubeSub ((e+1)+1) f) :
    (onJ d side).holds (sub.lift.lift.thenDo next) ↔ (onJ e side).holds next := by
  change (Extent.newest d side).holds (CubeSub.weaken.thenDo (sub.lift.lift.thenDo next)) ↔
    (Extent.newest e side).holds (CubeSub.weaken.thenDo next)
  rw [← cube_compose, weaken_lift, cube_compose]
  exact (Extent.newest_holds _ _).trans (Extent.newest_holds _ _).symm

theorem restrict_weakenLift_liftLift (family : Presheaf) (value : family.At (d+1))
    (sub : CubeSub d e) :
    family.restrict (family.restrict value CubeSub.weaken.lift) sub.lift.lift =
      family.restrict (family.restrict value sub.lift) CubeSub.weaken.lift := by
  rw [family.compose, family.compose, CubeSub.lift_compose, CubeSub.lift_compose, weaken_lift]

theorem restrict_dropBoth_liftLift (family : Presheaf) (value : family.At d) (sub : CubeSub d e) :
    family.restrict (family.restrict value (dropBoth d)) sub.lift.lift =
      family.restrict (family.restrict value sub) (dropBoth e) := by
  rw [family.compose, family.compose, dropBoth_lift]

end SquareAxes

namespace FourWallBox

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
variable (input : FourWallBox over d)

def pull (sub : CubeSub d e) : FourWallBox over e where
  line := context.restrict input.line sub.lift
  cap := family.restrict input.cap sub.lift.lift
  capAt := by
    rw [← over.natural, input.capAt, restrict_dropBoth_liftLift, Box.end_restrict]
  wallsK side := family.restrict (input.wallsK side) sub.lift.lift
  wallsJ side := family.restrict (input.wallsJ side) sub.lift.lift
  wallKAt side := by
    rw [← over.natural, input.wallKAt, restrict_weakenLift_liftLift]
  wallJAt side := by
    rw [← over.natural, input.wallJAt, restrict_weakenLift_liftLift]
  wallKLower side := by rw [← Box.end_restrict, input.wallKLower, Box.end_restrict]
  wallJLower side := by
    rw [← Box.end_restrict, input.wallJLower, family.compose, family.compose, closeJ_lift]
  corners k j := by
    have commute (item : family.At ((d+1)+1)) (side : Bool) :
        family.restrict (family.restrict item sub.lift.lift) (CubeSub.close side).lift =
          family.restrict (family.restrict item (CubeSub.close side).lift) sub.lift := by
      rw [family.compose, family.compose, CubeSub.lift_compose, CubeSub.lift_compose, CubeSub.lift_close]
    exact (commute (input.wallsK k) j).trans
      ((congrArg (fun item => family.restrict item sub.lift) (input.corners k j)).trans
        (commute (input.wallsJ j) k).symm)

theorem eq_fields {left right : FourWallBox over d} (lines : left.line = right.line)
    (caps : left.cap = right.cap) (wallsK : ∀ side, left.wallsK side = right.wallsK side)
    (wallsJ : ∀ side, left.wallsJ side = right.wallsJ side) : left = right := by
  cases left
  cases right
  simp only [FourWallBox.mk.injEq]
  exact ⟨lines, caps, funext wallsK, funext wallsJ⟩

private theorem side_pull_k (sub : CubeSub d e) (next : CubeSub ((e+1)+1) f) (side : Bool)
    (before : input.box.extent.holds (sub.lift.lift.thenDo next))
    (after : (input.pull sub).box.extent.holds next)
    (active : (onK d side).holds (sub.lift.lift.thenDo next)) :
    input.side.value (sub.lift.lift.thenDo next) before = (input.pull sub).side.value next after := by
  rw [input.side_k side _ active before, (input.pull sub).side_k side next ((onK_lift side sub next).mp active) after]
  change family.restrict (input.wallsK side) ((dropK d).thenDo (sub.lift.lift.thenDo next)).lift =
    family.restrict (family.restrict (input.wallsK side) sub.lift.lift) ((dropK e).thenDo next).lift
  rw [family.compose, CubeSub.lift_compose, ← cube_compose, weaken_lift, cube_compose]

private theorem side_pull_j (sub : CubeSub d e) (next : CubeSub ((e+1)+1) f) (side : Bool)
    (before : input.box.extent.holds (sub.lift.lift.thenDo next))
    (after : (input.pull sub).box.extent.holds next)
    (active : (onJ d side).holds (sub.lift.lift.thenDo next)) :
    input.side.value (sub.lift.lift.thenDo next) before = (input.pull sub).side.value next after := by
  rw [input.side_j side _ active before, (input.pull sub).side_j side next ((onJ_lift side sub next).mp active) after]
  change family.restrict (input.wallsJ side) ((dropJ d).thenDo (sub.lift.lift.thenDo next)).lift =
    family.restrict (family.restrict (input.wallsJ side) sub.lift.lift) ((dropJ e).thenDo next).lift
  rw [family.compose, CubeSub.lift_compose, ← cube_compose, dropJ_lift, cube_compose]

theorem box_pull (sub : CubeSub d e) : input.box.pull sub.lift.lift = (input.pull sub).box := by
  apply Box.ext_components
  · change context.restrict (context.restrict input.line (dropBoth d).lift) sub.lift.lift.lift =
      context.restrict (context.restrict input.line sub.lift) (dropBoth e).lift
    rw [context.compose, context.compose, CubeSub.lift_compose, CubeSub.lift_compose, dropBoth_lift]
  · apply Extent.ext_holds
    intro f next
    exact or_congr (or_congr (onK_lift false sub next) (onK_lift true sub next))
      (or_congr (onJ_lift false sub next) (onJ_lift true sub next))
  · rfl
  · intro f next before after
    rcases before with (zero | one) | (zero | one)
    · exact input.side_pull_k sub next false (.inl (.inl zero)) after zero
    · exact input.side_pull_k sub next true (.inl (.inr one)) after one
    · exact input.side_pull_j sub next false (.inr (.inl zero)) after zero
    · exact input.side_pull_j sub next true (.inr (.inr one)) after one

theorem composite_natural (kan : Kan Cofibrations.original over) (sub : CubeSub d e) :
    family.restrict (input.composite kan) sub.lift.lift = (input.pull sub).composite kan :=
  (kan.natural input.box input.allowed sub.lift.lift).trans
    (kan.compose_equal (input.box_pull sub) _ _)

end FourWallBox

namespace Kan

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
variable (kan : Kan Cofibrations.original over)
variable {parameter : context.At (d+1)} {target : family.At d}
variable (targetAt : over.apply target = context.restrict parameter (CubeSub.close true))
variable (point : LineFibrePoint kan parameter target)

theorem lineContractionBox_pull (sub : CubeSub d e)
    (localAt : over.apply (family.restrict target sub) =
      context.restrict (context.restrict parameter sub.lift) (CubeSub.close true)) :
    (kan.lineContractionBox targetAt point).pull sub = kan.lineContractionBox localAt (point.pull sub) := by
  apply FourWallBox.eq_fields
  · rfl
  · change family.restrict (family.restrict (kan.lineLowerPath targetAt point) (Connection.diagonal d))
        sub.lift.lift =
      family.restrict (kan.lineLowerPath localAt (point.pull sub)) (Connection.diagonal e)
    rw [family.compose, Connection.diagonal_lift, ← family.compose, kan.lineLowerPath_natural targetAt point sub localAt]
  · intro side
    cases side
    · exact ((kan.lineCentreBox parameter target targetAt).fill_natural kan sub).trans
        (congrArg (fun input => input.fill kan) (kan.lineCentreBox_pull parameter target targetAt sub localAt))
    · exact kan.lineReverseSquare_natural targetAt point sub localAt
  · intro side
    cases side
    · exact (restrict_weakenLift_liftLift family _ sub).trans
        (congrArg (fun value => family.restrict value CubeSub.weaken.lift)
          (kan.lineBackwardFill_natural parameter target targetAt sub localAt))
    · change family.restrict
        (kan.lineForwardFill (context.restrict parameter CubeSub.weaken.lift)
          (kan.lineLowerPath targetAt point) _) sub.lift.lift =
      kan.lineForwardFill (context.restrict (context.restrict parameter sub.lift) CubeSub.weaken.lift)
        (kan.lineLowerPath localAt (point.pull sub)) _
      have same := restrict_weakenLift_liftLift context parameter sub
      have cap := kan.lineLowerPath_natural targetAt point sub localAt
      have after : over.apply (family.restrict (kan.lineLowerPath targetAt point) sub.lift) =
          context.restrict (context.restrict (context.restrict parameter CubeSub.weaken.lift)
            sub.lift.lift) (CubeSub.close false) := by
        exact (congrArg over.apply cap).trans
          ((kan.lineLowerPath_at localAt (point.pull sub)).trans
            ((Box.end_restrict (context.restrict parameter sub.lift) CubeSub.weaken false).trans
              (congrArg (fun value => context.restrict value (CubeSub.close false)) same.symm)))
      have moved := after.trans (congrArg (fun line => context.restrict line (CubeSub.close false)) same)
      exact (kan.lineForwardFill_natural _ _ _ sub.lift after).trans
        ((kan.lineForwardFill_congr same _ after moved).trans
          (kan.lineForwardFill_cap_congr _ cap moved _))

theorem lineContractionSquare_natural (sub : CubeSub d e)
    (localAt : over.apply (family.restrict target sub) =
      context.restrict (context.restrict parameter sub.lift) (CubeSub.close true)) :
    family.restrict (kan.lineContractionSquare targetAt point) sub.lift.lift =
      kan.lineContractionSquare localAt (point.pull sub) :=
  ((kan.lineContractionBox targetAt point).composite_natural kan sub).trans
    (congrArg (fun input => input.composite kan) (kan.lineContractionBox_pull targetAt point sub localAt))

end Kan

namespace SquareAxes

/-- Exchange the two fresh dimensions, leaving the original cube fixed. -/
def swapFresh (d : Nat) : CubeSub ((d+1)+1) ((d+1)+1) :=
  Fin.cases (.literal (Fin.succ (0 : Fin (d+1))) true)
    (Fin.cases (.literal 0 true) (fun old => .literal old.succ.succ true))

theorem swap_close (d : Nat) (side : Bool) :
    (swapFresh d).thenDo (CubeSub.close side) = closeJ d side := by
  funext name
  refine Fin.cases rfl (fun old => ?_) name
  refine Fin.cases ?_ (fun _ => rfl) old
  cases side <;> rfl

theorem swap_close_lift (d : Nat) (side : Bool) :
    (swapFresh d).thenDo (CubeSub.close side).lift = CubeSub.close side := by
  funext name
  refine Fin.cases ?_ (fun old => ?_) name
  · cases side <;> rfl
  · exact Fin.cases rfl (fun _ => rfl) old

theorem dropBoth_swap (d : Nat) : (dropBoth d).thenDo (swapFresh d) = dropBoth d := rfl

theorem swap_lift_lift (sub : CubeSub d e) :
    (swapFresh d).thenDo sub.lift.lift = sub.lift.lift.thenDo (swapFresh e) := by
  funext name
  refine Fin.cases rfl (fun first => ?_) name
  refine Fin.cases rfl (fun old => ?_) first
  change ((sub old).subst CubeSub.weaken).subst CubeSub.weaken =
    (((sub old).subst CubeSub.weaken).subst CubeSub.weaken).subst (swapFresh e)
  rw [Dimension.subst_compose, Dimension.subst_compose, dropBoth_swap]

end SquareAxes

namespace LineFibrePoint

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
variable {kan : Kan Cofibrations.original over}

theorem heq_fields {first next : context.At (d+1)} {targetFirst targetNext : family.At d}
    {left : LineFibrePoint kan first targetFirst} {right : LineFibrePoint kan next targetNext}
    (parameters : first = next) (targets : targetFirst = targetNext)
    (sources : left.source = right.source) (paths : left.path = right.path) : HEq left right := by
  subst next targetNext
  cases left
  cases right
  apply heq_of_eq
  simp_all

end LineFibrePoint

namespace Kan

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
variable (kan : Kan Cofibrations.original over)
variable {parameter : context.At (d+1)} {target : family.At d}
variable (targetAt : over.apply target = context.restrict parameter (CubeSub.close true))
variable (point : LineFibrePoint kan parameter target)

/-- The contraction as an actual fibre point with one extra exterior
    dimension. Its path field has the fibre-path binder newest. -/
def lineContractedFibre : LineFibrePoint kan (context.restrict parameter CubeSub.weaken.lift)
    (family.restrict target CubeSub.weaken) where
  source := kan.lineLowerPath targetAt point
  sourceAt := (kan.lineLowerPath_at targetAt point).trans (Box.end_restrict parameter CubeSub.weaken false)
  path := family.restrict (kan.lineContractionSquare targetAt point) (swapFresh d)
  pathAt := by
    rw [← over.natural, kan.lineContractionSquare_at, context.compose, dropBoth_swap, ← context.compose, ← Box.end_restrict]
  lower := by rw [family.compose, swap_close, kan.lineContractionSquare_jZero]
  upper := by rw [family.compose, swap_close, kan.lineContractionSquare_jOne]

private theorem thin_at_endpoint (parameter : context.At (d+1)) (side : Bool) :
    context.restrict (context.restrict parameter CubeSub.weaken.lift) (CubeSub.close side).lift = parameter := by
  rw [context.compose, CubeSub.lift_compose, weaken_close, cube_lift_identity, context.identity]

theorem lineContractedFibre_zero :
    HEq ((kan.lineContractedFibre targetAt point).pull (CubeSub.close false))
      (kan.lineFibreCentre targetAt) := by
  apply LineFibrePoint.heq_fields (thin_at_endpoint parameter false)
    (restrict_weaken_close family target false)
  · exact kan.lineLowerPath_zero targetAt point
  · change family.restrict (family.restrict (kan.lineContractionSquare targetAt point) (swapFresh d))
      (CubeSub.close false).lift = kan.lineCentrePath parameter target targetAt
    rw [family.compose, swap_close_lift, kan.lineContractionSquare_kZero]

theorem lineContractedFibre_one :
    HEq ((kan.lineContractedFibre targetAt point).pull (CubeSub.close true)) point := by
  apply LineFibrePoint.heq_fields (thin_at_endpoint parameter true)
    (restrict_weaken_close family target true)
  · exact kan.lineLowerPath_one targetAt point
  · change family.restrict (family.restrict (kan.lineContractionSquare targetAt point) (swapFresh d))
      (CubeSub.close true).lift = point.path
    rw [family.compose, swap_close_lift, kan.lineContractionSquare_kOne]

theorem lineContractedFibre_natural (sub : CubeSub d e)
    (localAt : over.apply (family.restrict target sub) =
      context.restrict (context.restrict parameter sub.lift) (CubeSub.close true)) :
    HEq ((kan.lineContractedFibre targetAt point).pull sub.lift)
      (kan.lineContractedFibre localAt (point.pull sub)) := by
  apply LineFibrePoint.heq_fields (restrict_weakenLift_liftLift context parameter sub)
    (restrict_weaken_lift family target sub)
  · exact kan.lineLowerPath_natural targetAt point sub localAt
  · change family.restrict (family.restrict (kan.lineContractionSquare targetAt point) (swapFresh d))
      sub.lift.lift = family.restrict (kan.lineContractionSquare localAt (point.pull sub)) (swapFresh e)
    rw [family.compose, swap_lift_lift, ← family.compose, kan.lineContractionSquare_natural targetAt point sub localAt]

end Kan
end NatCubical.Glue.Sections
