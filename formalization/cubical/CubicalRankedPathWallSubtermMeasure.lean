import CubicalRankedPathWallsTermination

namespace NatCubical.RankedPathWalls

open BoundSides (CubeSub Dimension)

variable {rank : Shape}

theorem Term.measure_lam_body (body : Term rank (A :: Γ) d B) :
    body.measure ≤ (Term.lam body).measure :=
  Nat.le_of_eq (RankedFiniteWalls.Term.measure_lam (body.erase 0)).symm

theorem Term.measure_app_fn (fn : Term rank Γ d (.arrow A B)) (arg : Term rank Γ d A) :
    fn.measure ≤ (Term.app fn arg).measure :=
  RankedFiniteWalls.Term.measure_app_fn (fn.erase 0) (arg.erase 0)

theorem Term.measure_app_arg (fn : Term rank Γ d (.arrow A B)) (arg : Term rank Γ d A) :
    arg.measure ≤ (Term.app fn arg).measure :=
  RankedFiniteWalls.Term.measure_app_arg (fn.erase 0) (arg.erase 0)

theorem Term.measure_cut_arg (arg : Term rank Γ d A) (body : Term rank (A :: Γ) d B) :
    arg.measure ≤ (Term.cut arg body).measure :=
  RankedFiniteWalls.Term.measure_cut_arg (arg.erase 0) (body.erase 0)

theorem Term.measure_cut_body (arg : Term rank Γ d A) (body : Term rank (A :: Γ) d B) :
    body.measure ≤ (Term.cut arg body).measure :=
  RankedFiniteWalls.Term.measure_cut_body (arg.erase 0) (body.erase 0)

theorem Term.measure_pathLam_body (body : Term rank Γ (d+1) A) :
    body.measure ≤ (Term.pathLam body).measure :=
  Nat.le_refl _

theorem Term.measure_pathApp_operand (path : Term rank Γ d (.path A)) (position : Dimension d) :
    path.measure ≤ (Term.pathApp path position).measure :=
  Nat.le_of_lt (path.measure_pathApp_lt position)

theorem Term.measure_box_cap (cap : Term rank Γ d rank) (wall : Walls rank Γ d) :
    cap.measure ≤ (Term.box cap wall).measure :=
  RankedFiniteWalls.Term.measure_box_cap (cap.erase 0) (wall.erase 0)

/-- Every written head is paid for, including walls whose face is not full. -/
theorem Term.measure_box_head (cap : Term rank Γ d rank) (guard : Dimension d)
    (head : Term rank Γ (d+1) rank) (tail : Walls rank Γ d) :
    head.measure ≤ (Term.box cap (.cons guard head tail)).measure := by
  have targetDimension : head.measure = (head.erase 1).measure := by
    rw [← head.erase_target_reindex (CubeSub.weaken : CubeSub 0 1),
      RankedFiniteWalls.Term.measure_reindex]
    rfl
  rw [targetDimension]
  exact RankedFiniteWalls.Term.measure_box_head (cap.erase 0) .top (head.erase 1) (tail.erase 0)

theorem Term.measure_box_tail (cap : Term rank Γ d rank) (guard : Dimension d)
    (head : Term rank Γ (d+1) rank) (tail : Walls rank Γ d) :
    (Term.box cap tail).measure ≤ (Term.box cap (.cons guard head tail)).measure :=
  RankedFiniteWalls.Term.measure_box_tail (cap.erase 0) .top (head.erase 1) (tail.erase 0)

end NatCubical.RankedPathWalls
