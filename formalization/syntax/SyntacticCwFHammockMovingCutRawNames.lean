import SyntacticCwFHammockMovingCutCollisions

namespace SyntacticCwF.Hammock.MovingCutRawNames

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open RepresentableDegrees (nameLast readLast_names)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (X : C.Obj) {Y : C.Obj} {n : Nat}

private abbrev Shape := ForwardPrefixedRoofs.Shape (Column.marking M n) (Column.constant M n X) (Column.constant M n Y)

private theorem shapeExt {s t : Shape M X (Y := Y) (n := n)} (cut : s.cut = t.cut) (apex : s.roof.apex = t.roof.apex)
    (initial : HEq s.initial t.initial) (back : HEq s.roof.back.val t.roof.back.val) (last : HEq s.roof.forward t.roof.forward) : s = t := by
  obtain ⟨c, f, P, b, g⟩ := s
  obtain ⟨c', f', P', b', g'⟩ := t
  cases cut
  cases apex
  cases initial
  cases last
  have bEq : b = b' := Subtype.ext (eq_of_heq back)
  cases bEq
  rfl

/-- Reading any literal F--B--F chart as a moving cospan name and
    writing it back recovers the complete original three columns. -/
theorem chart_read (r : Shape M X (Y := Y) (n := n)) :
    MovingCutCollisions.chart M X (MovingCutCollisions.readChart M X r) = r := by
  let s := MovingCutCollisions.chart M X (MovingCutCollisions.readChart M X r)
  have cut : s.cut = r.cut := Column.ext rfl
  have apex : s.roof.apex = r.roof.apex := Column.ext rfl
  refine shapeExt M X cut apex (Column.hom_heq rfl cut fun _ => HEq.rfl)
    (Column.hom_heq apex cut fun _ => HEq.rfl) ?_
  apply Column.hom_heq apex rfl
  intro i
  exact heq_of_eq (congrArg (fun g => g.component i) (readLast_names M r.roof.forward))

end
end SyntacticCwF.Hammock.MovingCutRawNames
