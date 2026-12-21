import CubicalSignatureAlgebraMapPathComposition
import CubicalSignatureNativeTorusRelation

namespace NatCubical.Glue.Sections.Kan

open BoundSides (CubeSub Dimension)
open SquareAxes

universe u v

variable {E : Presheaf.{u}} {A : Presheaf.{v}} {over : Map E A} (kan : Kan Cofibrations.original over)
  {d : Nat} {p : A.At d} {first next : E.At (d+1)}
  (firstAt : over.apply first = A.restrict p CubeSub.weaken) (nextAt : over.apply next = A.restrict p CubeSub.weaken)
  (joined : E.restrict first (CubeSub.close true) = E.restrict next (CubeSub.close false))

private abbrev reversed (path : E.At (d+1)) := E.restrict path (reverseLineSub d)

private theorem reversed_at {path : E.At (d+1)} (atBase : over.apply path = A.restrict p CubeSub.weaken) :
    over.apply (reversed path) = A.restrict p CubeSub.weaken := by
  rw [← over.natural, atBase, A.compose, reverseLine_weaken]

include joined in
private theorem reversed_joined : E.restrict (reversed next) (CubeSub.close true) =
    E.restrict (reversed first) (CubeSub.close false) :=
  (restrict_reverseLine_close E next true).trans (joined.symm.trans (restrict_reverseLine_close E first false).symm)

private abbrev original := concatenateBox p first next firstAt nextAt joined
private abbrev opposite := concatenateBox p (reversed next) (reversed first) (reversed_at nextAt) (reversed_at firstAt)
  (reversed_joined joined)

private abbrev flipTriangle (d : Nat) : CubeSub ((d+1)+1) ((d+1)+1) :=
  Fin.cases (.literal 1 false) (Fin.cases (.join (.literal 1 false) (.literal 0 false)) (fun i => .literal i.succ.succ true))

private abbrev slideTop (d : Nat) : CubeSub ((d+1)+1) ((d+1)+1) :=
  Fin.cases (.join (.literal 1 false) (.literal 0 true)) (Fin.cases (.literal 1 false) (fun i => .literal i.succ.succ true))

private theorem flip_cap (d : Nat) : CubeEquivalent ((flipTriangle d).thenDo (CubeSub.close false))
    ((closeJ d true).thenDo (reverseLineSub d)) := by
  intro index a
  refine Fin.cases rfl (Fin.cases ?_ (fun _ => rfl)) index
  change (a (0,false) || true) = true
  exact Bool.or_true _

private theorem flip_right (d : Nat) : CubeEquivalent ((flipTriangle d).thenDo (closeJ d true))
    ((CubeSub.close false).thenDo (reverseLineSub d)) := by
  intro index a
  refine Fin.cases rfl (Fin.cases ?_ (fun _ => rfl)) index
  change (false || a (0,false)) = a (0,false)
  rfl

private theorem flip_left (d : Nat) : CubeEquivalent ((flipTriangle d).thenDo (closeJ d false))
    ((closeJ d true).thenDo ((CubeSub.close true).thenDo CubeSub.weaken)) := by
  intro index a
  exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) index

private theorem slide_bottom (d : Nat) : CubeEquivalent ((slideTop d).thenDo (CubeSub.close false))
    ((flipTriangle d).thenDo (CubeSub.close true)) := by
  intro index a
  refine Fin.cases ?_ (Fin.cases ?_ (fun _ => rfl)) index
  · change (a (0,false) || false) = a (0,false)
    exact Bool.or_false _
  · change a (0,false) = (a (0,false) || false)
    exact (Bool.or_false _).symm

private theorem slide_upper (d : Nat) : CubeEquivalent ((slideTop d).thenDo (CubeSub.close true))
    ((CubeSub.close true).thenDo (reverseLineSub d)) := by
  intro index a
  refine Fin.cases ?_ (Fin.cases rfl (fun _ => rfl)) index
  change (a (0,false) || true) = true
  exact Bool.or_true _

private theorem slide_right (d : Nat) : CubeEquivalent ((slideTop d).thenDo (closeJ d true)) (closeJ d false) := by
  intro index a
  exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) index

private theorem slide_left (d : Nat) : CubeEquivalent ((slideTop d).thenDo (closeJ d false))
    ((closeJ d true).thenDo ((CubeSub.close true).thenDo CubeSub.weaken)) := by
  intro index a
  exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) index

private abbrev whole := (original firstAt nextAt joined).fill kan
private abbrev reflected := E.restrict (whole kan firstAt nextAt joined) (flipTriangle d)
private abbrev slide := E.restrict (whole kan firstAt nextAt joined) (slideTop d)

private theorem rotated_at (cut : CubeSub ((d+1)+1) ((d+1)+1))
    (fixed : (dropBoth d).thenDo cut = dropBoth d) :
    over.apply (E.restrict (whole kan firstAt nextAt joined) cut) = A.restrict p (dropBoth d) := by
  rw [← over.natural, (original firstAt nextAt joined).fill_at kan]
  change A.restrict (A.restrict (A.restrict p CubeSub.weaken) CubeSub.weaken.lift) cut = A.restrict p (dropBoth d)
  exact (congrArg (fun location => A.restrict location cut)
    ((A.compose p CubeSub.weaken CubeSub.weaken.lift).trans (congrArg (A.restrict p) (dropBoth_other d)))).trans
      ((A.compose p (dropBoth d) cut).trans (congrArg (A.restrict p) fixed))

private theorem reflected_at : over.apply (reflected kan firstAt nextAt joined) =
    A.restrict (opposite firstAt nextAt joined).line CubeSub.weaken.lift :=
  (rotated_at kan firstAt nextAt joined _ rfl).trans (A.compose p CubeSub.weaken CubeSub.weaken.lift).symm

private theorem reflected_lower : E.restrict (reflected kan firstAt nextAt joined) (CubeSub.close false) =
    (opposite firstAt nextAt joined).cap :=
  (E.compose _ _ _).trans ((E.congruent _ (flip_cap d)).trans
    ((E.compose _ _ _).symm.trans (congrArg (fun value => reversed value) ((original firstAt nextAt joined).fill_wall kan true))))

private theorem reflected_wall (side : Bool) : E.restrict (reflected kan firstAt nextAt joined) (closeJ d side) =
    (opposite firstAt nextAt joined).walls side := by
  cases side with
  | false =>
    refine (E.compose _ _ _).trans ((E.congruent _ (flip_left d)).trans ?_)
    rw [← E.compose, (original firstAt nextAt joined).fill_wall kan true, ← E.compose]
    exact congrArg (fun value => E.restrict value CubeSub.weaken) (restrict_reverseLine_close E next false).symm
  | true =>
    exact (E.compose _ _ _).trans ((E.congruent _ (flip_right d)).trans
      ((E.compose _ _ _).symm.trans (congrArg (fun value => reversed value) ((original firstAt nextAt joined).fill_lower kan))))

private abbrev firstComparison := (opposite firstAt nextAt joined).compareFiller kan (reflected kan firstAt nextAt joined)
  (reflected_at kan firstAt nextAt joined) (reflected_lower kan firstAt nextAt joined) (reflected_wall kan firstAt nextAt joined)

private theorem firstComparison_at : over.apply (firstComparison kan firstAt nextAt joined) = A.restrict p (dropBoth d) :=
  ((opposite firstAt nextAt joined).compareFiller_at kan (reflected kan firstAt nextAt joined)
    (reflected_at kan firstAt nextAt joined) (reflected_lower kan firstAt nextAt joined) (reflected_wall kan firstAt nextAt joined)).trans
    (congrArg (fun q => A.restrict q (dropBoth d)) (restrict_weaken_close A p true))

private theorem firstComparison_zero : E.restrict (firstComparison kan firstAt nextAt joined) (CubeSub.close false) =
    kan.concatenate p (reversed next) (reversed first) (reversed_at nextAt) (reversed_at firstAt) (reversed_joined joined) :=
  ((opposite firstAt nextAt joined).compareFiller_kZero kan (reflected kan firstAt nextAt joined)
    (reflected_at kan firstAt nextAt joined) (reflected_lower kan firstAt nextAt joined) (reflected_wall kan firstAt nextAt joined)).trans
    (kan.cchmFilling.upper _ _)

private theorem firstComparison_one : E.restrict (firstComparison kan firstAt nextAt joined) (CubeSub.close true) =
    E.restrict (reflected kan firstAt nextAt joined) (CubeSub.close true) :=
  (opposite firstAt nextAt joined).compareFiller_kOne kan (reflected kan firstAt nextAt joined)
    (reflected_at kan firstAt nextAt joined) (reflected_lower kan firstAt nextAt joined) (reflected_wall kan firstAt nextAt joined)

private abbrev endpoint (side : Bool) := if side then E.restrict first (CubeSub.close false) else E.restrict next (CubeSub.close true)

private theorem firstComparison_fixed (side : Bool) :
    E.restrict (firstComparison kan firstAt nextAt joined) (closeJ d side) = E.restrict (endpoint (first := first) (next := next) side) CubeSub.weaken := by
  refine ((opposite firstAt nextAt joined).compareFiller_j kan (reflected kan firstAt nextAt joined)
    (reflected_at kan firstAt nextAt joined) (reflected_lower kan firstAt nextAt joined) (reflected_wall kan firstAt nextAt joined) side).trans ?_
  apply congrArg (fun value => E.restrict value CubeSub.weaken)
  cases side with
  | false => exact (restrict_weaken_close E _ true).trans (restrict_reverseLine_close E next false)
  | true => exact restrict_reverseLine_close E first true

private theorem slide_at : over.apply (slide kan firstAt nextAt joined) = A.restrict p (dropBoth d) :=
  rotated_at kan firstAt nextAt joined _ rfl

private theorem slide_zero : E.restrict (slide kan firstAt nextAt joined) (CubeSub.close false) =
    E.restrict (reflected kan firstAt nextAt joined) (CubeSub.close true) :=
  (E.compose _ _ _).trans ((E.congruent _ (slide_bottom d)).trans (E.compose _ _ _).symm)

private theorem slide_one : E.restrict (slide kan firstAt nextAt joined) (CubeSub.close true) =
    reversed (kan.concatenate p first next firstAt nextAt joined) :=
  (E.compose _ _ _).trans ((E.congruent _ (slide_upper d)).trans
    ((E.compose _ _ _).symm.trans (congrArg (fun value => reversed value) (kan.cchmFilling.upper _ _))))

private theorem slide_fixed (side : Bool) :
    E.restrict (slide kan firstAt nextAt joined) (closeJ d side) = E.restrict (endpoint (first := first) (next := next) side) CubeSub.weaken := by
  cases side with
  | false =>
    rw [show slide kan firstAt nextAt joined = E.restrict (whole kan firstAt nextAt joined) (slideTop d) from rfl, E.compose]
    refine (E.congruent _ (slide_left d)).trans ?_
    rw [← E.compose, (original firstAt nextAt joined).fill_wall kan true, ← E.compose]
    rfl
  | true =>
    rw [show slide kan firstAt nextAt joined = E.restrict (whole kan firstAt nextAt joined) (slideTop d) from rfl, E.compose]
    exact (E.congruent _ (slide_right d)).trans ((original firstAt nextAt joined).fill_wall kan false)

open SignatureNativeTorusCells (HorizontalChange)

private def reversalChange : HorizontalChange over p (firstComparison kan firstAt nextAt joined) true where
  atBase := firstComparison_at kan firstAt nextAt joined
  motion := slide kan firstAt nextAt joined
  motionAt := slide_at kan firstAt nextAt joined
  starts := (slide_zero kan firstAt nextAt joined).trans (firstComparison_one kan firstAt nextAt joined).symm
  fixed side := by
    have corner : E.restrict (E.restrict (firstComparison kan firstAt nextAt joined) (closeJ d side)) (CubeSub.close true) =
        endpoint (first := first) (next := next) side :=
      (congrArg (fun edge => E.restrict edge (CubeSub.close true)) (firstComparison_fixed kan firstAt nextAt joined side)).trans
        (restrict_weaken_close E _ true)
    exact (slide_fixed kan firstAt nextAt joined side).trans (congrArg (fun q => E.restrict q CubeSub.weaken) corner).symm

/-- The reversed concatenation and the concatenated reversals are
    joined with their endpoints held fixed. -/
def concatenateReverse : E.At ((d+1)+1) := (reversalChange kan firstAt nextAt joined).result kan

theorem concatenateReverse_at : over.apply (concatenateReverse kan firstAt nextAt joined) = A.restrict p (dropBoth d) :=
  (reversalChange kan firstAt nextAt joined).result_at kan

theorem concatenateReverse_zero : E.restrict (concatenateReverse kan firstAt nextAt joined) (CubeSub.close false) =
    kan.concatenate p (reversed next) (reversed first) (reversed_at nextAt) (reversed_at firstAt) (reversed_joined joined) :=
  ((reversalChange kan firstAt nextAt joined).result_fixed kan (by decide)).trans (firstComparison_zero kan firstAt nextAt joined)

theorem concatenateReverse_one : E.restrict (concatenateReverse kan firstAt nextAt joined) (CubeSub.close true) =
    reversed (kan.concatenate p first next firstAt nextAt joined) :=
  ((reversalChange kan firstAt nextAt joined).result_changed kan).trans (slide_one kan firstAt nextAt joined)

theorem concatenateReverse_fixed (side : Bool) :
    E.restrict (concatenateReverse kan firstAt nextAt joined) (closeJ d side) =
      E.restrict (endpoint (first := first) (next := next) side) CubeSub.weaken :=
  ((reversalChange kan firstAt nextAt joined).result_side kan side).trans (firstComparison_fixed kan firstAt nextAt joined side)

section Pull

private theorem glue_box_pull {E : Presheaf.{u}} {A : Presheaf.{v}} {over : Map E A}
    {d e : Nat} (sub : CubeSub d e) {p : A.At d} {p' : A.At e}
    {first next : E.At (d+1)} {first' next' : E.At (e+1)}
    {firstAt : over.apply first = A.restrict p CubeSub.weaken}
    {nextAt : over.apply next = A.restrict p CubeSub.weaken}
    {same : E.restrict first (CubeSub.close true) = E.restrict next (CubeSub.close false)}
    {firstAt' : over.apply first' = A.restrict p' CubeSub.weaken}
    {nextAt' : over.apply next' = A.restrict p' CubeSub.weaken}
    {same' : E.restrict first' (CubeSub.close true) = E.restrict next' (CubeSub.close false)}
    (baseEq : A.restrict p sub = p') (firstEq : E.restrict first sub.lift = first') (nextEq : E.restrict next sub.lift = next') :
    (concatenateBox p first next firstAt nextAt same).pull sub = concatenateBox p' first' next' firstAt' nextAt' same' := by
  apply TwoWallBox.eq_fields
  · exact (restrict_weaken_lift A p sub).trans (congrArg (fun q => A.restrict q CubeSub.weaken) baseEq)
  · exact firstEq
  · intro side
    cases side with
    | false =>
      exact (restrict_weaken_lift E (E.restrict first (CubeSub.close false)) sub).trans
        (congrArg (fun q => E.restrict q CubeSub.weaken)
          ((Box.end_restrict first sub false).trans (congrArg (fun q => E.restrict q (CubeSub.close false)) firstEq)))
    | true => exact nextEq

private theorem comparison_pull {E : Presheaf.{u}} {A : Presheaf.{v}} {over : Map E A}
    {d e : Nat} (kan : Kan Cofibrations.original over) (sub : CubeSub d e)
    {box : TwoWallBox over d} {box' : TwoWallBox over e}
    {fill : E.At ((d+1)+1)} {fill' : E.At ((e+1)+1)}
    {atBase : over.apply fill = A.restrict box.line CubeSub.weaken.lift}
    {cap : E.restrict fill (CubeSub.close false) = box.cap}
    {walls : ∀ j, E.restrict fill (CubeSub.close j).lift = box.walls j}
    {atBase' : over.apply fill' = A.restrict box'.line CubeSub.weaken.lift}
    {cap' : E.restrict fill' (CubeSub.close false) = box'.cap}
    {walls' : ∀ j, E.restrict fill' (CubeSub.close j).lift = box'.walls j}
    (boxes : box.pull sub = box') (fills : E.restrict fill sub.lift.lift = fill') :
    E.restrict (box.compareFiller kan fill atBase cap walls) sub.lift.lift = box'.compareFiller kan fill' atBase' cap' walls' := by
  refine ((box.compareFillerBox kan fill atBase cap walls).composite_natural kan sub).trans ?_
  apply congrArg (fun box : FourWallBox over e => box.composite kan)
  apply FourWallBox.eq_fields
  · exact congrArg TwoWallBox.line boxes
  · exact (restrict_weaken_lift E box.cap sub.lift).trans (congrArg (fun box => E.restrict box.cap CubeSub.weaken) boxes)
  · intro side
    cases side with
    | false => exact (box.fill_natural kan sub).trans (congrArg (fun input => input.fill kan) boxes)
    | true => exact fills
  · intro side
    exact (restrict_weakenLift_liftLift E (box.walls side) sub).trans
      (congrArg (fun input => E.restrict (input.walls side) CubeSub.weaken.lift) boxes)

private theorem flip_lift {e : Nat} (sub : CubeSub d e) :
    (flipTriangle d).thenDo sub.lift.lift = sub.lift.lift.thenDo (flipTriangle e) := by
  funext axis
  refine Fin.cases rfl (Fin.cases rfl (fun old => ?_)) axis
  change ((sub old).subst CubeSub.weaken).subst CubeSub.weaken =
    (((sub old).subst CubeSub.weaken).subst CubeSub.weaken).subst (flipTriangle e)
  simp only [Dimension.subst_compose]
  exact congrArg (fun move => (sub old).subst move) (by funext i; rfl)

private theorem slide_lift {e : Nat} (sub : CubeSub d e) :
    (slideTop d).thenDo sub.lift.lift = sub.lift.lift.thenDo (slideTop e) := by
  funext axis
  refine Fin.cases rfl (Fin.cases rfl (fun old => ?_)) axis
  change ((sub old).subst CubeSub.weaken).subst CubeSub.weaken =
    (((sub old).subst CubeSub.weaken).subst CubeSub.weaken).subst (slideTop e)
  simp only [Dimension.subst_compose]
  exact congrArg (fun move => (sub old).subst move) (by funext i; rfl)

variable {e : Nat} (sub : CubeSub d e) {p' : A.At e} {first' next' : E.At (e+1)}
  {firstAt' : over.apply first' = A.restrict p' CubeSub.weaken}
  {nextAt' : over.apply next' = A.restrict p' CubeSub.weaken}
  {joined' : E.restrict first' (CubeSub.close true) = E.restrict next' (CubeSub.close false)}
  (baseEq : A.restrict p sub = p') (firstEq : E.restrict first sub.lift = first') (nextEq : E.restrict next sub.lift = next')

include baseEq firstEq nextEq

private theorem whole_pull : E.restrict (whole kan firstAt nextAt joined) sub.lift.lift = whole kan firstAt' nextAt' joined' :=
  ((original firstAt nextAt joined).fill_natural kan sub).trans
    (congrArg (fun box => box.fill kan)
      (glue_box_pull (firstAt := firstAt) (nextAt := nextAt) (same := joined) (firstAt' := firstAt') (nextAt' := nextAt')
        (same' := joined') sub baseEq firstEq nextEq))

private theorem reflected_pull :
    E.restrict (reflected kan firstAt nextAt joined) sub.lift.lift = reflected kan firstAt' nextAt' joined' := by
  unfold reflected
  rw [E.compose, flip_lift, ← E.compose, whole_pull kan firstAt nextAt joined sub baseEq firstEq nextEq]

private theorem slide_pull :
    E.restrict (slide kan firstAt nextAt joined) sub.lift.lift = slide kan firstAt' nextAt' joined' := by
  unfold slide
  rw [E.compose, slide_lift, ← E.compose, whole_pull kan firstAt nextAt joined sub baseEq firstEq nextEq]

private theorem firstComparison_pull :
    E.restrict (firstComparison kan firstAt nextAt joined) sub.lift.lift = firstComparison kan firstAt' nextAt' joined' :=
  comparison_pull kan sub
    (glue_box_pull sub baseEq ((restrict_reverseLine_lift E next sub).trans (congrArg reversed nextEq))
      ((restrict_reverseLine_lift E first sub).trans (congrArg reversed firstEq)))
    (reflected_pull kan firstAt nextAt joined sub baseEq firstEq nextEq)

theorem concatenateReverse_natural :
    E.restrict (concatenateReverse kan firstAt nextAt joined) sub.lift.lift = concatenateReverse kan firstAt' nextAt' joined' := by
  subst p'
  exact (reversalChange kan firstAt nextAt joined).result_pull kan sub (reversalChange kan firstAt' nextAt' joined')
    (firstComparison_pull kan firstAt nextAt joined sub rfl firstEq nextEq)
    (slide_pull kan firstAt nextAt joined sub rfl firstEq nextEq)

end Pull
end NatCubical.Glue.Sections.Kan
