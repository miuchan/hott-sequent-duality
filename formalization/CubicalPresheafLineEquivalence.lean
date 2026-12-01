import CubicalPresheafFilling

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub Dimension)
open CCHMGeometry (Formula eval_neg)

namespace Extent

abbrev empty (d : Nat) : Extent d := formula (.bottom : Dimension d)

theorem empty_allowed (d : Nat) : Cofibrations.original.allows (empty d) := ⟨.bottom, rfl⟩

theorem empty_elim {sub : CubeSub d e} (active : (empty d).holds sub) : False :=
  Bool.noConfusion ((formula_holds _ _).mp active)

end Extent

/-- Reverse the freshest dimension, leaving every outer variable fixed. -/
def reverseLineSub (d : Nat) : CubeSub (d+1) (d+1) :=
  Fin.cases (.literal 0 false) (fun old => .literal old.succ true)

theorem reverseLine_weaken (d : Nat) :
    (CubeSub.weaken : CubeSub d (d+1)).thenDo (reverseLineSub d) = CubeSub.weaken := rfl

theorem reverseLine_close (d : Nat) (upper : Bool) :
    (reverseLineSub d).thenDo (CubeSub.close upper) = CubeSub.close (!upper) := by
  funext name
  refine Fin.cases ?_ (fun _ => rfl) name
  cases upper <;> rfl

theorem reverseLine_involutive (d : Nat) :
    (reverseLineSub d).thenDo (reverseLineSub d) = CubeSub.identity := by
  funext name
  exact Fin.cases rfl (fun _ => rfl) name

theorem reverseLine_lift (sub : CubeSub d e) :
    (reverseLineSub d).thenDo sub.lift = sub.lift.thenDo (reverseLineSub e) := by
  funext name
  refine Fin.cases rfl (fun old => ?_) name
  change (sub old).subst CubeSub.weaken =
    ((sub old).subst CubeSub.weaken).subst (reverseLineSub e)
  rw [Dimension.subst_compose, reverseLine_weaken]

theorem restrict_reverseLine_close (family : Presheaf) (value : family.At (d+1)) (upper : Bool) :
    family.restrict (family.restrict value (reverseLineSub d)) (CubeSub.close upper) =
      family.restrict value (CubeSub.close (!upper)) := by
  rw [family.compose, reverseLine_close]

theorem restrict_reverseLine_lift (family : Presheaf) (value : family.At (d+1)) (sub : CubeSub d e) :
    family.restrict (family.restrict value (reverseLineSub d)) sub.lift =
      family.restrict (family.restrict value sub.lift) (reverseLineSub e) := by
  rw [family.compose, family.compose, reverseLine_lift]

theorem restrict_reverseLine_twice (family : Presheaf) (value : family.At (d+1)) :
    family.restrict (family.restrict value (reverseLineSub d)) (reverseLineSub d) = value := by
  rw [family.compose, reverseLine_involutive, family.identity]

namespace Box

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}

def emptyLine (parameter : context.At (d+1)) (cap : family.At d)
    (capAt : over.apply cap = context.restrict parameter (CubeSub.close false)) : Box over d where
  parameter := parameter
  extent := Extent.empty d
  cap := cap
  side :=
    { value := fun _ active => (Extent.empty_elim active).elim
      natural := fun _ _ active _ => (Extent.empty_elim active).elim
      congruent := fun _ active _ => (Extent.empty_elim active).elim }
  capAt := capAt
  sideAt _ active := (Extent.empty_elim active).elim
  lower _ active := (Extent.empty_elim active).elim

theorem emptyLine_pull (parameter : context.At (d+1)) (cap : family.At d)
    (capAt : over.apply cap = context.restrict parameter (CubeSub.close false))
    (sub : CubeSub d e)
    (localCapAt : over.apply (family.restrict cap sub) =
      context.restrict (context.restrict parameter sub.lift) (CubeSub.close false)) :
    (emptyLine parameter cap capAt).pull sub =
      emptyLine (context.restrict parameter sub.lift) (family.restrict cap sub) localCapAt := by
  apply Box.ext_components
    (left := (emptyLine parameter cap capAt).pull sub)
    (right := emptyLine (context.restrict parameter sub.lift) (family.restrict cap sub) localCapAt)
    rfl (Extent.formula_pull (.bottom : Dimension d) sub) rfl
  intro f next before after
  exact (Extent.empty_elim after).elim

end Box

namespace Kan

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
variable (kan : Kan Cofibrations.original over)

def lineForward (parameter : context.At (d+1)) (cap : family.At d)
    (capAt : over.apply cap = context.restrict parameter (CubeSub.close false)) : family.At d :=
  kan.compose (Box.emptyLine parameter cap capAt) (Extent.empty_allowed d)

def lineForwardFill (parameter : context.At (d+1)) (cap : family.At d)
    (capAt : over.apply cap = context.restrict parameter (CubeSub.close false)) : family.At (d+1) :=
  kan.cchmFilling.fill (Box.emptyLine parameter cap capAt) (Extent.empty_allowed d)

theorem lineForward_at (parameter : context.At (d+1)) (cap : family.At d)
    (capAt : over.apply cap = context.restrict parameter (CubeSub.close false)) :
    over.apply (kan.lineForward parameter cap capAt) = context.restrict parameter (CubeSub.close true) :=
  kan.atUpper (Box.emptyLine parameter cap capAt) (Extent.empty_allowed d)

theorem lineForwardFill_at (parameter : context.At (d+1)) (cap : family.At d)
    (capAt : over.apply cap = context.restrict parameter (CubeSub.close false)) :
    over.apply (kan.lineForwardFill parameter cap capAt) = parameter :=
  kan.cchmFilling.atParameter (Box.emptyLine parameter cap capAt) (Extent.empty_allowed d)

theorem lineForwardFill_lower (parameter : context.At (d+1)) (cap : family.At d)
    (capAt : over.apply cap = context.restrict parameter (CubeSub.close false)) :
    family.restrict (kan.lineForwardFill parameter cap capAt) (CubeSub.close false) = cap :=
  kan.cchmFilling.lower (Box.emptyLine parameter cap capAt) (Extent.empty_allowed d)

theorem lineForwardFill_upper (parameter : context.At (d+1)) (cap : family.At d)
    (capAt : over.apply cap = context.restrict parameter (CubeSub.close false)) :
    family.restrict (kan.lineForwardFill parameter cap capAt) (CubeSub.close true) =
      kan.lineForward parameter cap capAt :=
  kan.cchmFilling.upper (Box.emptyLine parameter cap capAt) (Extent.empty_allowed d)

theorem lineForward_natural (parameter : context.At (d+1)) (cap : family.At d)
    (capAt : over.apply cap = context.restrict parameter (CubeSub.close false))
    (sub : CubeSub d e)
    (localCapAt : over.apply (family.restrict cap sub) =
      context.restrict (context.restrict parameter sub.lift) (CubeSub.close false)) :
    family.restrict (kan.lineForward parameter cap capAt) sub =
      kan.lineForward (context.restrict parameter sub.lift) (family.restrict cap sub) localCapAt :=
  (kan.natural (Box.emptyLine parameter cap capAt) (Extent.empty_allowed d) sub).trans
    (kan.compose_equal (Box.emptyLine_pull parameter cap capAt sub localCapAt) _ _)

theorem lineForwardFill_natural (parameter : context.At (d+1)) (cap : family.At d)
    (capAt : over.apply cap = context.restrict parameter (CubeSub.close false))
    (sub : CubeSub d e)
    (localCapAt : over.apply (family.restrict cap sub) =
      context.restrict (context.restrict parameter sub.lift) (CubeSub.close false)) :
    family.restrict (kan.lineForwardFill parameter cap capAt) sub.lift =
      kan.lineForwardFill (context.restrict parameter sub.lift) (family.restrict cap sub) localCapAt :=
  (kan.cchmFilling.natural (Box.emptyLine parameter cap capAt) (Extent.empty_allowed d) sub).trans
    (kan.cchmFilling.fill_equal (Box.emptyLine_pull parameter cap capAt sub localCapAt) _ _)

def lineBackward (parameter : context.At (d+1)) (cap : family.At d)
    (capAt : over.apply cap = context.restrict parameter (CubeSub.close true)) : family.At d :=
  kan.lineForward (context.restrict parameter (reverseLineSub d)) cap
    (capAt.trans (restrict_reverseLine_close context parameter false).symm)

def lineBackwardFill (parameter : context.At (d+1)) (cap : family.At d)
    (capAt : over.apply cap = context.restrict parameter (CubeSub.close true)) : family.At (d+1) :=
  family.restrict
    (kan.lineForwardFill (context.restrict parameter (reverseLineSub d)) cap
      (capAt.trans (restrict_reverseLine_close context parameter false).symm))
    (reverseLineSub d)

theorem lineBackward_at (parameter : context.At (d+1)) (cap : family.At d)
    (capAt : over.apply cap = context.restrict parameter (CubeSub.close true)) :
    over.apply (kan.lineBackward parameter cap capAt) = context.restrict parameter (CubeSub.close false) :=
  (kan.lineForward_at _ _ _).trans (restrict_reverseLine_close context parameter true)

theorem lineBackwardFill_at (parameter : context.At (d+1)) (cap : family.At d)
    (capAt : over.apply cap = context.restrict parameter (CubeSub.close true)) :
    over.apply (kan.lineBackwardFill parameter cap capAt) = parameter := by
  unfold lineBackwardFill
  rw [← over.natural, kan.lineForwardFill_at, restrict_reverseLine_twice]

theorem lineBackwardFill_lower (parameter : context.At (d+1)) (cap : family.At d)
    (capAt : over.apply cap = context.restrict parameter (CubeSub.close true)) :
    family.restrict (kan.lineBackwardFill parameter cap capAt) (CubeSub.close false) =
      kan.lineBackward parameter cap capAt :=
  (restrict_reverseLine_close family _ false).trans (kan.lineForwardFill_upper _ _ _)

theorem lineBackwardFill_upper (parameter : context.At (d+1)) (cap : family.At d)
    (capAt : over.apply cap = context.restrict parameter (CubeSub.close true)) :
    family.restrict (kan.lineBackwardFill parameter cap capAt) (CubeSub.close true) = cap :=
  (restrict_reverseLine_close family _ true).trans (kan.lineForwardFill_lower _ _ _)

theorem lineForward_congr {source target : context.At (d+1)} (same : source = target) (cap : family.At d)
    (capAt : over.apply cap = context.restrict source (CubeSub.close false))
    (otherCapAt : over.apply cap = context.restrict target (CubeSub.close false)) :
    kan.lineForward source cap capAt = kan.lineForward target cap otherCapAt := by
  cases same
  rfl

theorem lineForwardFill_congr {source target : context.At (d+1)} (same : source = target) (cap : family.At d)
    (capAt : over.apply cap = context.restrict source (CubeSub.close false))
    (otherCapAt : over.apply cap = context.restrict target (CubeSub.close false)) :
    kan.lineForwardFill source cap capAt = kan.lineForwardFill target cap otherCapAt := by
  cases same
  rfl

theorem lineBackward_natural (parameter : context.At (d+1)) (cap : family.At d)
    (capAt : over.apply cap = context.restrict parameter (CubeSub.close true))
    (sub : CubeSub d e)
    (localCapAt : over.apply (family.restrict cap sub) =
      context.restrict (context.restrict parameter sub.lift) (CubeSub.close true)) :
    family.restrict (kan.lineBackward parameter cap capAt) sub =
      kan.lineBackward (context.restrict parameter sub.lift) (family.restrict cap sub) localCapAt := by
  let lifted : over.apply (family.restrict cap sub) =
      context.restrict (context.restrict (context.restrict parameter (reverseLineSub d)) sub.lift)
        (CubeSub.close false) :=
    localCapAt.trans
      ((restrict_reverseLine_close context (context.restrict parameter sub.lift) false).symm.trans
        (congrArg (fun value => context.restrict value (CubeSub.close false))
          (restrict_reverseLine_lift context parameter sub).symm))
  exact (kan.lineForward_natural _ cap _ sub lifted).trans
    (kan.lineForward_congr (restrict_reverseLine_lift context parameter sub) _ _ _)

theorem lineBackwardFill_natural (parameter : context.At (d+1)) (cap : family.At d)
    (capAt : over.apply cap = context.restrict parameter (CubeSub.close true))
    (sub : CubeSub d e)
    (localCapAt : over.apply (family.restrict cap sub) =
      context.restrict (context.restrict parameter sub.lift) (CubeSub.close true)) :
    family.restrict (kan.lineBackwardFill parameter cap capAt) sub.lift =
      kan.lineBackwardFill (context.restrict parameter sub.lift) (family.restrict cap sub) localCapAt := by
  let lifted : over.apply (family.restrict cap sub) =
      context.restrict (context.restrict (context.restrict parameter (reverseLineSub d)) sub.lift)
        (CubeSub.close false) :=
    localCapAt.trans
      ((restrict_reverseLine_close context (context.restrict parameter sub.lift) false).symm.trans
        (congrArg (fun value => context.restrict value (CubeSub.close false))
          (restrict_reverseLine_lift context parameter sub).symm))
  exact (restrict_reverseLine_lift family _ sub).trans
    (congrArg (fun value => family.restrict value (reverseLineSub e))
      ((kan.lineForwardFill_natural _ cap _ sub lifted).trans
        (kan.lineForwardFill_congr (restrict_reverseLine_lift context parameter sub) _ _ _)))

end Kan

namespace Extent

theorem newest_evaluates (side : Bool) (sub : CubeSub (d+1) e) (active : (newest d side).holds sub)
    (valuation : CCHMGeometry.Literal → Bool) : (sub 0).erase.eval valuation = side := by
  have visible := (newest_holds side sub).mp active
  cases side
  · change (sub 0).neg.erase.holds [] = true at visible
    rw [Dimension.erase_neg, Formula.holds, eval_neg] at visible
    change !((sub 0).erase.eval (fun _ => true)) = true at visible
    have inactive : (sub 0).erase.eval (fun _ => true) = false := by
      cases h : (sub 0).erase.eval (fun _ => true) <;> simp_all
    cases entry : (sub 0).erase.eval valuation
    · rfl
    · have impossible := CCHMGeometry.eval_monotone (sub 0).erase
        (upper := fun _ => true) (fun _ _ => rfl) entry
      rw [inactive] at impossible
      contradiction
  · change (sub 0).erase.holds [] = true at visible
    exact CCHMGeometry.eval_monotone (sub 0).erase (fun _ impossible => Bool.noConfusion impossible) visible

theorem newest_disjoint (sub : CubeSub (d+1) e)
    (zero : (newest d false).holds sub) (one : (newest d true).holds sub) : False :=
  Bool.noConfusion ((newest_evaluates false sub zero (fun _ => false)).symm.trans
    (newest_evaluates true sub one (fun _ => false)))

theorem factor_newest (side : Bool) (sub : CubeSub (d+1) e) (active : (newest d side).holds sub) :
    CubeEquivalent ((CubeSub.close side).thenDo (exteriorMap sub)) sub := by
  intro name valuation
  refine Fin.cases ?_ (fun _ => rfl) name
  cases side
  · exact (newest_evaluates false sub active valuation).symm
  · exact (newest_evaluates true sub active valuation).symm

theorem newest_allowed (d : Nat) (side : Bool) : Cofibrations.original.allows (newest d side) :=
  ⟨.literal 0 side, rfl⟩

end Extent

namespace Wall

def atNewest {family : Presheaf} (line : family.At (d+1)) (side : Bool) :
    Wall family (Extent.newest d side) where
  value sub _ := family.restrict line (exteriorMap sub).lift
  natural sub next _ _ := by
    rw [family.compose, CubeSub.lift_compose, cube_compose]
  congruent same _ _ := family.congruent line ((same.before CubeSub.weaken).lift)

end Wall

/-- A two-wall box over a line constant in the fresh exterior dimension.
    The cap may vary in that dimension. -/
structure TwoWallBox {family : Presheaf.{u}} {context : Presheaf.{v}}
    (over : Map family context) (d : Nat) where
  line : context.At (d+1)
  cap : family.At (d+1)
  capAt : over.apply cap = context.restrict (context.restrict line (CubeSub.close false)) CubeSub.weaken
  walls : Bool → family.At (d+1)
  wallAt : ∀ side, over.apply (walls side) = line
  wallLower : ∀ side, family.restrict (walls side) (CubeSub.close false) =
    family.restrict cap (CubeSub.close side)

namespace TwoWallBox

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
variable (input : TwoWallBox over d)

def side : Wall family ((Extent.newest d false).union (Extent.newest d true)) :=
  @Wall.union _ _ _ _ (Wall.atNewest (input.walls false) false) (Wall.atNewest (input.walls true) true)
    (fun {_} sub => Extent.newestDecidable false sub)
    (fun sub zero one => (Extent.newest_disjoint sub zero one).elim)

theorem side_zero (sub : CubeSub (d+1) e) (active : (Extent.newest d false).holds sub) :
    input.side.value sub (.inl active) = family.restrict (input.walls false) (exteriorMap sub).lift := by
  letI {e} (next : CubeSub (d+1) e) := Extent.newestDecidable false next
  exact Wall.union_left (Wall.atNewest (input.walls false) false) (Wall.atNewest (input.walls true) true)
    (fun sub zero one => (Extent.newest_disjoint sub zero one).elim) sub active

theorem side_one (sub : CubeSub (d+1) e) (active : (Extent.newest d true).holds sub) :
    input.side.value sub (.inr active) = family.restrict (input.walls true) (exteriorMap sub).lift := by
  letI {e} (next : CubeSub (d+1) e) := Extent.newestDecidable false next
  exact Wall.union_right (Wall.atNewest (input.walls false) false) (Wall.atNewest (input.walls true) true)
    (fun sub zero one => (Extent.newest_disjoint sub zero one).elim) sub active

private theorem restrict_wall_lower (side : Bool) (sub : CubeSub (d+1) e)
    (active : (Extent.newest d side).holds sub) :
    family.restrict (family.restrict (input.walls side) (exteriorMap sub).lift) (CubeSub.close false) =
      family.restrict input.cap sub := by
  rw [← Box.end_restrict, input.wallLower, family.compose]
  exact family.congruent input.cap (Extent.factor_newest side sub active)

def box : Box over (d+1) where
  parameter := context.restrict input.line CubeSub.weaken.lift
  extent := (Extent.newest d false).union (Extent.newest d true)
  cap := input.cap
  side := input.side
  capAt := input.capAt.trans (Box.end_restrict input.line CubeSub.weaken false)
  sideAt sub active := by
    rw [context.compose, CubeSub.lift_compose]
    rcases active with zero | one
    · rw [input.side_zero sub zero, ← over.natural, input.wallAt false]
    · rw [input.side_one sub one, ← over.natural, input.wallAt true]
  lower sub active := by
    change family.restrict (input.side.value sub active) (CubeSub.close false) = _
    rcases active with zero | one
    · rw [input.side_zero sub zero]
      exact input.restrict_wall_lower false sub zero
    · rw [input.side_one sub one]
      exact input.restrict_wall_lower true sub one

theorem allowed : Cofibrations.original.allows input.box.extent :=
  Cofibrations.original.union (Extent.newest_allowed d false) (Extent.newest_allowed d true)

def pull (sub : CubeSub d e) : TwoWallBox over e where
  line := context.restrict input.line sub.lift
  cap := family.restrict input.cap sub.lift
  capAt := by
    rw [← over.natural, input.capAt, restrict_weaken_lift, Box.end_restrict]
  walls side := family.restrict (input.walls side) sub.lift
  wallAt side := by
    rw [← over.natural, input.wallAt]
  wallLower side := by
    rw [← Box.end_restrict, input.wallLower, Box.end_restrict]

theorem box_pull (sub : CubeSub d e) : input.box.pull sub.lift = (input.pull sub).box := by
  apply Box.ext_components
  · change context.restrict (context.restrict input.line CubeSub.weaken.lift) sub.lift.lift =
      context.restrict (context.restrict input.line sub.lift) CubeSub.weaken.lift
    rw [context.compose, context.compose, CubeSub.lift_compose, CubeSub.lift_compose, weaken_lift]
  · apply Extent.ext_holds
    intro f next
    exact or_congr ((Extent.newest_holds _ _).trans (Extent.newest_holds _ _).symm)
      ((Extent.newest_holds _ _).trans (Extent.newest_holds _ _).symm)
  · rfl
  · intro f next before after
    rcases before with zero | one
    · have active : (Extent.newest e false).holds next :=
        (Extent.newest_holds false next).mpr ((Extent.newest_holds false (sub.lift.thenDo next)).mp zero)
      change input.side.value (sub.lift.thenDo next) (.inl zero) = (input.pull sub).side.value next after
      rw [input.side_zero _ zero, (input.pull sub).side_zero next active]
      change family.restrict (input.walls false) (exteriorMap (sub.lift.thenDo next)).lift =
        family.restrict (family.restrict (input.walls false) sub.lift) (exteriorMap next).lift
      rw [family.compose, CubeSub.lift_compose, exteriorMap_lift]
    · have active : (Extent.newest e true).holds next :=
        (Extent.newest_holds true next).mpr ((Extent.newest_holds true (sub.lift.thenDo next)).mp one)
      change input.side.value (sub.lift.thenDo next) (.inr one) = (input.pull sub).side.value next after
      rw [input.side_one _ one, (input.pull sub).side_one next active]
      change family.restrict (input.walls true) (exteriorMap (sub.lift.thenDo next)).lift =
        family.restrict (family.restrict (input.walls true) sub.lift) (exteriorMap next).lift
      rw [family.compose, CubeSub.lift_compose, exteriorMap_lift]

theorem eq_fields {left right : TwoWallBox over d} (lines : left.line = right.line)
    (caps : left.cap = right.cap) (walls : ∀ side, left.walls side = right.walls side) : left = right := by
  cases left
  cases right
  simp only [TwoWallBox.mk.injEq]
  exact ⟨lines, caps, funext walls⟩

variable (kan : Kan Cofibrations.original over)

def fill : family.At ((d+1)+1) := kan.cchmFilling.fill input.box input.allowed

theorem fill_at : over.apply (input.fill kan) = context.restrict input.line CubeSub.weaken.lift :=
  kan.cchmFilling.atParameter input.box input.allowed

theorem fill_lower : family.restrict (input.fill kan) (CubeSub.close false) = input.cap :=
  kan.cchmFilling.lower input.box input.allowed

theorem fill_wall (side : Bool) :
    family.restrict (input.fill kan) (CubeSub.close side).lift = input.walls side := by
  cases side
  · let active := Extent.newest_close_active d false
    refine (kan.cchmFilling.onSide input.box input.allowed (CubeSub.close false) (.inl active)).trans ?_
    change input.side.value (CubeSub.close false) (.inl active) = input.walls false
    rw [input.side_zero _ active]
    change family.restrict (input.walls false) (CubeSub.identity : CubeSub d d).lift = _
    rw [cube_lift_identity, family.identity]
  · let active := Extent.newest_close_active d true
    refine (kan.cchmFilling.onSide input.box input.allowed (CubeSub.close true) (.inr active)).trans ?_
    change input.side.value (CubeSub.close true) (.inr active) = input.walls true
    rw [input.side_one _ active]
    change family.restrict (input.walls true) (CubeSub.identity : CubeSub d d).lift = _
    rw [cube_lift_identity, family.identity]

theorem fill_natural (sub : CubeSub d e) :
    family.restrict (input.fill kan) sub.lift.lift = (input.pull sub).fill kan :=
  (kan.cchmFilling.natural input.box input.allowed sub.lift).trans
    (kan.cchmFilling.fill_equal (input.box_pull sub) _ _)

end TwoWallBox

namespace Kan

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
variable (kan : Kan Cofibrations.original over)

theorem lineForwardFill_cap_congr (parameter : context.At (d+1)) {cap next : family.At d}
    (same : cap = next) (capAt : over.apply cap = context.restrict parameter (CubeSub.close false))
    (nextAt : over.apply next = context.restrict parameter (CubeSub.close false)) :
    kan.lineForwardFill parameter cap capAt = kan.lineForwardFill parameter next nextAt := by
  cases same
  rfl

def lineCentreBox (parameter : context.At (d+1)) (target : family.At d)
    (targetAt : over.apply target = context.restrict parameter (CubeSub.close true)) : TwoWallBox over d where
  line := parameter
  cap := family.restrict (kan.lineBackward parameter target targetAt) CubeSub.weaken
  capAt := (over.natural _ _).symm.trans
    (congrArg (fun value => context.restrict value CubeSub.weaken)
      (kan.lineBackward_at parameter target targetAt))
  walls side := if side then
    kan.lineForwardFill parameter (kan.lineBackward parameter target targetAt)
      (kan.lineBackward_at parameter target targetAt)
    else kan.lineBackwardFill parameter target targetAt
  wallAt side := by
    cases side
    · exact kan.lineBackwardFill_at parameter target targetAt
    · exact kan.lineForwardFill_at _ _ _
  wallLower side := by
    cases side
    · exact (kan.lineBackwardFill_lower parameter target targetAt).trans
        (restrict_weaken_close family _ false).symm
    · exact (kan.lineForwardFill_lower _ _ _).trans
        (restrict_weaken_close family _ true).symm

theorem lineCentreBox_pull (parameter : context.At (d+1)) (target : family.At d)
    (targetAt : over.apply target = context.restrict parameter (CubeSub.close true))
    (sub : CubeSub d e) (targetLocal : over.apply (family.restrict target sub) =
      context.restrict (context.restrict parameter sub.lift) (CubeSub.close true)) :
    (kan.lineCentreBox parameter target targetAt).pull sub =
      kan.lineCentreBox (context.restrict parameter sub.lift) (family.restrict target sub) targetLocal := by
  apply TwoWallBox.eq_fields
  · rfl
  · exact (restrict_weaken_lift family _ sub).trans
      (congrArg (fun value => family.restrict value CubeSub.weaken)
        (kan.lineBackward_natural parameter target targetAt sub targetLocal))
  · intro side
    cases side
    · exact kan.lineBackwardFill_natural parameter target targetAt sub targetLocal
    · have lowerAt : over.apply (family.restrict (kan.lineBackward parameter target targetAt) sub) =
          context.restrict (context.restrict parameter sub.lift) (CubeSub.close false) :=
        (over.natural _ _).symm.trans
          ((congrArg (fun value => context.restrict value sub) (kan.lineBackward_at parameter target targetAt)).trans
            (Box.end_restrict parameter sub false))
      exact (kan.lineForwardFill_natural parameter _ _ sub lowerAt).trans
        (kan.lineForwardFill_cap_congr _ (kan.lineBackward_natural parameter target targetAt sub targetLocal) _ _)

/-- The centre's path from the given upper value to the image of its
    chosen backward transport (the upper edge of CCHM's theta-zero). -/
def lineCentrePath (parameter : context.At (d+1)) (target : family.At d)
    (targetAt : over.apply target = context.restrict parameter (CubeSub.close true)) : family.At (d+1) :=
  family.restrict ((kan.lineCentreBox parameter target targetAt).fill kan) (CubeSub.close true)

theorem lineCentrePath_at (parameter : context.At (d+1)) (target : family.At d)
    (targetAt : over.apply target = context.restrict parameter (CubeSub.close true)) :
    over.apply (kan.lineCentrePath parameter target targetAt) =
      context.restrict (context.restrict parameter (CubeSub.close true)) CubeSub.weaken :=
  (over.natural _ _).symm.trans ((congrArg (fun value => context.restrict value (CubeSub.close true))
    ((kan.lineCentreBox parameter target targetAt).fill_at kan)).trans
      (Box.end_restrict parameter CubeSub.weaken true).symm)

theorem lineCentrePath_lower (parameter : context.At (d+1)) (target : family.At d)
    (targetAt : over.apply target = context.restrict parameter (CubeSub.close true)) :
    family.restrict (kan.lineCentrePath parameter target targetAt) (CubeSub.close false) = target := by
  unfold lineCentrePath
  exact (Box.end_restrict _ (CubeSub.close false) true).trans
    ((congrArg (fun value => family.restrict value (CubeSub.close true))
      ((kan.lineCentreBox parameter target targetAt).fill_wall kan false)).trans
        (kan.lineBackwardFill_upper parameter target targetAt))

theorem lineCentrePath_upper (parameter : context.At (d+1)) (target : family.At d)
    (targetAt : over.apply target = context.restrict parameter (CubeSub.close true)) :
    family.restrict (kan.lineCentrePath parameter target targetAt) (CubeSub.close true) =
      kan.lineForward parameter (kan.lineBackward parameter target targetAt) (kan.lineBackward_at _ _ _) := by
  unfold lineCentrePath
  exact (Box.end_restrict _ (CubeSub.close true) true).trans
    ((congrArg (fun value => family.restrict value (CubeSub.close true))
      ((kan.lineCentreBox parameter target targetAt).fill_wall kan true)).trans
        (kan.lineForwardFill_upper _ _ _))

theorem lineCentrePath_natural (parameter : context.At (d+1)) (target : family.At d)
    (targetAt : over.apply target = context.restrict parameter (CubeSub.close true))
    (sub : CubeSub d e) (targetLocal : over.apply (family.restrict target sub) =
      context.restrict (context.restrict parameter sub.lift) (CubeSub.close true)) :
    family.restrict (kan.lineCentrePath parameter target targetAt) sub.lift =
      kan.lineCentrePath (context.restrict parameter sub.lift) (family.restrict target sub) targetLocal := by
  unfold lineCentrePath
  rw [Box.end_restrict, TwoWallBox.fill_natural, kan.lineCentreBox_pull parameter target targetAt sub targetLocal]

end Kan

/-- A point of the fibre of forward transport, with an actual path
    from its prescribed upper target to the transported lower value. -/
structure LineFibrePoint {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
    (kan : Kan Cofibrations.original over) (parameter : context.At (d+1)) (target : family.At d) where
  source : family.At d
  sourceAt : over.apply source = context.restrict parameter (CubeSub.close false)
  path : family.At (d+1)
  pathAt : over.apply path = context.restrict (context.restrict parameter (CubeSub.close true)) CubeSub.weaken
  lower : family.restrict path (CubeSub.close false) = target
  upper : family.restrict path (CubeSub.close true) = kan.lineForward parameter source sourceAt

namespace LineFibrePoint

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
variable {kan : Kan Cofibrations.original over} {parameter : context.At (d+1)} {target : family.At d}
variable (point : LineFibrePoint kan parameter target)

def pull (sub : CubeSub d e) :
    LineFibrePoint kan (context.restrict parameter sub.lift) (family.restrict target sub) where
  source := family.restrict point.source sub
  sourceAt := (over.natural _ _).symm.trans ((congrArg (fun value => context.restrict value sub)
    point.sourceAt).trans (Box.end_restrict parameter sub false))
  path := family.restrict point.path sub.lift
  pathAt := by rw [← over.natural, point.pathAt, restrict_weaken_lift, Box.end_restrict]
  lower := by rw [← Box.end_restrict, point.lower]
  upper :=
    (Box.end_restrict point.path sub true).symm.trans
      ((congrArg (fun value => family.restrict value sub) point.upper).trans
        (kan.lineForward_natural parameter point.source point.sourceAt sub _))

end LineFibrePoint

namespace Kan

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
variable (kan : Kan Cofibrations.original over)
variable {parameter : context.At (d+1)} {target : family.At d}

def lineFibreCentre (targetAt : over.apply target = context.restrict parameter (CubeSub.close true)) :
    LineFibrePoint kan parameter target where
  source := kan.lineBackward parameter target targetAt
  sourceAt := kan.lineBackward_at parameter target targetAt
  path := kan.lineCentrePath parameter target targetAt
  pathAt := kan.lineCentrePath_at parameter target targetAt
  lower := kan.lineCentrePath_lower parameter target targetAt
  upper := kan.lineCentrePath_upper parameter target targetAt

def lineReverseBox (targetAt : over.apply target = context.restrict parameter (CubeSub.close true))
    (point : LineFibrePoint kan parameter target) : TwoWallBox over d where
  line := context.restrict parameter (reverseLineSub d)
  cap := point.path
  capAt := point.pathAt.trans (congrArg (fun value => context.restrict value CubeSub.weaken)
    (restrict_reverseLine_close context parameter false).symm)
  walls side := family.restrict (if side then kan.lineForwardFill parameter point.source point.sourceAt
    else kan.lineBackwardFill parameter target targetAt) (reverseLineSub d)
  wallAt side := by
    rw [← over.natural]
    cases side
    · exact congrArg (fun value => context.restrict value (reverseLineSub d))
        (kan.lineBackwardFill_at parameter target targetAt)
    · exact congrArg (fun value => context.restrict value (reverseLineSub d))
        (kan.lineForwardFill_at parameter point.source point.sourceAt)
  wallLower side := by
    rw [restrict_reverseLine_close]
    cases side
    · exact (kan.lineBackwardFill_upper parameter target targetAt).trans point.lower.symm
    · exact (kan.lineForwardFill_upper parameter point.source point.sourceAt).trans point.upper.symm

theorem lineReverseBox_pull (targetAt : over.apply target = context.restrict parameter (CubeSub.close true))
    (point : LineFibrePoint kan parameter target) (sub : CubeSub d e)
    (localAt : over.apply (family.restrict target sub) =
      context.restrict (context.restrict parameter sub.lift) (CubeSub.close true)) :
    (kan.lineReverseBox targetAt point).pull sub = kan.lineReverseBox localAt (point.pull sub) := by
  apply TwoWallBox.eq_fields
  · exact restrict_reverseLine_lift context parameter sub
  · rfl
  · intro side
    cases side
    · exact (restrict_reverseLine_lift family _ sub).trans
        (congrArg (fun value => family.restrict value (reverseLineSub e))
          (kan.lineBackwardFill_natural parameter target targetAt sub localAt))
    · exact (restrict_reverseLine_lift family _ sub).trans
        (congrArg (fun value => family.restrict value (reverseLineSub e))
          (kan.lineForwardFill_natural parameter point.source point.sourceAt sub (point.pull sub).sourceAt))

/-- The backwards two-wall filling of the fibre point, written in the
    original orientation (CCHM's theta-one). -/
def lineReverseSquare (targetAt : over.apply target = context.restrict parameter (CubeSub.close true))
    (point : LineFibrePoint kan parameter target) : family.At ((d+1)+1) :=
  family.restrict ((kan.lineReverseBox targetAt point).fill kan) (reverseLineSub (d+1))

theorem lineReverseSquare_at (targetAt : over.apply target = context.restrict parameter (CubeSub.close true))
    (point : LineFibrePoint kan parameter target) :
    over.apply (kan.lineReverseSquare targetAt point) = context.restrict parameter CubeSub.weaken.lift := by
  unfold lineReverseSquare
  rw [← over.natural, TwoWallBox.fill_at]
  have same := restrict_reverseLine_lift context parameter (CubeSub.weaken : CubeSub d (d+1))
  exact (congrArg (fun value => context.restrict value (reverseLineSub (d+1))) same).trans
    (restrict_reverseLine_twice context _)

theorem lineReverseSquare_upper (targetAt : over.apply target = context.restrict parameter (CubeSub.close true))
    (point : LineFibrePoint kan parameter target) :
    family.restrict (kan.lineReverseSquare targetAt point) (CubeSub.close true) = point.path :=
  (restrict_reverseLine_close family _ true).trans ((kan.lineReverseBox targetAt point).fill_lower kan)

theorem lineReverseSquare_wall (targetAt : over.apply target = context.restrict parameter (CubeSub.close true))
    (point : LineFibrePoint kan parameter target) (side : Bool) :
    family.restrict (kan.lineReverseSquare targetAt point) (CubeSub.close side).lift =
      if side then kan.lineForwardFill parameter point.source point.sourceAt
      else kan.lineBackwardFill parameter target targetAt := by
  unfold lineReverseSquare
  rw [restrict_reverseLine_lift, (kan.lineReverseBox targetAt point).fill_wall]
  exact restrict_reverseLine_twice family _

theorem lineReverseSquare_natural (targetAt : over.apply target = context.restrict parameter (CubeSub.close true))
    (point : LineFibrePoint kan parameter target) (sub : CubeSub d e)
    (localAt : over.apply (family.restrict target sub) =
      context.restrict (context.restrict parameter sub.lift) (CubeSub.close true)) :
    family.restrict (kan.lineReverseSquare targetAt point) sub.lift.lift =
      kan.lineReverseSquare localAt (point.pull sub) := by
  unfold lineReverseSquare
  rw [restrict_reverseLine_lift, TwoWallBox.fill_natural, kan.lineReverseBox_pull targetAt point sub localAt]

end Kan

namespace SquareAxes

abbrev dropK (d : Nat) : CubeSub (d+1) ((d+1)+1) := CubeSub.weaken
abbrev dropJ (d : Nat) : CubeSub (d+1) ((d+1)+1) := (CubeSub.weaken : CubeSub d (d+1)).lift
abbrev dropBoth (d : Nat) : CubeSub d ((d+1)+1) := CubeSub.weaken.thenDo (dropK d)
abbrev closeJ (d : Nat) (side : Bool) : CubeSub ((d+1)+1) (d+1) :=
  (CubeSub.close side : CubeSub (d+1) d).lift

abbrev onK (d : Nat) (side : Bool) := Extent.newest (d+1) side
abbrev onJ (d : Nat) (side : Bool) := (Extent.newest d side).pull (dropK d)
abbrev kBoundary (d : Nat) := (onK d false).union (onK d true)
abbrev jBoundary (d : Nat) := (onJ d false).union (onJ d true)

theorem dropJ_close (d : Nat) (side : Bool) :
    (dropJ d).thenDo (closeJ d side) = CubeSub.identity := by
  unfold dropJ closeJ
  rw [CubeSub.lift_compose, weaken_close, cube_lift_identity]

theorem dropBoth_other (d : Nat) :
    (CubeSub.weaken : CubeSub d (d+1)).thenDo (dropJ d) = dropBoth d :=
  weaken_lift (CubeSub.weaken : CubeSub d (d+1))

theorem dropJ_lift (sub : CubeSub d e) :
    (dropJ d).thenDo sub.lift.lift = sub.lift.thenDo (dropJ e) := by
  unfold dropJ
  rw [CubeSub.lift_compose, CubeSub.lift_compose, weaken_lift]

theorem onJ_close (d : Nat) (side : Bool) : (onJ d side).holds (closeJ d side) := by
  change (Extent.newest d side).holds (CubeSub.weaken.thenDo (CubeSub.close side).lift)
  rw [weaken_lift]
  cases side <;> rfl

theorem k_to_newest (side : Bool) (sub : CubeSub ((d+1)+1) e) (active : (onK d side).holds sub) :
    (Extent.newest d side).holds ((dropJ d).thenDo sub) :=
  (Extent.newest_holds _ _).mpr ((Extent.newest_holds _ _).mp active)

theorem factorJ (side : Bool) (sub : CubeSub ((d+1)+1) e) (active : (onJ d side).holds sub) :
    CubeEquivalent ((closeJ d side).thenDo ((dropJ d).thenDo sub)) sub := by
  intro name valuation
  refine Fin.cases rfl (fun old => ?_) name
  refine Fin.cases ?_ (fun _ => rfl) old
  have value := Extent.newest_evaluates side ((dropK d).thenDo sub) active valuation
  cases side
  · exact value.symm
  · exact value.symm

end SquareAxes

namespace Wall

def alongProjection {family : Presheaf} (line : family.At (d+1))
    (projection : CubeSub d n) (extent : Extent n) : Wall family extent where
  value sub _ := family.restrict line (projection.thenDo sub).lift
  natural sub next _ _ := by rw [family.compose, CubeSub.lift_compose, cube_compose]
  congruent same _ _ := family.congruent line ((same.before projection).lift)

end Wall

open SquareAxes

/-- Four specified walls of one open box. The two exterior dimensions
    are k (newest) and j; the composition direction is fresh inside them. -/
structure FourWallBox {family : Presheaf.{u}} {context : Presheaf.{v}}
    (over : Map family context) (d : Nat) where
  line : context.At (d+1)
  cap : family.At ((d+1)+1)
  capAt : over.apply cap = context.restrict (context.restrict line (CubeSub.close false)) (dropBoth d)
  wallsK : Bool → family.At ((d+1)+1)
  wallsJ : Bool → family.At ((d+1)+1)
  wallKAt : ∀ side, over.apply (wallsK side) = context.restrict line CubeSub.weaken.lift
  wallJAt : ∀ side, over.apply (wallsJ side) = context.restrict line CubeSub.weaken.lift
  wallKLower : ∀ side, family.restrict (wallsK side) (CubeSub.close false) =
    family.restrict cap (CubeSub.close side)
  wallJLower : ∀ side, family.restrict (wallsJ side) (CubeSub.close false) =
    family.restrict cap (closeJ d side)
  corners : ∀ k j, family.restrict (wallsK k) (CubeSub.close j).lift =
    family.restrict (wallsJ j) (CubeSub.close k).lift

namespace FourWallBox

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
variable (input : FourWallBox over d)

def kSide : Wall family (kBoundary d) :=
  @Wall.union _ _ _ _ (Wall.alongProjection (input.wallsK false) (dropK d) (onK d false))
    (Wall.alongProjection (input.wallsK true) (dropK d) (onK d true))
    (fun {_} sub => Extent.newestDecidable false sub)
    (fun sub zero one => (Extent.newest_disjoint sub zero one).elim)

def jSide : Wall family (jBoundary d) :=
  @Wall.union _ _ _ _ (Wall.alongProjection (input.wallsJ false) (dropJ d) (onJ d false))
    (Wall.alongProjection (input.wallsJ true) (dropJ d) (onJ d true))
    (fun {_} sub => Extent.newestDecidable false ((dropK d).thenDo sub))
    (fun sub zero one => (Extent.newest_disjoint ((dropK d).thenDo sub) zero one).elim)

theorem kSide_value (side : Bool) (sub : CubeSub ((d+1)+1) e)
    (active : (onK d side).holds sub) (visible : (kBoundary d).holds sub) :
    input.kSide.value sub visible = family.restrict (input.wallsK side) ((dropK d).thenDo sub).lift := by
  letI {f} (next : CubeSub ((d+1)+1) f) := Extent.newestDecidable false next
  cases side
  · exact Wall.union_left _ _ (fun sub zero one => (Extent.newest_disjoint sub zero one).elim) sub active
  · exact Wall.union_right _ _ (fun sub zero one => (Extent.newest_disjoint sub zero one).elim) sub active

theorem jSide_value (side : Bool) (sub : CubeSub ((d+1)+1) e)
    (active : (onJ d side).holds sub) (visible : (jBoundary d).holds sub) :
    input.jSide.value sub visible = family.restrict (input.wallsJ side) ((dropJ d).thenDo sub).lift := by
  letI {f} (next : CubeSub ((d+1)+1) f) := Extent.newestDecidable false ((dropK d).thenDo next)
  cases side
  · exact Wall.union_left _ _
      (fun sub zero one => (Extent.newest_disjoint ((dropK d).thenDo sub) zero one).elim) sub active
  · exact Wall.union_right _ _
      (fun sub zero one => (Extent.newest_disjoint ((dropK d).thenDo sub) zero one).elim) sub active

private theorem wall_factor (line : family.At ((d+1)+1)) (side : Bool)
    (sub : CubeSub (d+1) e) (active : (Extent.newest d side).holds sub) :
    family.restrict line sub.lift =
      family.restrict (family.restrict line (CubeSub.close side).lift) (exteriorMap sub).lift := by
  rw [family.compose, CubeSub.lift_compose]
  exact family.congruent line (Extent.factor_newest side sub active).symm.lift

private theorem chosen_corners (sub : CubeSub ((d+1)+1) e) (k j : Bool)
    (onThisK : (onK d k).holds sub) (onThisJ : (onJ d j).holds sub) :
    family.restrict (input.wallsK k) ((dropK d).thenDo sub).lift =
      family.restrict (input.wallsJ j) ((dropJ d).thenDo sub).lift := by
  refine (wall_factor (input.wallsK k) j ((dropK d).thenDo sub) onThisJ).trans ?_
  refine (congrArg
    (fun value => family.restrict value (exteriorMap ((dropK d).thenDo sub)).lift)
    (input.corners k j)).trans ?_
  have same : exteriorMap ((dropK d).thenDo sub) = exteriorMap ((dropJ d).thenDo sub) := by
    change CubeSub.weaken.thenDo ((dropK d).thenDo sub) =
      CubeSub.weaken.thenDo ((dropJ d).thenDo sub)
    rw [← cube_compose, ← cube_compose, dropBoth_other]
  rw [same]
  exact (wall_factor (input.wallsJ j) k ((dropJ d).thenDo sub) (k_to_newest k sub onThisK)).symm

private theorem sides_agree (sub : CubeSub ((d+1)+1) e)
    (onThisK : (kBoundary d).holds sub) (onThisJ : (jBoundary d).holds sub) :
    input.kSide.value sub onThisK = input.jSide.value sub onThisJ := by
  rcases onThisK with zero | one <;> rcases onThisJ with jZero | jOne
  · exact (input.kSide_value false sub zero _).trans
      ((input.chosen_corners sub false false zero jZero).trans (input.jSide_value false sub jZero _).symm)
  · exact (input.kSide_value false sub zero _).trans
      ((input.chosen_corners sub false true zero jOne).trans (input.jSide_value true sub jOne _).symm)
  · exact (input.kSide_value true sub one _).trans
      ((input.chosen_corners sub true false one jZero).trans (input.jSide_value false sub jZero _).symm)
  · exact (input.kSide_value true sub one _).trans
      ((input.chosen_corners sub true true one jOne).trans (input.jSide_value true sub jOne _).symm)

private def decidableK (sub : CubeSub ((d+1)+1) e) : Decidable ((kBoundary d).holds sub) :=
  @instDecidableOr _ _ (Extent.newestDecidable false sub) (Extent.newestDecidable true sub)

def side : Wall family ((kBoundary d).union (jBoundary d)) :=
  @Wall.union _ _ _ _ input.kSide input.jSide (fun {_} sub => decidableK sub) input.sides_agree

theorem side_k (side : Bool) (sub : CubeSub ((d+1)+1) e) (active : (onK d side).holds sub)
    (visible : ((kBoundary d).union (jBoundary d)).holds sub) :
    input.side.value sub visible = family.restrict (input.wallsK side) ((dropK d).thenDo sub).lift := by
  letI {f} (next : CubeSub ((d+1)+1) f) := decidableK next
  cases side
  · exact (Wall.union_left input.kSide input.jSide input.sides_agree sub (.inl active)).trans
      (input.kSide_value false sub active _)
  · exact (Wall.union_left input.kSide input.jSide input.sides_agree sub (.inr active)).trans
      (input.kSide_value true sub active _)

theorem side_j (side : Bool) (sub : CubeSub ((d+1)+1) e) (active : (onJ d side).holds sub)
    (visible : ((kBoundary d).union (jBoundary d)).holds sub) :
    input.side.value sub visible = family.restrict (input.wallsJ side) ((dropJ d).thenDo sub).lift := by
  letI {f} (next : CubeSub ((d+1)+1) f) := decidableK next
  cases side
  · exact (Wall.union_right input.kSide input.jSide input.sides_agree sub (.inl active)).trans
      (input.jSide_value false sub active _)
  · exact (Wall.union_right input.kSide input.jSide input.sides_agree sub (.inr active)).trans
      (input.jSide_value true sub active _)

private theorem sideK_at (side : Bool) (sub : CubeSub ((d+1)+1) e) :
    over.apply (family.restrict (input.wallsK side) ((dropK d).thenDo sub).lift) =
      context.restrict (context.restrict input.line (dropBoth d).lift) sub.lift := by
  rw [← over.natural, input.wallKAt, context.compose, context.compose,
    CubeSub.lift_compose, CubeSub.lift_compose, ← cube_compose]

private theorem sideJ_at (side : Bool) (sub : CubeSub ((d+1)+1) e) :
    over.apply (family.restrict (input.wallsJ side) ((dropJ d).thenDo sub).lift) =
      context.restrict (context.restrict input.line (dropBoth d).lift) sub.lift := by
  rw [← over.natural, input.wallJAt, context.compose, context.compose,
    CubeSub.lift_compose, CubeSub.lift_compose, ← cube_compose, dropBoth_other]

private theorem sideK_lower (side : Bool) (sub : CubeSub ((d+1)+1) e)
    (active : (onK d side).holds sub) :
    family.restrict (family.restrict (input.wallsK side) ((dropK d).thenDo sub).lift) (CubeSub.close false) =
      family.restrict input.cap sub := by
  rw [← Box.end_restrict, input.wallKLower, family.compose]
  exact family.congruent input.cap (Extent.factor_newest side sub active)

private theorem sideJ_lower (side : Bool) (sub : CubeSub ((d+1)+1) e)
    (active : (onJ d side).holds sub) :
    family.restrict (family.restrict (input.wallsJ side) ((dropJ d).thenDo sub).lift) (CubeSub.close false) =
      family.restrict input.cap sub := by
  rw [← Box.end_restrict, input.wallJLower, family.compose]
  exact family.congruent input.cap (factorJ side sub active)

def box : Box over ((d+1)+1) where
  parameter := context.restrict input.line (dropBoth d).lift
  extent := (kBoundary d).union (jBoundary d)
  cap := input.cap
  side := input.side
  capAt := input.capAt.trans (Box.end_restrict input.line (dropBoth d) false)
  sideAt sub active := by
    change over.apply (input.side.value sub active) = _
    rcases active with (zero | one) | (zero | one)
    · rw [input.side_k false sub zero]; exact input.sideK_at false sub
    · rw [input.side_k true sub one]; exact input.sideK_at true sub
    · rw [input.side_j false sub zero]; exact input.sideJ_at false sub
    · rw [input.side_j true sub one]; exact input.sideJ_at true sub
  lower sub active := by
    change family.restrict (input.side.value sub active) (CubeSub.close false) = _
    rcases active with (zero | one) | (zero | one)
    · rw [input.side_k false sub zero]; exact input.sideK_lower false sub zero
    · rw [input.side_k true sub one]; exact input.sideK_lower true sub one
    · rw [input.side_j false sub zero]; exact input.sideJ_lower false sub zero
    · rw [input.side_j true sub one]; exact input.sideJ_lower true sub one

theorem allowed : Cofibrations.original.allows input.box.extent :=
  Cofibrations.original.union
    (Cofibrations.original.union (Extent.newest_allowed (d+1) false) (Extent.newest_allowed (d+1) true))
    (Cofibrations.original.union (Cofibrations.original.pull (Extent.newest_allowed d false) (dropK d))
      (Cofibrations.original.pull (Extent.newest_allowed d true) (dropK d)))

end FourWallBox
end NatCubical.Glue.Sections
