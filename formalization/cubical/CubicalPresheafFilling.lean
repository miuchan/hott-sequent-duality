import CubicalGluePreservation

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub Dimension)
open CCHMGeometry (Formula eval_neg eval_subst)

theorem CubeEquivalent.symm {first next : CubeSub d e} (same : CubeEquivalent first next) :
    CubeEquivalent next first := fun name valuation => (same name valuation).symm

namespace Connection

def meetAt (parameter : Dimension d) : CubeSub (d+1) (d+1) :=
  Fin.cases (.meet (.literal 0 true) (parameter.subst CubeSub.weaken))
    (fun name => .literal name.succ true)

def diagonal (d : Nat) : CubeSub (d+1) ((d+1)+1) :=
  CubeSub.weaken.lift.thenDo (meetAt (.literal 0 true))

theorem weaken_meetAt (parameter : Dimension d) : CubeSub.weaken.thenDo (meetAt parameter) = CubeSub.weaken := rfl

theorem meetAt_lift (parameter : Dimension d) (sub : CubeSub d e) :
    (meetAt parameter).thenDo sub.lift = sub.lift.thenDo (meetAt (parameter.subst sub)) := by
  funext name
  refine Fin.cases ?_ (fun old => ?_) name
  · change Dimension.meet (.literal 0 true) ((parameter.subst CubeSub.weaken).subst sub.lift) =
      Dimension.meet (.literal 0 true) ((parameter.subst sub).subst CubeSub.weaken)
    rw [Dimension.subst_compose, weaken_lift, Dimension.subst_compose]
  · change (sub old).subst CubeSub.weaken = ((sub old).subst CubeSub.weaken).subst (meetAt (parameter.subst sub))
    rw [Dimension.subst_compose, weaken_meetAt]

theorem diagonal_lift (sub : CubeSub d e) :
    (diagonal d).thenDo sub.lift.lift = sub.lift.thenDo (diagonal e) := by
  unfold diagonal
  rw [cube_compose, meetAt_lift, ← cube_compose, CubeSub.lift_compose,
    weaken_lift, ← CubeSub.lift_compose, cube_compose]
  rfl

theorem diagonal_at (sub : CubeSub (d+1) e) :
    (diagonal d).thenDo sub.lift = (exteriorMap sub).lift.thenDo (meetAt (sub 0)) := by
  unfold diagonal
  rw [cube_compose, meetAt_lift, ← cube_compose, CubeSub.lift_compose]
  rfl

theorem meetAt_lower (parameter : Dimension d) :
    CubeEquivalent ((meetAt parameter).thenDo (CubeSub.close false)) (CubeSub.close false) := by
  intro name valuation
  refine Fin.cases ?_ (fun _ => rfl) name
  rfl

private theorem dimension_zero (parameter : Dimension d)
    (active : (parameter.signed false).erase.holds [] = true) (valuation : CCHMGeometry.Literal → Bool) :
    parameter.erase.eval valuation = false := by
  have top : parameter.erase.eval (fun _ => true) = false := by
    change parameter.neg.erase.holds [] = true at active
    rw [Dimension.erase_neg, Formula.holds, eval_neg] at active
    change !(parameter.erase.eval (fun _ => true)) = true at active
    cases h : parameter.erase.eval (fun _ => true) <;> simp_all
  cases result : parameter.erase.eval valuation
  · rfl
  · have impossible := CCHMGeometry.eval_monotone parameter.erase (upper := fun _ => true) (fun _ _ => rfl) result
    rw [top] at impossible
    contradiction

theorem meetAt_zero (parameter : Dimension d) (active : (parameter.signed false).erase.holds [] = true) :
    CubeEquivalent (meetAt parameter) ((CubeSub.close false).thenDo CubeSub.weaken) := by
  intro name valuation
  refine Fin.cases ?_ (fun _ => rfl) name
  change (valuation (0, true) && (parameter.subst CubeSub.weaken).erase.eval valuation) = false
  rw [Dimension.erase_subst, eval_subst, dimension_zero parameter active, Bool.and_false]

theorem diagonal_lower :
    CubeEquivalent ((diagonal d).thenDo (CubeSub.close false))
      ((CubeSub.close false).thenDo CubeSub.weaken) := by
  intro name valuation
  refine Fin.cases ?_ (fun _ => rfl) name
  rfl

theorem diagonal_upper :
    CubeEquivalent ((diagonal d).thenDo (CubeSub.close true)) CubeSub.identity := by
  intro name valuation
  refine Fin.cases ?_ (fun _ => rfl) name
  rfl

theorem diagonal_at_upper (sub : CubeSub d e) :
    CubeEquivalent ((diagonal d).thenDo ((CubeSub.close true).thenDo sub).lift) sub.lift := by
  rw [← CubeSub.lift_compose, ← cube_compose]
  intro name valuation
  refine Fin.cases ?_ (fun _ => rfl) name
  change (valuation (0, true) && true) = valuation (0, true)
  simp

theorem diagonal_close_lift_upper :
    CubeEquivalent ((diagonal d).thenDo (CubeSub.close true).lift) CubeSub.identity := by
  intro name valuation
  refine Fin.cases ?_ (fun _ => rfl) name
  change (valuation (0, true) && true) = valuation (0, true)
  simp

theorem meetAt_top :
    CubeEquivalent (meetAt (Dimension.top : Dimension d)) CubeSub.identity := by
  intro name valuation
  refine Fin.cases ?_ (fun _ => rfl) name
  change (valuation (0, true) && true) = valuation (0, true)
  simp

end Connection

namespace Box

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context} (box : Box over d)

def connectedWall : Wall family (box.extent.pull CubeSub.weaken) where
  value sub active := family.restrict (box.side.value (exteriorMap sub) active) (Connection.meetAt (sub 0))
  natural sub next active after := by
    rw [family.compose, Connection.meetAt_lift, ← family.compose]
    have here := box.side.natural (exteriorMap sub) next active (box.extent.stable active next)
    rw [here]
    have maps : (exteriorMap sub).thenDo next = exteriorMap (sub.thenDo next) :=
      cube_compose CubeSub.weaken sub next
    exact congrArg (fun value => family.restrict value (Connection.meetAt (Dimension.subst next (sub 0))))
      (box.side.value_congr maps (box.extent.stable active next) after)
  congruent := by
    intro e sub next same active after
    have maps : CubeEquivalent (Connection.meetAt (sub 0)) (Connection.meetAt (next 0)) := by
      intro name valuation
      refine Fin.cases ?_ (fun _ => rfl) name
      change (valuation (0, true) && (Dimension.subst CubeSub.weaken (sub 0)).erase.eval valuation) =
        (valuation (0, true) && (Dimension.subst CubeSub.weaken (next 0)).erase.eval valuation)
      rw [Dimension.erase_subst, Dimension.erase_subst, eval_subst, eval_subst, same 0]
    exact (family.congruent _ maps).trans (congrArg (fun value => family.restrict value (Connection.meetAt (next 0)))
      (box.side.congruent (same.before CubeSub.weaken) active after))

def constantCapWall : Wall family (Extent.newest d false) where
  value sub _ := family.restrict (family.restrict box.cap (exteriorMap sub)) CubeSub.weaken
  natural sub next _ _ := by
    rw [restrict_weaken_lift, family.compose box.cap (exteriorMap sub) next]
    exact congrArg (fun faceMap => family.restrict (family.restrict box.cap faceMap) CubeSub.weaken)
      (cube_compose CubeSub.weaken sub next)
  congruent same _ _ := congrArg (fun value => family.restrict value CubeSub.weaken)
    (family.congruent box.cap (same.before CubeSub.weaken))

theorem connectedWall_on_cap (sub : CubeSub (d+1) e) (zero : (Extent.newest d false).holds sub)
    (outer : box.extent.holds (exteriorMap sub)) :
    box.constantCapWall.value sub zero = box.connectedWall.value sub outer := by
  change family.restrict (family.restrict box.cap (exteriorMap sub)) CubeSub.weaken =
    family.restrict (box.side.value (exteriorMap sub) outer) (Connection.meetAt (sub 0))
  have same := Connection.meetAt_zero (sub 0) ((Extent.newest_holds false sub).mp zero)
  exact (congrArg (fun value => family.restrict value CubeSub.weaken) (box.lower (exteriorMap sub) outer).symm).trans
    ((family.compose _ (CubeSub.close false) CubeSub.weaken).trans (family.congruent _ same).symm)

def fillingWall : Wall family ((Extent.newest d false).union (box.extent.pull CubeSub.weaken)) :=
  @Wall.union _ _ _ _ box.constantCapWall box.connectedWall
    (fun {_} sub => Extent.newestDecidable false sub) box.connectedWall_on_cap

theorem fillingWall_on_cap (sub : CubeSub (d+1) e) (zero : (Extent.newest d false).holds sub) :
    box.fillingWall.value sub (.inl zero) = box.constantCapWall.value sub zero := by
  letI {e} (next : CubeSub (d+1) e) := Extent.newestDecidable false next
  exact Wall.union_left _ _ box.connectedWall_on_cap sub zero

theorem fillingWall_on_exterior (sub : CubeSub (d+1) e) (outer : box.extent.holds (exteriorMap sub)) :
    box.fillingWall.value sub (.inr outer) = box.connectedWall.value sub outer := by
  letI {e} (next : CubeSub (d+1) e) := Extent.newestDecidable false next
  exact Wall.union_right _ _ box.connectedWall_on_cap sub outer

/-- The CCHM connection box whose composite is a full filler.
    The enlarged parameter replaces the old name by the meet of two names. -/
def fillingBox : Box over (d+1) where
  parameter := context.restrict box.parameter (Connection.diagonal d)
  extent := (Extent.newest d false).union (box.extent.pull CubeSub.weaken)
  cap := family.restrict box.cap CubeSub.weaken
  side := box.fillingWall
  capAt := by
    rw [← over.natural, box.capAt, context.compose, context.compose]
    exact context.congruent box.parameter (Connection.diagonal_lower (d := d)).symm
  sideAt sub active := by
    rw [context.compose, Connection.diagonal_at]
    rcases active with zero | outer
    · rw [box.fillingWall_on_cap sub zero]
      change over.apply (family.restrict (family.restrict box.cap (exteriorMap sub)) CubeSub.weaken) = _
      rw [← over.natural, ← over.natural, box.capAt, context.compose, context.compose]
      have maps := Connection.meetAt_zero (sub 0) ((Extent.newest_holds false sub).mp zero)
      have eqMap : (CubeSub.close false).thenDo (exteriorMap sub) =
          (exteriorMap sub).lift.thenDo (CubeSub.close false) := (CubeSub.lift_close _ _).symm
      rw [← cube_compose (CubeSub.close false) (exteriorMap sub) CubeSub.weaken, eqMap, cube_compose]
      exact context.congruent box.parameter (maps.before (exteriorMap sub).lift).symm
    · rw [box.fillingWall_on_exterior sub outer]
      change over.apply (family.restrict (box.side.value (exteriorMap sub) outer) (Connection.meetAt (sub 0))) = _
      rw [← over.natural, box.sideAt, context.compose]
  lower sub active := by
    change family.restrict (box.fillingWall.value sub active) (CubeSub.close false) =
      family.restrict (family.restrict box.cap CubeSub.weaken) sub
    rw [family.compose]
    rcases active with zero | outer
    · rw [box.fillingWall_on_cap sub zero]
      exact restrict_weaken_close family _ _
    · rw [box.fillingWall_on_exterior sub outer]
      change family.restrict (family.restrict (box.side.value (exteriorMap sub) outer)
        (Connection.meetAt (sub 0))) (CubeSub.close false) = _
      exact ((family.compose _ _ _).trans (family.congruent _ (Connection.meetAt_lower (sub 0)))).trans
        (box.lower (exteriorMap sub) outer)

theorem fillingBox_pull (sub : CubeSub d e) : box.fillingBox.pull sub.lift = (box.pull sub).fillingBox := by
  apply Box.ext_components
  · change context.restrict (context.restrict box.parameter (Connection.diagonal d)) sub.lift.lift =
      context.restrict (context.restrict box.parameter sub.lift) (Connection.diagonal e)
    rw [context.compose, context.compose, Connection.diagonal_lift]
  · apply Extent.ext_holds
    intro f next
    change (Extent.newest d false).holds (sub.lift.thenDo next) ∨ box.extent.holds (exteriorMap (sub.lift.thenDo next)) ↔
      (Extent.newest e false).holds next ∨ box.extent.holds (sub.thenDo (exteriorMap next))
    rw [exteriorMap_lift]
    exact or_congr ((Extent.newest_holds _ _).trans (Extent.newest_holds _ _).symm) Iff.rfl
  · exact restrict_weaken_lift family box.cap sub
  · intro f next before after
    rcases before with zero | outer
    · have zeroAfter : (Extent.newest e false).holds next :=
        (Extent.newest_holds _ _).mpr ((Extent.newest_holds _ _).mp zero)
      have capEq : box.constantCapWall.value (sub.lift.thenDo next) zero =
          (box.pull sub).constantCapWall.value next zeroAfter := by
        change family.restrict (family.restrict box.cap (exteriorMap (sub.lift.thenDo next))) CubeSub.weaken =
          family.restrict (family.restrict (family.restrict box.cap sub) (exteriorMap next)) CubeSub.weaken
        rw [family.compose box.cap sub (exteriorMap next), exteriorMap_lift]
      exact (box.fillingWall_on_cap _ zero).trans (capEq.trans ((box.pull sub).fillingWall_on_cap _ zeroAfter).symm)
    · have outerAfter : (box.pull sub).extent.holds (exteriorMap next) := by
        change box.extent.holds (sub.thenDo (exteriorMap next))
        rw [← exteriorMap_lift]
        exact outer
      have sideEq := congrArg (fun value => family.restrict value (Connection.meetAt (next 0)))
        (box.side.value_congr (exteriorMap_lift sub next) outer outerAfter)
      exact (box.fillingWall_on_exterior _ outer).trans
        (sideEq.trans ((box.pull sub).fillingWall_on_exterior _ outerAfter).symm)

private theorem zero_after_true (sub : CubeSub d e) :
    ¬ (Extent.newest d false).holds ((CubeSub.close true).thenDo sub) :=
  fun impossible => Bool.noConfusion ((Extent.newest_holds _ _).mp impossible)

theorem fillingBox_upper : box.fillingBox.pull (CubeSub.close true) = box := by
  apply Box.ext_components
  · change context.restrict (context.restrict box.parameter (Connection.diagonal d))
      (CubeSub.close true).lift = box.parameter
    rw [context.compose]
    exact (context.congruent box.parameter Connection.diagonal_close_lift_upper).trans (context.identity _)
  · apply Extent.ext_holds
    intro e sub
    change (Extent.newest d false).holds ((CubeSub.close true).thenDo sub) ∨
      box.extent.holds (exteriorMap ((CubeSub.close true).thenDo sub)) ↔ box.extent.holds sub
    rw [exteriorMap_close]
    exact ⟨fun h => h.resolve_left (zero_after_true sub), Or.inr⟩
  · exact restrict_weaken_close family box.cap true
  · intro e sub before after
    have visible := before.resolve_left (zero_after_true sub)
    refine (box.fillingWall_on_exterior _ visible).trans ?_
    change family.restrict (box.side.value (exteriorMap ((CubeSub.close true).thenDo sub)) visible)
      (Connection.meetAt .top) = _
    exact (family.congruent _ Connection.meetAt_top).trans ((family.identity _).trans
      (box.side.value_congr (exteriorMap_close true sub) visible after))

end Box

namespace Kan

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
variable {cof : Cofibrations} (kan : Kan cof over)
variable (allowZero : ∀ d, cof.allows (Extent.newest d false))

/-- Uniform composition with the connection derives the full filler,
    including exact reindexing and both original endpoints. -/
def deriveFilling : Filling kan where
  fill box allowed := kan.compose box.fillingBox (cof.union (allowZero _) (cof.pull allowed CubeSub.weaken))
  atParameter box allowed := by
    refine (kan.atUpper box.fillingBox _).trans ?_
    change context.restrict (context.restrict box.parameter (Connection.diagonal _)) (CubeSub.close true) = _
    rw [context.compose]
    exact (context.congruent box.parameter Connection.diagonal_upper).trans (context.identity _)
  lower box allowed := by
    rename_i d
    let active := Extent.newest_close_active d false
    refine (kan.onSide box.fillingBox _ (CubeSub.close false) (.inl active)).trans ?_
    change family.restrict (box.fillingWall.value (CubeSub.close false) (.inl active)) (CubeSub.close true) = _
    rw [box.fillingWall_on_cap _ active]
    change family.restrict (family.restrict (family.restrict box.cap (CubeSub.weaken.thenDo (CubeSub.close false)))
      CubeSub.weaken) (CubeSub.close true) = _
    rw [weaken_close, family.identity]
    exact restrict_weaken_close family _ _
  upper box allowed :=
    (kan.natural box.fillingBox _ (CubeSub.close true)).trans (kan.compose_equal box.fillingBox_upper _ allowed)
  onSide box allowed sub active := by
    have visible : box.extent.holds (exteriorMap sub.lift) := by
      change box.extent.holds (CubeSub.weaken.thenDo sub.lift)
      rw [weaken_lift]
      exact box.extent.stable active CubeSub.weaken
    refine (kan.onSide box.fillingBox _ sub.lift (.inr visible)).trans ?_
    change family.restrict (box.fillingWall.value sub.lift (.inr visible)) (CubeSub.close true) = _
    rw [box.fillingWall_on_exterior _ visible]
    have sideEq := (box.side.value_congr (weaken_lift sub) visible (box.extent.stable active CubeSub.weaken)).trans
      (box.side.natural sub CubeSub.weaken active (box.extent.stable active CubeSub.weaken)).symm
    change family.restrict (family.restrict (box.side.value (exteriorMap sub.lift) visible)
      (Connection.meetAt (.literal 0 true))) (CubeSub.close true) = _
    rw [sideEq, family.compose, family.compose, ← cube_compose]
    exact (family.congruent _ Connection.diagonal_upper).trans (family.identity _)
  natural box allowed sub :=
    (kan.natural box.fillingBox _ sub.lift).trans
      (kan.compose_equal (box.fillingBox_pull sub) _
        (cof.union (allowZero _) (cof.pull (cof.pull allowed sub) CubeSub.weaken)))

def cchmFilling (kan : Kan Cofibrations.original over) : Filling kan :=
  kan.deriveFilling (fun _ => ⟨.literal 0 false, rfl⟩)

end Kan

end NatCubical.Glue.Sections
