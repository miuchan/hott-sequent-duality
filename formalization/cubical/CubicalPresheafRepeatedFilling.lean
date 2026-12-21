import CubicalKanBaseChange

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub Dimension)
open CCHMGeometry (Formula eval_neg eval_subst)

namespace Connection

private theorem zero_meet (left right : Dimension d) :
    ((Dimension.meet left right).signed false).erase.holds [] = true ↔
      (left.signed false).erase.holds [] = true ∨ (right.signed false).erase.holds [] = true := by
  change (Dimension.meet left right).neg.erase.holds [] = true ↔
    left.neg.erase.holds [] = true ∨ right.neg.erase.holds [] = true
  rw [Dimension.erase_neg, Dimension.erase_neg, Dimension.erase_neg]
  simp only [Formula.holds, eval_neg]
  change (!(left.erase.eval (fun _ => true) && right.erase.eval (fun _ => true))) = true ↔
    (!left.erase.eval (fun _ => true)) = true ∨ (!right.erase.eval (fun _ => true)) = true
  cases left.erase.eval (fun _ => true) <;> cases right.erase.eval (fun _ => true) <;> decide

private theorem diagonal_assoc (d : Nat) :
    CubeEquivalent ((diagonal d).thenDo (diagonal (d+1)))
      ((diagonal d).thenDo (diagonal d).lift) := by
  intro name valuation
  refine Fin.cases ?_ (fun old => ?_) name
  · change ((valuation (0, true) && valuation (1, true)) && valuation (2, true)) =
      (valuation (0, true) && (valuation (1, true) && valuation (2, true)))
    exact Bool.and_assoc _ _ _
  · rfl

private theorem meetAt_twice (left right : Dimension d) :
    CubeEquivalent ((meetAt right).thenDo (meetAt left)) (meetAt (.meet left right)) := by
  intro name valuation
  refine Fin.cases ?_ (fun _ => rfl) name
  change ((valuation (0, true) && (left.subst CubeSub.weaken).erase.eval valuation) &&
      ((right.subst CubeSub.weaken).subst (meetAt left)).erase.eval valuation) =
    (valuation (0, true) && ((Dimension.meet left right).subst CubeSub.weaken).erase.eval valuation)
  rw [Dimension.subst_compose, weaken_meetAt]
  exact Bool.and_assoc _ _ _

end Connection

namespace Box

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context} (box : Box over d)

/-- A second connection filler uses the first box with its two
    exterior filling clocks joined by the meet connection. -/
theorem fillingBox_twice : box.fillingBox.fillingBox = box.fillingBox.pull (Connection.diagonal d) := by
  apply Box.ext_components
  · change context.restrict (context.restrict box.parameter (Connection.diagonal d)) (Connection.diagonal (d+1)) =
      context.restrict (context.restrict box.parameter (Connection.diagonal d)) (Connection.diagonal d).lift
    rw [context.compose, context.compose]
    exact context.congruent _ (Connection.diagonal_assoc d)
  · apply Extent.ext_holds
    intro e sub
    change (Extent.newest (d+1) false).holds sub ∨
      ((Extent.newest d false).holds (exteriorMap sub) ∨ box.extent.holds (exteriorMap (exteriorMap sub))) ↔
      (Extent.newest d false).holds ((Connection.diagonal d).thenDo sub) ∨
        box.extent.holds (exteriorMap (exteriorMap sub))
    rw [Extent.newest_holds, Extent.newest_holds, Extent.newest_holds]
    change (sub 0).neg.erase.holds [] = true ∨
      ((sub 1).neg.erase.holds [] = true ∨ box.extent.holds (exteriorMap (exteriorMap sub))) ↔
      (Dimension.meet (sub 0) (sub 1)).neg.erase.holds [] = true ∨ box.extent.holds (exteriorMap (exteriorMap sub))
    exact or_assoc.symm.trans (or_congr (Connection.zero_meet (sub 0) (sub 1)).symm Iff.rfl)
  · change family.restrict (family.restrict box.cap CubeSub.weaken) CubeSub.weaken =
      family.restrict (family.restrict box.cap CubeSub.weaken) (Connection.diagonal d)
    rw [family.compose, family.compose]
    rfl
  · intro e sub before after
    let prior := exteriorMap sub
    let combined := (Connection.diagonal d).thenDo sub
    have outer_zero (zero : (Extent.newest (d+1) false).holds sub) :
        (Extent.newest d false).holds combined := by
      rw [Extent.newest_holds] at zero ⊢
      exact (Connection.zero_meet (sub 0) (sub 1)).mpr (.inl zero)
    have inner_zero (zero : (Extent.newest d false).holds prior) :
        (Extent.newest d false).holds combined := by
      rw [Extent.newest_holds] at zero ⊢
      exact (Connection.zero_meet (sub 0) (sub 1)).mpr (.inr zero)
    rcases before with first | second
    · have atCombined := outer_zero first
      change box.fillingBox.fillingWall.value sub (.inl first) = box.fillingWall.value combined after
      refine (box.fillingBox.fillingWall_on_cap sub first).trans ?_
      refine Eq.trans ?_ (box.fillingWall_on_cap combined atCombined).symm
      change family.restrict (family.restrict (family.restrict box.cap CubeSub.weaken) prior) CubeSub.weaken =
        family.restrict (family.restrict box.cap (exteriorMap combined)) CubeSub.weaken
      rw [family.compose box.cap CubeSub.weaken prior]
      rfl
    · change box.fillingBox.fillingWall.value sub (.inr second) = box.fillingWall.value combined after
      refine (box.fillingBox.fillingWall_on_exterior sub second).trans ?_
      change family.restrict (box.fillingWall.value prior second) (Connection.meetAt (sub 0)) =
        box.fillingWall.value combined after
      rcases second with zero | visible
      · have atCombined := inner_zero zero
        rw [box.fillingWall_on_cap prior zero]
        refine Eq.trans ?_ (box.fillingWall_on_cap combined atCombined).symm
        change family.restrict (family.restrict (family.restrict box.cap (exteriorMap prior)) CubeSub.weaken)
          (Connection.meetAt (sub 0)) = family.restrict (family.restrict box.cap (exteriorMap combined)) CubeSub.weaken
        rw [family.compose _ CubeSub.weaken, Connection.weaken_meetAt]
        rfl
      · have atCombined : box.extent.holds (exteriorMap combined) := visible
        rw [box.fillingWall_on_exterior prior visible]
        refine Eq.trans ?_ (box.fillingWall_on_exterior combined atCombined).symm
        change family.restrict (family.restrict (box.side.value (exteriorMap prior) visible)
          (Connection.meetAt (prior 0))) (Connection.meetAt (sub 0)) =
          family.restrict (box.side.value (exteriorMap combined) atCombined) (Connection.meetAt (combined 0))
        rw [family.compose]
        exact family.congruent _ (Connection.meetAt_twice (sub 0) (sub 1))

end Box

namespace Kan

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
  (kan : Kan Cofibrations.original over) (box : Box over d)

theorem fill_eq_restrict_of_fillingBox (allowed : Cofibrations.original.allows box.extent)
    (clock : CubeSub d (d+1)) (reads : box.fillingBox = box.pull clock) :
    kan.cchmFilling.fill box allowed = family.restrict (kan.compose box allowed) clock := by
  change kan.compose box.fillingBox _ = _
  exact (kan.compose_equal reads _ (Cofibrations.original.pull allowed clock)).trans
    (kan.natural box allowed clock).symm

end Kan

namespace FamilyMap

variable {source : Presheaf.{u}} {target : Presheaf.{v}} {new : Presheaf.{w}} {old : Presheaf.{z}}
  {sourceOver : Map source new} {targetOver : Map target old} {change : Map new old}
  (move : FamilyMap sourceOver targetOver change) {box : Box sourceOver d}

theorem mapBox_repeats (clock : CubeSub d (d+1)) (reads : box.fillingBox = box.pull clock) :
    (move.mapBox box).fillingBox = (move.mapBox box).pull clock :=
  (move.mapBox_filling box).symm.trans
    ((congrArg move.mapBox reads).trans (move.mapBox_pull box clock).symm)

/-- Exact preservation of one composite determines its entire filler
    when the filling box is a restriction of that very box. -/
theorem preserves_filling_of_compose (sourceKan : Kan Cofibrations.original sourceOver)
    (targetKan : Kan Cofibrations.original targetOver) (allowed : Cofibrations.original.allows box.extent)
    (clock : CubeSub d (d+1)) (reads : box.fillingBox = box.pull clock)
    (atUpper : move.value.apply (sourceKan.compose box allowed) = targetKan.compose (move.mapBox box) allowed) :
    move.value.apply (sourceKan.cchmFilling.fill box allowed) =
      targetKan.cchmFilling.fill (move.mapBox box) allowed := by
  rw [sourceKan.fill_eq_restrict_of_fillingBox box allowed clock reads, ← move.value.natural,
    atUpper, targetKan.fill_eq_restrict_of_fillingBox (move.mapBox box) allowed clock (move.mapBox_repeats clock reads)]

end FamilyMap

end NatCubical.Glue.Sections
