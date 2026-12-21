import SyntacticCwFHoTTJudgmentalSectionRoofs
import SyntacticCwFHoTTJudgmentalSigmaEta

namespace SyntacticCwF.HoTTComprehension.Judgmental

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback)

variable {X Y : TelescopeContext}

/-- The remaining one-declaration criterion for stability of weak displays. -/
def SingleDisplayStability : Prop := ∀ {Γ : TelescopeContext} (A : TypeAt Γ),
  Weak (classOf (project A)) → WeakUnderPullback (classOf (project A))

private def telescopeSize {B : TelescopeContext} : {E : TelescopeContext} → Telescope comprehension B E → Nat
  | _, .empty => 0
  | _, .snoc prior _ => telescopeSize prior + 1

private def telescopeDisplay {B E : TelescopeContext} (tower : Telescope comprehension B E) :
    PresentedDisplay (classOf tower.projection) :=
  ⟨E, tower, category.id E, ⟨category.id E, category.id_then _, category.id_then _⟩,
    category.id_then (classOf tower.projection)⟩

/-- Collapse the last two declarations into their dependent sum. The
    comparison is weak by propositional sum eta, and has the original
    telescope as a strict retract over the base by projection beta. -/
private theorem collapseLast {B G : TelescopeContext} (prior : Telescope comprehension B G)
    (A : TypeAt G) (C : TypeAt (extend A)) :
    let old : Telescope comprehension B (extend C) := .snoc (.snoc prior A) C
    let packed : Telescope comprehension B (extend (SigmaSplit.sumType A C)) := .snoc prior (SigmaSplit.sumType A C)
    (Weak (classOf old.projection) → Weak (classOf packed.projection)) ∧
      (WeakUnderPullback (classOf packed.projection) → WeakUnderPullback (classOf old.projection)) := by
  let old : Telescope comprehension B (extend C) := .snoc (.snoc prior A) C
  let packed : Telescope comprehension B (extend (SigmaSplit.sumType A C)) := .snoc prior (SigmaSplit.sumType A C)
  let read := classOf (SigmaSplit.pack A C)
  let write := classOf (SigmaSplit.unpack A C)
  let first := classOf old.projection
  let next := classOf packed.projection
  have readOver : comp read next = first :=
    congrArg classOf (show thenDo (SigmaSplit.pack A C) packed.projection = old.projection from by
      change thenDo (SigmaSplit.pack A C) (thenDo (project (SigmaSplit.sumType A C)) prior.projection) =
        thenDo (project C) (thenDo (project A) prior.projection)
      exact (contexts.assoc _ _ _).symm.trans
        ((congrArg (fun arrow => thenDo arrow prior.projection) (SigmaSplit.pack_over A C)).trans (contexts.assoc _ _ _)))
  have writeOver : comp write first = next :=
    congrArg classOf (show thenDo (SigmaSplit.unpack A C) old.projection = packed.projection from by
      change thenDo (SigmaSplit.unpack A C) (thenDo (project C) (thenDo (project A) prior.projection)) =
        thenDo (project (SigmaSplit.sumType A C)) prior.projection
      exact (congrArg (thenDo (SigmaSplit.unpack A C)) (contexts.assoc (project C) (project A) prior.projection).symm).trans
        ((contexts.assoc _ _ _).symm.trans
          (congrArg (fun arrow => thenDo arrow prior.projection) (SigmaSplit.unpack_over A C))))
  exact ⟨fun weak => (weak_two_of_three read next).2.1 (SigmaSplit.pack_weak A C) (readOver.symm ▸ weak),
    fun stable => WeakUnderPullback.retract read write (SigmaSplit.split A C) readOver writeOver (telescopeDisplay packed) stable⟩

private theorem telescopeStability (single : SingleDisplayStability) :
    ∀ {B E : TelescopeContext} (tower : Telescope comprehension B E), Weak (classOf tower.projection) →
      Weak (classOf tower.projection) ∧ WeakUnderPullback (classOf tower.projection)
  | _, _, .empty, weak => ⟨weak, (sectionHypercoverSystem.identities _).2⟩
  | _, _, .snoc .empty A, weak => ⟨weak, single A weak⟩
  | _, _, .snoc (.snoc prior A) C, weak =>
    let short := Telescope.snoc prior (SigmaSplit.sumType A C)
    let collapse := collapseLast prior A C
    let stable := telescopeStability single short (collapse.1 weak)
    ⟨weak, collapse.2 stable.2⟩
termination_by _ _ tower _ => telescopeSize tower
decreasing_by simp [telescopeSize]

/-- Stability for a single weak declaration suffices for every weak
    finite display. Each compression removes one written declaration. -/
theorem telescopeStable (single : SingleDisplayStability) {B E : TelescopeContext} (tower : Telescope comprehension B E)
    (weak : Weak (classOf tower.projection)) : WeakUnderPullback (classOf tower.projection) :=
  (telescopeStability single tower weak).2

/-- Arbitrary-base-change stability for all weak presented displays
    follows from the one-declaration criterion. -/
theorem presentedDisplayStable (single : SingleDisplayStability) {p : Arrow X Y}
    (display : PresentedDisplay p) (weak : Weak p) : WeakUnderPullback p := by
  let projection := classOf display.telescope.projection
  have weakOrder := actualContextualPathObjects.weak_of_iso display.inverse
  have stableOrder : WeakUnderPullback display.order := (sectionHypercoverSystem.isomorphisms ⟨display.inverse⟩).2
  have stableProjection : WeakUnderPullback projection := telescopeStable single display.telescope
    ((weak_two_of_three display.order projection).2.1 weakOrder (display.over.symm ▸ weak))
  have together : WeakUnderPullback (comp display.order (classOf display.telescope.projection)) :=
    stableOrder.compose (isoDisplay display.order display.inverse) (telescopeDisplay display.telescope) stableProjection
  rw [← display.over]
  intro Z along square
  exact @together Z along square

end SyntacticCwF.HoTTComprehension.Judgmental
