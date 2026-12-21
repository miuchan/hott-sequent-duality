import SyntacticCwFHoTTJudgmentalDisplayStability
import SyntacticCwFHoTTJudgmentalSingleDisplayContraction

namespace SyntacticCwF.HoTTComprehension.Judgmental

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)

/-- The Brown fibration-category axioms on the actual typed judgmental
    category with its presented displays and contextual weak equivalences. -/
structure BrownAxioms where
  twoOfSix : ∀ {X Y Z W : TelescopeContext} (f : Arrow X Y) (g : Arrow Y Z) (h : Arrow Z W),
    Weak (comp f g) → Weak (comp g h) → Weak f ∧ Weak g ∧ Weak h ∧ Weak (comp (comp f g) h)
  iso : ∀ {X Y : TelescopeContext} {f : Arrow X Y}, Inverse (E := category) f → PresentedDisplay f × PLift (Weak f)
  terminal : ∀ (X : TelescopeContext), PresentedDisplay (classOf (forgetAll X))
  terminal_unique : ∀ {X : TelescopeContext} (f : Arrow X emptyContext), f = classOf (forgetAll X)
  composition : ∀ {X Y Z : TelescopeContext} {f : Arrow X Y} {g : Arrow Y Z},
    PresentedDisplay f → PresentedDisplay g → PresentedDisplay (comp f g)
  baseChange : ChooseDisplayedPullbacks
  acyclicBaseChange : ∀ {X Y Z : TelescopeContext} {p : Arrow X Y}, PresentedDisplay p → Weak p →
    ∀ (along : Arrow Z Y) (square : Pullback (D := category) along p), Weak square.left
  factorization : ∀ {X Y : TelescopeContext} (f : Arrow X Y),
    ∃ (M : TelescopeContext) (i : Arrow X M) (p : Arrow M Y), Weak i ∧ Nonempty (PresentedDisplay p) ∧ comp i p = f

/-- Acyclic base change follows from the checked reduction of a finite
    telescope to one display. All other axioms already have actual witnesses. -/
noncomputable def brownAxiomsOfSingleDisplay (single : SingleDisplayStability) : BrownAxioms where
  twoOfSix := weak_two_of_six
  iso := fun inverse => ⟨isoDisplay _ inverse, ⟨actualContextualPathObjects.weak_of_iso inverse⟩⟩
  terminal X := terminalDisplay (classOf (forgetAll X))
  terminal_unique := forget_unique
  composition := PresentedDisplay.compose
  baseChange := chosenDisplayedPullback
  acyclicBaseChange display weak along square := presentedDisplayStable single display weak along square
  factorization := brownFactorization

theorem roofDenominator_iff_acyclicDisplay (single : SingleDisplayStability)
    {X Y : TelescopeContext} (p : Arrow X Y) : RoofDenominator p ↔ Nonempty (PresentedDisplay p) ∧ Weak p := by
  constructor
  · rintro ⟨display, stable⟩
    exact ⟨display, stable.weak⟩
  · rintro ⟨⟨display⟩, weak⟩
    exact ⟨⟨display⟩, presentedDisplayStable single display weak⟩

/-- Weak single displays have a checked fibre contraction. The finite
    telescope reduction extends this to all the presented acyclic displays. -/
theorem singleDisplayStability : SingleDisplayStability := by
  intro Γ A weak Z map square
  exact SingleDisplayContraction.pullbackWeakOfWeak A weak map square

/-- The actual syntactic category satisfies the Brown axioms, including
    arbitrary pullback of acyclic displays. -/
noncomputable def actualBrownAxioms : BrownAxioms := brownAxiomsOfSingleDisplay singleDisplayStability

/-- The denominators checked by the strict roof system are precisely the
    acyclic fibrations of this syntactic category. -/
theorem roofDenominator_iff_acyclic {X Y : TelescopeContext} (p : Arrow X Y) :
    RoofDenominator p ↔ Nonempty (PresentedDisplay p) ∧ Weak p :=
  roofDenominator_iff_acyclicDisplay singleDisplayStability p

end SyntacticCwF.HoTTComprehension.Judgmental
