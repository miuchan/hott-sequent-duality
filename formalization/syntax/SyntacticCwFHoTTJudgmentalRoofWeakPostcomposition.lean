import SyntacticCwFHoTTJudgmentalRoofPostHomotopy

namespace SyntacticCwF.HoTTComprehension.Judgmental.RoofPostHomotopy

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Transformation)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedHomotopyZigzags
  (SimplicialZigzag)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

variable (X : TelescopeContext) {Y Z W : TelescopeContext}

/-- The identity comparison is read by the original identity
    substitution on each roof apex. -/
def postcomposeIdentity (Y : TelescopeContext) :
    Transformation (Nerve.identity (strictRoofCategory X Y)) (postcompose X (category.id Y)) where
  component roof := ⟨category.id roof.apex, category.id_then roof.left,
    (category.id_then _).trans (category.then_id roof.right)⟩
  natural move := Cocycle.Refinement.ext (D := category) RoofDenominator
    ((category.then_id move.value).trans (category.id_then move.value).symm)

/-- Successive target changes and the composed target change agree
    by associativity on the original right leg. -/
def postcomposeComposition (f : Arrow Y Z) (g : Arrow Z W) :
    Transformation ((postcompose X f).comp (postcompose X g)) (postcompose X (comp f g)) where
  component roof := ⟨category.id roof.apex, category.id_then roof.left,
    (category.id_then _).trans (category.assoc roof.right f g).symm⟩
  natural move := Cocycle.Refinement.ext (D := category) RoofDenominator
    ((category.then_id move.value).trans (category.id_then move.value).symm)

private theorem from_inverse_path (f : Arrow Y Z) (g : Arrow Z Y)
    (same : (contextualPath Y).Rel (comp f g) (category.id Y)) :
    SimplicialZigzag ((postcompose X f).comp (postcompose X g)) (Nerve.identity (strictRoofCategory X Y)) :=
  .trans (.step (Nerve.transformationHomotopy (postcomposeComposition X f g)))
    (.trans (zigzag X (comp f g) same)
      (.reverse (.step (Nerve.transformationHomotopy (postcomposeIdentity X Y)))))

/-- Every actual contextual weak equivalence acts by homotopy
    equivalence on the original strict roof nerves in the target.
    The reverse action is postcomposition by its actual homotopy inverse. -/
theorem weak_postcompose_equivalence (f : Arrow Y Z) (weak : Weak f) :
    ∃ g : Arrow Z Y,
      SimplicialZigzag ((postcompose X f).comp (postcompose X g)) (Nerve.identity (strictRoofCategory X Y)) ∧
      SimplicialZigzag ((postcompose X g).comp (postcompose X f)) (Nerve.identity (strictRoofCategory X Z)) := by
  obtain ⟨g, first, next⟩ := weak
  exact ⟨g, from_inverse_path X f g first, from_inverse_path X g f next⟩

end SyntacticCwF.HoTTComprehension.Judgmental.RoofPostHomotopy
