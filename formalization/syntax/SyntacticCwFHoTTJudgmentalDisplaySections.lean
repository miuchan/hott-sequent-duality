import SyntacticCwFHoTTJudgmentalMappingPathLifting

namespace SyntacticCwF.HoTTComprehension.Judgmental

variable {A B Z : TelescopeContext} {p : Arrow A B}

namespace PresentedDisplay

local infixr:70 " ≫ " => comp

/-- Lift the upper endpoint of a named whole base homotopy from its
    prescribed lower endpoint along a displayed substitution. The
    equation on the upper endpoint is judgmental. -/
theorem liftPathEndpoint (display : PresentedDisplay p) (lower : Arrow Z A)
    (path : Arrow Z (contextualPath B).total)
    (readsLower : path ≫ (contextualPath B).source = lower ≫ p) :
    ∃ upper : Arrow Z A, upper ≫ p = path ≫ (contextualPath B).target := by
  let M := sourceMappingPath p
  let output := M.square.right ≫ (contextualPath B).target
  let entry := M.square.lift lower path readsLower.symm
  have lifting : LiftsWrittenDisplays M.incoming := M.incoming_lifts display
  have fits : M.incoming ≫ output = category.id A ≫ p :=
    M.incoming_target.trans (category.id_then p).symm
  obtain ⟨effect, _, over⟩ := lifting.presented display (category.id A) output fits
  refine ⟨entry ≫ effect, ?_⟩
  calc
    _ = entry ≫ effect ≫ p := category.assoc entry effect p
    _ = entry ≫ output := congrArg (comp entry) over
    _ = (entry ≫ M.square.right) ≫ (contextualPath B).target :=
      (category.assoc entry M.square.right (contextualPath B).target).symm
    _ = _ := congrArg (fun t => t ≫ (contextualPath B).target) (M.square.lift_right _ _ _)

/-- A weak displayed substitution has a strict section. Correct the
    homotopy inverse using its actual identified path in the base. -/
theorem section_of_weak (display : PresentedDisplay p) (weak : Weak p) :
    ∃ sectionMap : Arrow B A, comp sectionMap p = category.id B := by
  obtain ⟨inverse, _, ⟨path, first, last⟩⟩ := weak
  obtain ⟨sectionMap, reads⟩ := display.liftPathEndpoint inverse path first
  exact ⟨sectionMap, reads.trans last⟩

end PresentedDisplay
end SyntacticCwF.HoTTComprehension.Judgmental
