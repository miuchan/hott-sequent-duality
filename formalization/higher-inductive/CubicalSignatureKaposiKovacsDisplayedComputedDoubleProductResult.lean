import CubicalSignatureKaposiKovacsDisplayedComputedDoubleProductSecondCutExample

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample

open SignatureSurface (Synthesized)
open SignatureLexicalTypeClosure (Value)
noncomputable section

open SignatureKaposiKovacsDisplayedInfinitaryCodes (retainedFunction applicationBase)


/-- The twice-applied display inhabits the literal inherited native code. -/
theorem final_display_ordinary_code : finalDisplayed.ordinaryCode = A.name := by
  have agrees := Option.some.inj (second_native.symm.trans native_second_cut)
  exact (Synthesized.member.inj (Value.core.inj agrees)).1.trans native_last_code

/-- An actual inner result reads the original leaf predicate at the
    two checked external arguments. -/
theorem final_display_predicate : finalDisplayed.displayedCode = (naturals base).classify := by
  let function := retainedFunction (scope := innerScope) leafErase innerExternal checkedTerminal.code
    checkedTerminal.witness innerSelection.value innerSelection.displayed
  let site := function.thenMap (applicationBase (scope := innerScope) leafErase innerExternal
    checkedTerminal.code secondNumeral)
  exact (innerSelection.result_code secondNumeral secondMember inner_result_aligns second_native inner_result_agrees).trans
    ((congrArg site.thenMap inner_body_is_flat).trans (natural_code site))
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample
