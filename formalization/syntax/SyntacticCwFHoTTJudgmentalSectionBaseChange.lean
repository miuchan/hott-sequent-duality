import SyntacticCwFHoTTJudgmentalFibrantSliceRoofs
import SyntacticCwFHoTTJudgmentalFibrantSliceBaseChange
import CubicalSignatureCocycleNerveInitiality

namespace SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Cocycle)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureCocycleNerveInitiality (mapEndpoints)
open NatCubical.Glue.Sections.SignatureIdentityTelescopeSectionRoofs (sections)

variable {S B : TelescopeContext} (u : Judgmental.Arrow S B)

/-- The actual terminal object after base change maps canonically and
    invertibly to the terminal object of the new slice. -/
noncomputable def terminalComparisonInverse :
    Inverse (E := category S) (toTerminal (BaseChange.object u (terminal B))) := by
  let selected := (BaseChange.selected u (terminal B)).square
  let standard := identityPullback (D := Judgmental.category) u
  let compared := comparePullbacks selected standard
  have reads : compared.forward = selected.left :=
    (Judgmental.category.then_id compared.forward).symm.trans compared.readsLeft
  have under : Judgmental.comp compared.inverse.inv selected.left = Judgmental.category.id S :=
    (congrArg (Judgmental.comp compared.inverse.inv) reads).symm.trans compared.inverse.inv_forward
  let lift : Arrow (terminal S) (BaseChange.object u (terminal B)) := ⟨compared.inverse.inv, under⟩
  refine ⟨lift, Arrow.ext ?_, Arrow.ext ?_⟩
  · change Judgmental.comp selected.left compared.inverse.inv = Judgmental.category.id selected.apex
    rw [← reads]
    exact compared.inverse.forward_inv
  · exact under

/-- Section cocycles reindex along a base map through the actual base-change
    functor on fibrant slices. The source endpoint comparison is marked
    because it is the checked terminal isomorphism. -/
noncomputable def reindexSliceRoofs (target : Object B) :
    Functor (Cocycle.category (D := category B) Marked (terminal B) target)
      (Cocycle.category (D := category S) Marked (terminal S) (BaseChange.object u target)) :=
  mapEndpoints (C := category B) (D := category S) Marked Marked (hypercovers S) (BaseChange.functor u)
    (fun arrow marked => BaseChange.preservesMarked u arrow marked)
    (toTerminal (BaseChange.object u (terminal B))) ((category S).id (BaseChange.object u target))
    ((hypercovers S).isomorphisms ⟨terminalComparisonInverse u⟩)

/-- Reindex the original strict section roofs. Their comparison to slice
    cocycles is strict in every nerve degree. -/
noncomputable def reindexSectionRoofs (target : Object B) :
    Functor (sections (D := Judgmental.category) RoofDenominator (over := target.projection))
      (sections (D := Judgmental.category) RoofDenominator (over := (BaseChange.object u target).projection)) :=
  ((readSectionRoofs target).comp (reindexSliceRoofs u target)).comp (writeSectionRoofs (BaseChange.object u target))

/-- Reading after reindexing ambient section roofs gives exactly the same
    simplex as reindexing the corresponding slice cocycle. -/
theorem reindexSectionRoofs_simplex (target : Object B) {degree : Nat}
    (simplex : Nerve.Simplex (sections (D := Judgmental.category) RoofDenominator (over := target.projection)) degree) :
    Nerve.map (readSectionRoofs (BaseChange.object u target)) (Nerve.map (reindexSectionRoofs u target) simplex) =
      Nerve.map (reindexSliceRoofs u target) (Nerve.map (readSectionRoofs target) simplex) := by
  rw [reindexSectionRoofs]
  change Nerve.map (readSectionRoofs (BaseChange.object u target))
    (Nerve.map (writeSectionRoofs (BaseChange.object u target))
      (Nerve.map (reindexSliceRoofs u target) (Nerve.map (readSectionRoofs target) simplex))) = _
  exact read_write_simplex _

end SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice
