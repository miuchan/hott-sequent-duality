import SyntacticCwFHammockRoofComparisonOfReversals
import SyntacticCwFHoTTJudgmentalFibrantSliceReversals
import SyntacticCwFHoTTJudgmentalHammockComparison

namespace SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice

open HammockRoofWords (sliceMarking sliceWeakToHammock sliceWeakRefinement_marked)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Inverse)
open NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction (nativeRealization)

variable {B : TelescopeContext}

/-- The original strict weak roofs of any fibrant slice compute its
    full reduced hammock space under native Kan completion. Every
    denominator and every vertical substitution is over the fixed base. -/
noncomputable def weakRoofHammockInverse (X Y : Object B) :
    Inverse (nativeRealization.functor.map (sliceWeakToHammock X Y)) :=
  Hammock.LowCompression.WithReversals.weakRoofInverse (sliceMarking B)
    (hypercovers B) (fun _ proof => proof.2)
    (fun {_ _ _ f g} weak composed => (weak_two_of_three f.value g.value).2.2 weak composed)
    (fun {_ _ _ f g} weak composed => (weak_two_of_three f.value g.value).2.1 weak composed)
    (reversalSystem B) (terminal B) toTerminal
    (fun f g => (toTerminal_unique f).trans (toTerminal_unique g).symm)
    X Y sliceWeakRefinement_marked

end SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice
