import SyntacticCwFHoTTJudgmentalFibrantSliceHammockEquivalence
import SyntacticCwFHoTTJudgmentalFibrantSliceAcyclicRoofs

namespace SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice

open HammockRoofWords (sliceAcyclicToHammock sectionToHammock functionalSectionToHammock)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Inverse)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction (nativeRealization)

variable {B : TelescopeContext}

/-- The original strict roof entrance with displayed acyclic denominators
    computes the full reduced hammock space for any endpoints in the slice. -/
noncomputable def acyclicRoofHammockInverse (X Y : Object B) :
    Inverse (nativeRealization.functor.map (sliceAcyclicToHammock X Y)) :=
  FunctionalReplacement.acyclicToHammock_include X Y ▸ nativeRealization.composed
    (FunctionalReplacement.realizedAcyclicInclusionInverse X Y) (weakRoofHammockInverse X Y)

/-- The same comparison at the literal terminal source uses the actual
    original acyclic section roofs over the held base. -/
noncomputable def sectionHammockInverse (P : Object B) :
    Inverse (nativeRealization.functor.map (sectionToHammock P)) :=
  acyclicRoofHammockInverse (terminal B) P

open SectionRoofReplacement

/-- The original functional section roofs give the same realized
    hammock space via their entrance with the displayed left leg. -/
noncomputable def functionalSectionHammockInverse (P : Object B) :
    Inverse (nativeRealization.functor.map (functionalSectionToHammock P)) := by
  let r := nativeRealization.nerveFunctor
  let toAcyclic := functionalAcyclic P
  let replacement := replaceAcyclic P
  have comparison : Inverse (r.map toAcyclic) :=
    ⟨r.map replacement,
      (r.map_comp toAcyclic replacement).symm.trans
        ((nativeRealization.homotopy (Simplicial.nerveHomotopy (functionalAcyclicHomotopy P))).symm.trans
          (r.map_id _)),
      (r.map_comp replacement toAcyclic).symm.trans
        ((nativeRealization.homotopy (Simplicial.nerveHomotopy (acyclicHomotopy P))).symm.trans
          (r.map_id _))⟩
  exact nativeRealization.composed comparison (sectionHammockInverse P)

end SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice
