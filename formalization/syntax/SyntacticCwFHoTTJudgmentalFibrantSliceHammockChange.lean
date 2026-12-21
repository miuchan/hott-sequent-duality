import SyntacticCwFHammockRoofNaturality
import SyntacticCwFHoTTJudgmentalFibrantSliceAcyclicHammockEquivalence
import SyntacticCwFHoTTJudgmentalFibrantSliceBaseChange

namespace SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice.BaseChange

open SyntacticCwF.Hammock (mappingSpace mapMappingSpace)
open SyntacticCwF.Hammock.RoofWords (mapRoof toHammock_natural)
open HammockRoofWords (sliceMarking sliceWeakRoofs sliceAcyclicRoofs sliceWeakRefinement_marked
  sliceAcyclicRefinement_marked sliceWeakToHammock sliceAcyclicToHammock)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)

variable {B S : TelescopeContext} (u : Judgmental.Arrow S B)
  (X Y : Object B)

noncomputable def mapWeakRoofs :
    Functor (sliceWeakRoofs X Y) (sliceWeakRoofs (object u X) (object u Y)) :=
  mapRoof (functor u) (fun {_ _} f => Weak f) (fun {_ _} f => Weak f) (preservesWeak u) X Y

noncomputable def mapAcyclicRoofs :
    Functor (sliceAcyclicRoofs X Y) (sliceAcyclicRoofs (object u X) (object u Y)) :=
  mapRoof (functor u) (fun {_ _} f => Marked f) (fun {_ _} f => Marked f) (preservesMarked u) X Y

noncomputable def reindexHammock :
    Simplicial.Map (mappingSpace (sliceMarking B) X Y)
      (mappingSpace (sliceMarking S) (object u X) (object u Y)) :=
  mapMappingSpace (M := sliceMarking B) (sliceMarking S) (functor u) (preservesWeak u) X Y

/-- Base change along an arbitrary context substitution commutes on the
    nose with entering the hammock from the actual weak-roof nerve. -/
theorem weakRoofHammock_natural :
    (sliceWeakToHammock X Y).thenMap (reindexHammock u X Y) =
      (Simplicial.nerveMap (mapWeakRoofs u X Y)).thenMap (sliceWeakToHammock (object u X) (object u Y)) :=
  toHammock_natural (functor u) _ _ (preservesWeak u) X Y (sliceMarking B) (sliceMarking S) (preservesWeak u)
    sliceWeakRefinement_marked sliceWeakRefinement_marked (fun _ proof => proof) (fun _ proof => proof)

/-- The square for acyclic displayed roofs keeps their original
    two projections through the chosen pullback. -/
theorem acyclicRoofHammock_natural :
    (sliceAcyclicToHammock X Y).thenMap (reindexHammock u X Y) =
      (Simplicial.nerveMap (mapAcyclicRoofs u X Y)).thenMap (sliceAcyclicToHammock (object u X) (object u Y)) :=
  toHammock_natural (functor u) _ _ (preservesMarked u) X Y (sliceMarking B) (sliceMarking S) (preservesWeak u)
    sliceAcyclicRefinement_marked sliceAcyclicRefinement_marked (fun _ proof => proof.2) (fun _ proof => proof.2)

end SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice.BaseChange
