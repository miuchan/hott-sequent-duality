import SyntacticCwFHammockSaturatedDerivedAgreement

namespace SyntacticCwF.Hammock.SaturatedDerivedAgreement

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open GuardedCarrierReflection
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialKanHomotopyCategory renaming unit → completionUnit
open SignatureSimplicialFunctorialHornCompletion (completeStrict completeStrict_reads)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialNamedHomotopyFibre (targetInverse)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (X Y : C.Obj) (d : DerivedRoofEntrance.Entrance M X)

private abbrev R := nativeRealization.functor
private abbrev K := SignatureSimplicialKanHomotopyCategory.category

/-- A strict equivalence of the literal original-roof entrance into the
    saturated hammock gives the same equivalence for the composite
    of the chosen original entrance and completed saturation map. -/
def comparisonInverse (literal : Inverse (R.map (SaturatedRoofs.entrance M X Y))) :
    Inverse (K.thenDo (R.map ((d.maps M X).component Y)) (R.map (completeStrict (saturationMap M X Y)))) := by
  let source := (d.maps M X).component Y
  let next := completeStrict (saturationMap M X Y)
  let witness := Classical.choice (agrees M X d Y)
  have reads := (R.map_comp source next).symm.trans (nativeRealization.homotopy witness)
  exact reads.symm ▸ nativeRealization.composed literal (targetInverse (Y := mappingSpace (SaturatedRoofs.marking M) X Y))

/-- Widening is a weak equivalence before completion precisely to the
    extent needed here: its exact completed map inherits the inverse
    from completion-unit naturality. -/
def completedSaturationInverse (raw : Inverse (R.map (saturationMap M X Y))) :
    Inverse (R.map (completeStrict (saturationMap M X Y))) := by
  let p := saturationMap M X Y
  let i := completionUnit (mappingSpace M X Y)
  let j := completionUnit (mappingSpace (SaturatedRoofs.marking M) X Y)
  have square := (R.map_comp p j).symm.trans
    ((congrArg R.map (completeStrict_reads p).symm).trans (R.map_comp i (completeStrict p)))
  exact InvertibleSquare.bottom square targetInverse targetInverse raw

/-- The actual derived original entrance is fully inverted when both
    the literal saturated entrance and the original marking change are. -/
def originalEntranceInverse
    (literal : Inverse (R.map (SaturatedRoofs.entrance M X Y)))
    (saturation : Inverse (R.map (saturationMap M X Y))) :
    Inverse (R.map ((d.maps M X).component Y)) :=
  let f := R.map ((d.maps M X).component Y)
  let g := R.map (completeStrict (saturationMap M X Y))
  InvertibleSquare.top (K.id_then (K.thenDo f g)).symm
    ⟨_, K.id_then _, K.id_then _⟩ (completedSaturationInverse M X Y saturation)
    (comparisonInverse M X Y d literal)

end
end SyntacticCwF.Hammock.SaturatedDerivedAgreement
