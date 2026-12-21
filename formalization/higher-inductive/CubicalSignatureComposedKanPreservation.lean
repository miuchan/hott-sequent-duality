import CubicalPresheafSigmaKan

namespace NatCubical.Glue.Sections.SignatureComposedKanPreservation

universe u v

variable {A B C Q R S : Presheaf.{u}} {index : Map A B} {nextIndex : Map Q R}
  {total : Map C A} {nextTotal : Map S Q} {base : Map B R}
  (below : FamilyMap index nextIndex base) (above : FamilyMap total nextTotal below.value)

/-- Assemble the two actual fibre comparisons over the composite
    projection, retaining the original total map. -/
def map : FamilyMap (total.thenMap index) (nextTotal.thenMap nextIndex) base :=
  ⟨above.value, fun point => (congrArg nextIndex.apply (above.over point)).trans (below.over (total.apply point))⟩

private theorem firstBox_commutes {d : Nat} (box : Box (total.thenMap index) d) :
    below.mapBox (DependentSum.firstBox box) = DependentSum.firstBox ((map below above).mapBox box) := by
  refine Box.ext_components (left := below.mapBox (DependentSum.firstBox box))
    (right := DependentSum.firstBox ((map below above).mapBox box)) rfl rfl (above.over box.cap).symm ?_
  intro e sub visible _
  exact (above.over (box.side.value sub visible)).symm

variable (firstKan : Kan Cofibrations.original index) (nextFirstKan : Kan Cofibrations.original nextIndex)
  (firstKeeps : below.Preserves firstKan nextFirstKan)

include firstKeeps in
private theorem secondBox_commutes {d : Nat} (box : Box (total.thenMap index) d)
    (ok : Cofibrations.original.allows box.extent) :
    above.mapBox (DependentSum.secondBox firstKan box ok) =
      DependentSum.secondBox nextFirstKan ((map below above).mapBox box) ok := by
  apply Box.ext_components
  · exact (FamilyMap.Preserves.filling below firstKeeps (fun _ => ⟨.literal 0 false, rfl⟩)
      (DependentSum.firstBox box) ok).trans
      (nextFirstKan.cchmFilling.fill_equal (firstBox_commutes below above box) ok ok)
  · rfl
  · rfl
  · intros
    rfl

variable (secondKan : Kan Cofibrations.original total) (nextSecondKan : Kan Cofibrations.original nextTotal)
  (secondKeeps : above.Preserves secondKan nextSecondKan)

include firstKeeps secondKeeps in
/-- Preservation of chosen Kan operations for the two projections
    passes to their composite, using the whole first filler. -/
theorem preserves :
    (map below above).Preserves (DependentSum.composedKan firstKan secondKan)
      (DependentSum.composedKan nextFirstKan nextSecondKan) := by
  intro d box ok
  exact (secondKeeps (DependentSum.secondBox firstKan box ok) ok).trans
    (nextSecondKan.compose_equal (secondBox_commutes below above firstKan nextFirstKan firstKeeps box ok) ok ok)

end NatCubical.Glue.Sections.SignatureComposedKanPreservation
