import SyntacticCwFHammockSignedPrefixStageLift
import SyntacticCwFHammockPrefixSuccessorCharts

namespace SyntacticCwF.Hammock.SignedPrefixSuccessorLift

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation Inverse)
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialWeightSkeleta (subobjectInclusion)
open SignatureRoofLocalizedRepresentable (roofs)
open CoherentSection (testDiagram testProjection)
open DerivedRoofEntrance (Entrance)
open CoherentCells (weightTarget)
open PrefixSuccessorCharts (History Routes stage ambient prior)

universe u
noncomputable section

set_option maxHeartbeats 2000000

variable {C : SortCategory.{u,u}} (M : Marking C) (X : C.Obj)

private abbrev retag {m n : Nat} (same : m = n) : Transformation (stage M X m) (stage M X n) :=
  subobjectInclusion (RepresentableWeight.weight M X) fun _ known => same ▸ known

private def routes (width : Nat) : Routes M X width where
  newChart h := compose (SignedPrefixStageLift.newChart M X h.val) (retag M X (congrArg (· + 1) h.property.1))
  reads h := SignedPrefixStageLift.newChart_reads M X h.val
  unit_old h _ _ a unit := by
    have inside := (SignedPrefixStageLift.inBoundary_iff M X h.val a h.property.2).mp unit
    exact Nat.le_trans inside (Nat.le_of_eq h.property.1)

variable (d : Entrance M X)
  (locality : ∀ {Y Z} (f : C.Hom Y Z), M.weak f →
    Inverse (nativeRealization.functor.map ((roofs M X).map f)))
  {width : Nat}
  (lower : Transformation (stage M X width) (testDiagram M X d))
  (over : compose lower (testProjection M X d) = compose (ambient M X width) (weightTarget M X))

private abbrev retagLower (h : History width) := compose (retag M X h.property.1) lower

private def chosen (h : History width) :=
  SignedPrefixStageLift.extendChart M X h.val d locality h.property.2 (retagLower M X d lower h)
    (congrArg (compose (retag M X h.property.1)) over)

private abbrev lifted (h : History width) := (chosen M X d locality lower over h).map

private theorem boundary : PrefixSuccessorCharts.BoundaryAgreement M X (routes M X width) lower
    (lifted M X d locality lower over) := by
  intro h Y n a inside
  have readWidth : (Word.FinalForward.before
      (((SignedPrefixStageLift.renderWeight M X h.val).component Y).apply a).1).length ≤ h.val.length :=
    h.property.1.symm ▸ inside
  have unit := (SignedPrefixStageLift.inBoundary_iff M X h.val a h.property.2).mpr readWidth
  exact congrArg (fun t => (t.component Y).apply ⟨a, unit⟩) (chosen M X d locality lower over h).restricts

/-- The exact successor lift across all last-backward charts, relative
    to the entire chosen map on shorter represented prefixes. -/
def step : Transformation (stage M X (width+1)) (testDiagram M X d) :=
  PrefixSuccessorCharts.glue M X (routes M X width) lower (lifted M X d locality lower over)
    (boundary M X d locality lower over)

theorem step_prior : compose (prior M X width) (step M X d locality lower over) = lower :=
  PrefixSuccessorCharts.glue_prior M X (routes M X width) lower (lifted M X d locality lower over)
    (boundary M X d locality lower over)

theorem step_over :
    compose (step M X d locality lower over) (testProjection M X d) =
      compose (ambient M X (width+1)) (weightTarget M X) :=
  PrefixSuccessorCharts.glue_over M X (routes M X width) lower (lifted M X d locality lower over)
    (boundary M X d locality lower over) (testProjection M X d)
    (compose (ambient M X (width+1)) (weightTarget M X)) over
    (fun h => (chosen M X d locality lower over h).projects.trans (SignedPrefixStageLift.receiving_reads M X h.val).symm)

end
end SyntacticCwF.Hammock.SignedPrefixSuccessorLift
