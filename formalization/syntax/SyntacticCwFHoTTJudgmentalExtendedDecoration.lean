import SyntacticCwFHammockMovingEndpointLeg
import SyntacticCwFHoTTJudgmentalDecoratedZigzags
import SyntacticCwFHoTTJudgmentalHammockRoofWords
import CubicalSignatureSimplicialFibrantReduction

namespace SyntacticCwF.HoTTComprehension.Judgmental.FunctionalReversals.Decoration

open SyntacticCwF.Hammock
open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection
  (composeInverse)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction (nativeRealization)
open NatCubical.Glue.Sections

private abbrev D := Judgmental.category
private abbrev M := HammockRoofWords.contextualMarking

variable {H : SortCategory.{0,0}} (seam : Functor H WeakArrow.category) (tip : Functor H D)
  (Y : TelescopeContext) (direction : Direction)

/-- The original selected weak arrow after one signed extension at the
    moving tip. Its endpoints and both vertical square arrows are unchanged. -/
def extendedSeam : Functor (MovingEndpointLeg.category M tip Y direction) WeakArrow.category :=
  (MovingEndpointLeg.forget M tip Y direction).comp seam

private noncomputable abbrev After :=
  MovingEndpointLeg.category M ((project seam).comp tip) Y direction

private noncomputable abbrev Before :=
  Decoration.category (extendedSeam seam tip Y direction)

/-- Read the same signed extension by recording its functional reversal
    after the additional leg. -/
noncomputable def decorateAfterLeg : Functor (After seam tip Y direction) (Before seam tip Y direction) where
  obj point := ⟨⟨point.old.diagram, point.leg⟩, point.old.reversed⟩
  map step := ⟨⟨step.old.diagram, step.square⟩, step.old.reversed, step.old.agreed⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Read the same diagram by recording the functional reversal before
    adjoining the new signed leg. -/
noncomputable def decorateBeforeLeg : Functor (Before seam tip Y direction) (After seam tip Y direction) where
  obj point := ⟨⟨point.diagram.old, point.reversed⟩, point.diagram.leg⟩
  map step := ⟨⟨step.diagram.old, step.reversed, step.agreed⟩, step.diagram.square⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem decorateAfterLeg_before :
    (decorateAfterLeg seam tip Y direction).comp (decorateBeforeLeg seam tip Y direction) =
      Nerve.identity (After seam tip Y direction) := by
  apply Functor.ext_pointwise
  · rintro ⟨⟨_, _⟩, _⟩
    rfl
  · rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ ⟨⟨_, _, _⟩, _⟩
    rfl

theorem decorateBeforeLeg_after :
    (decorateBeforeLeg seam tip Y direction).comp (decorateAfterLeg seam tip Y direction) =
      Nerve.identity (Before seam tip Y direction) := by
  apply Functor.ext_pointwise
  · rintro ⟨⟨_, _⟩, _⟩
    rfl
  · rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _, _⟩
    rfl

/-- Forget only the reversal, preserving the original old diagram,
    appended leg and strict ladder square. -/
noncomputable def forgetExtended :
    Functor (After seam tip Y direction) (MovingEndpointLeg.category M tip Y direction) where
  obj point := ⟨point.old.diagram, point.leg⟩
  map step := ⟨step.old.diagram, step.square⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem forgetExtended_eq :
    forgetExtended seam tip Y direction =
      (decorateAfterLeg seam tip Y direction).comp (project (extendedSeam seam tip Y direction)) := rfl

/-- After adjoining either signed leg, the actual reversal projection
    is still inverted by native realization. The new leg survives unchanged. -/
noncomputable def realizedExtendedProjection :
    Inverse (nativeRealization.functor.map (Simplicial.nerveMap (forgetExtended seam tip Y direction))) := by
  let r := nativeRealization.nerveFunctor
  let after := decorateAfterLeg seam tip Y direction
  let before := decorateBeforeLeg seam tip Y direction
  let forget := project (extendedSeam seam tip Y direction)
  have interchange : Inverse (r.map after) :=
    ⟨r.map before,
      (r.map_comp after before).symm.trans
        ((congrArg r.map (decorateAfterLeg_before seam tip Y direction)).trans (r.map_id _)),
      (r.map_comp before after).symm.trans
        ((congrArg r.map (decorateBeforeLeg_after seam tip Y direction)).trans (r.map_id _))⟩
  have gone : Inverse (r.map forget) := realizedProjection (extendedSeam seam tip Y direction) nativeRealization
  have comparison : r.map (forgetExtended seam tip Y direction) =
      SignatureSimplicialKanHomotopyCategory.category.thenDo (r.map after) (r.map forget) :=
    (congrArg r.map (forgetExtended_eq seam tip Y direction)).trans (r.map_comp after forget)
  change Inverse (r.map (forgetExtended seam tip Y direction))
  rw [comparison]
  exact composeInverse interchange gone

end SyntacticCwF.HoTTComprehension.Judgmental.FunctionalReversals.Decoration
