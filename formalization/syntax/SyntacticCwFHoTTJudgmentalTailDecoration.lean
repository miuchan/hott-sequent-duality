import SyntacticCwFHammockMovingEndpointTail
import SyntacticCwFHoTTJudgmentalDecoratedZigzags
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

private abbrev D := Judgmental.category

variable {H T : SortCategory.{0,0}} (seam : Functor H WeakArrow.category) (tip : Functor H D)
  (start : Functor T D)

/-- The old selected weak arrow, read in the actual joint diagram. -/
def joinedSeam : Functor (MovingEndpointTail.category tip start) WeakArrow.category :=
  (MovingEndpointTail.forget tip start).comp seam

private noncomputable abbrev First := MovingEndpointTail.category ((project seam).comp tip) start
private noncomputable abbrev Next := Decoration.category (joinedSeam seam tip start)

/-- Decorate the same original chosen seam after joining the entire tail. -/
noncomputable def decorateAfterTail : Functor (First seam tip start) (Next seam tip start) where
  obj point := ⟨⟨point.old.diagram, point.tail, point.joint⟩, point.old.reversed⟩
  map move := ⟨⟨move.old.diagram, move.tail, move.joint⟩, move.old.reversed, move.old.agreed⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Reorder the same tail and seam data in the opposite direction. -/
noncomputable def decorateBeforeTail : Functor (Next seam tip start) (First seam tip start) where
  obj point := ⟨⟨point.diagram.old, point.reversed⟩, point.diagram.tail, point.diagram.joint⟩
  map move := ⟨⟨move.diagram.old, move.reversed, move.agreed⟩, move.diagram.tail, move.diagram.joint⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem decorateAfterTail_before :
    (decorateAfterTail seam tip start).comp (decorateBeforeTail seam tip start) =
      Nerve.identity (First seam tip start) := by
  apply Functor.ext_pointwise
  · rintro ⟨⟨_, _⟩, _, _⟩
    rfl
  · rintro ⟨⟨_, _⟩, _, _⟩ ⟨⟨_, _⟩, _, _⟩ ⟨⟨_, _, _⟩, _, _⟩
    rfl

theorem decorateBeforeTail_after :
    (decorateBeforeTail seam tip start).comp (decorateAfterTail seam tip start) =
      Nerve.identity (Next seam tip start) := by
  apply Functor.ext_pointwise
  · rintro ⟨⟨_, _, _⟩, _⟩
    rfl
  · rintro ⟨⟨_, _, _⟩, _⟩ ⟨⟨_, _, _⟩, _⟩ ⟨⟨_, _, _⟩, _, _⟩
    rfl

/-- Forget the decoration, preserving both original diagrams and
    their literal common vertex and common ladder component. -/
noncomputable def forgetJoined :
    Functor (First seam tip start) (MovingEndpointTail.category tip start) where
  obj point := ⟨point.old.diagram, point.tail, point.joint⟩
  map move := ⟨move.old.diagram, move.tail, move.joint⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem forgetJoined_eq :
    forgetJoined seam tip start =
      (decorateAfterTail seam tip start).comp (project (joinedSeam seam tip start)) := rfl

/-- Removing the constructive reversal is inverted by realization
    even after any actual diagram tail is joined at a moving vertex. -/
noncomputable def realizedJoinedProjection :
    Inverse (nativeRealization.functor.map (Simplicial.nerveMap (forgetJoined seam tip start))) := by
  let r := nativeRealization.nerveFunctor
  let after := decorateAfterTail seam tip start
  let before := decorateBeforeTail seam tip start
  let forget := project (joinedSeam seam tip start)
  have interchange : Inverse (r.map after) :=
    ⟨r.map before,
      (r.map_comp after before).symm.trans
        ((congrArg r.map (decorateAfterTail_before seam tip start)).trans (r.map_id _)),
      (r.map_comp before after).symm.trans
        ((congrArg r.map (decorateBeforeTail_after seam tip start)).trans (r.map_id _))⟩
  have gone : Inverse (r.map forget) := realizedProjection (joinedSeam seam tip start) nativeRealization
  have comparison := (congrArg r.map (forgetJoined_eq seam tip start)).trans (r.map_comp after forget)
  change Inverse (r.map (forgetJoined seam tip start))
  rw [comparison]
  exact composeInverse interchange gone

end SyntacticCwF.HoTTComprehension.Judgmental.FunctionalReversals.Decoration
