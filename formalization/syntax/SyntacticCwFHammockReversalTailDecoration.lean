import SyntacticCwFHammockMovingEndpointTail
import SyntacticCwFHammockReversalDecoration

namespace SyntacticCwF.Hammock.Reversals.Decoration

open SyntacticCwF.Hammock
open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection
  (composeInverse)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial Realization)

universe u v w

variable {C H J : SortCategory.{u,u}} {M : Marking C}
  (V : ∀ {A B : C.Obj}, C.Hom A B → Prop)
  (good : ∀ {A X Y : C.Obj}, C.Hom A X → C.Hom A Y → Prop)
  (seam : Functor H (WeakArrow.category M)) (tip : Functor H C)
  (start : Functor J C)

/-- The old selected weak arrow, read in the actual joint diagram. -/
def joinedSeam : Functor (MovingEndpointTail.category tip start) (WeakArrow.category M) :=
  (MovingEndpointTail.forget tip start).comp seam

private abbrev First := MovingEndpointTail.category ((project V good seam).comp tip) start
private abbrev Next := category V good (joinedSeam seam tip start)

/-- Decorate the same original chosen seam after joining the entire tail. -/
def decorateAfterTail : Functor (First V good seam tip start) (Next V good seam tip start) where
  obj point := ⟨⟨point.old.diagram, point.tail, point.joint⟩, point.old.reversal⟩
  map move := ⟨⟨move.old.diagram, move.tail, move.joint⟩, move.old.reversal, move.old.agrees⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Reorder the same tail and seam data in the opposite direction. -/
def decorateBeforeTail : Functor (Next V good seam tip start) (First V good seam tip start) where
  obj point := ⟨⟨point.diagram.old, point.reversal⟩, point.diagram.tail, point.diagram.joint⟩
  map move := ⟨⟨move.diagram.old, move.reversal, move.agrees⟩, move.diagram.tail, move.diagram.joint⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem decorateAfterTail_before :
    (decorateAfterTail V good seam tip start).comp (decorateBeforeTail V good seam tip start) =
      Nerve.identity (First V good seam tip start) := by
  apply Functor.ext_pointwise
  · rintro ⟨⟨_, _⟩, _, _⟩
    rfl
  · rintro ⟨⟨_, _⟩, _, _⟩ ⟨⟨_, _⟩, _, _⟩ ⟨⟨_, _, _⟩, _, _⟩
    rfl

theorem decorateBeforeTail_after :
    (decorateBeforeTail V good seam tip start).comp (decorateAfterTail V good seam tip start) =
      Nerve.identity (Next V good seam tip start) := by
  apply Functor.ext_pointwise
  · rintro ⟨⟨_, _, _⟩, _⟩
    rfl
  · rintro ⟨⟨_, _, _⟩, _⟩ ⟨⟨_, _, _⟩, _⟩ ⟨⟨_, _, _⟩, _, _⟩
    rfl

/-- Forget the decoration, preserving both original diagrams and
    their literal common vertex and common ladder component. -/
def forgetJoined :
    Functor (First V good seam tip start) (MovingEndpointTail.category tip start) where
  obj point := ⟨point.old.diagram, point.tail, point.joint⟩
  map move := ⟨move.old.diagram, move.tail, move.joint⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem forgetJoined_eq :
    forgetJoined V good seam tip start =
      (decorateAfterTail V good seam tip start).comp (project V good (joinedSeam seam tip start)) := rfl

variable {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)
  (sys : ReversalSystem M V good)

/-- Removing the constructive reversal is inverted by realization
    even after any actual diagram tail is joined at a moving vertex. -/
def realizedJoinedProjection :
    Inverse (eval.functor.map (Simplicial.nerveMap (forgetJoined V good seam tip start))) := by
  let r := eval.nerveFunctor
  let after := decorateAfterTail V good seam tip start
  let before := decorateBeforeTail V good seam tip start
  let forget := project V good (joinedSeam seam tip start)
  have interchange : Inverse (r.map after) :=
    ⟨r.map before,
      (r.map_comp after before).symm.trans
        ((congrArg r.map (decorateAfterTail_before V good seam tip start)).trans (r.map_id _)),
      (r.map_comp before after).symm.trans
        ((congrArg r.map (decorateBeforeTail_after V good seam tip start)).trans (r.map_id _))⟩
  have gone : Inverse (r.map forget) := realizedProjection sys eval
  have comparison := (congrArg r.map (forgetJoined_eq V good seam tip start)).trans (r.map_comp after forget)
  change Inverse (r.map (forgetJoined V good seam tip start))
  exact comparison.symm ▸ composeInverse interchange gone

end SyntacticCwF.Hammock.Reversals.Decoration
