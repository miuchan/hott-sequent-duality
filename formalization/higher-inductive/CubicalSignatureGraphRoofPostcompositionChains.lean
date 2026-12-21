import CubicalSignatureGraphRoofPostcomparison
import CubicalSignatureGuardedHomotopyZigzags

namespace NatCubical.Glue.Sections.SignatureGraphRoofPostcomparison

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle HypercoverSystem)
open RoofLocalization (Functor Transformation)
open SignatureMarkedRoofTargetChange (post pull)
open GuardedHomotopyZigzags (SimplicialZigzag)
open RoofNerves

universe u v w x

noncomputable section

variable {S : SortCategory.{u,v}} {C : SortCategory.{w,x}} (view : Functor S C)
    (marked : ∀ {A B}, S.Hom A B → Prop) (weak : ∀ {A B}, C.Hom A B → Prop)
    (preserves : ∀ {A B} (f : S.Hom A B), marked f → weak (view.map f))
    (system : HypercoverSystem (D := S) marked) (X : S.Obj)

/-- One actual graph comparison, including the original universal
    pullback used for its preserving denominator. -/
structure Leg (Y Z : S.Obj) where
  arrow : C.Hom (view.obj Y) (view.obj Z)
  anchor : S.Obj
  apex : S.Obj
  cover : S.Hom anchor Y
  left : S.Hom apex Y
  right : S.Hom apex Z
  cover_marked : marked cover
  left_marked : marked left
  bridge : C.Hom (view.obj anchor) (view.obj apex)
  left_triangle : C.thenDo bridge (view.map left) = view.map cover
  right_triangle : C.thenDo bridge (view.map right) = C.thenDo (view.map cover) arrow
  full : ∀ {A : S.Obj} (p : S.Hom A Y), FullPullback view (system.baseChange p left left_marked).val

namespace Leg

variable {view marked weak system X} {Y Z : S.Obj} (leg : Leg view marked system Y Z)

abbrev original (X : S.Obj) := post weak (view.obj X) leg.arrow

abbrev preserving (X : S.Obj) :=
  (pull marked system leg.left leg.left_marked X).comp (post marked X leg.right)

theorem comparison (X : S.Obj) : SimplicialZigzag
    ((leg.preserving X).comp (render view marked weak preserves X Z))
    ((render view marked weak preserves X Y).comp (leg.original (weak := weak) X)) :=
  .trans (.reverse (.step (preservingHomotopy view marked weak preserves system X leg.arrow leg.cover leg.left leg.right
    leg.cover_marked leg.left_marked leg.bridge leg.left_triangle leg.right_triangle (@leg.full))))
    (.step (unrestrictedHomotopy view marked weak preserves system X leg.arrow leg.cover leg.cover_marked))

end Leg

private def postUnit {C : SortCategory.{w,x}} (weak : ∀ {A B}, C.Hom A B → Prop) (X Y : C.Obj) :
    Transformation (Nerve.identity (Cocycle.category weak X Y)) (post weak X (C.id Y)) where
  component roof := ⟨C.id roof.apex, C.id_then _, (C.id_then _).trans (C.then_id _ )⟩
  natural move := Cocycle.Refinement.ext weak ((C.then_id move.value).trans (C.id_then move.value).symm)

private def postPair {C : SortCategory.{w,x}} (weak : ∀ {A B}, C.Hom A B → Prop) (X : C.Obj)
    {Y Z W : C.Obj} (first : C.Hom Y Z) (next : C.Hom Z W) :
    Transformation ((post weak X first).comp (post weak X next)) (post weak X (C.thenDo first next)) where
  component roof := ⟨C.id roof.apex, C.id_then _, (C.id_then _).trans (C.assoc roof.right first next).symm⟩
  natural move := Cocycle.Refinement.ext weak ((C.then_id move.value).trans (C.id_then move.value).symm)

variable (objects : Nat → S.Obj) (legs : ∀ i, Leg view marked system (objects i) (objects (i+1)))

def originalChain : (n : Nat) → Functor (Cocycle.category weak (view.obj X) (view.obj (objects 0)))
    (Cocycle.category weak (view.obj X) (view.obj (objects n)))
  | 0 => Nerve.identity _
  | n+1 => (originalChain n).comp ((legs n).original (weak := weak) X)

def preservingChain : (n : Nat) → Functor (Cocycle.category marked X (objects 0)) (Cocycle.category marked X (objects n))
  | 0 => Nerve.identity _
  | n+1 => (preservingChain n).comp ((legs n).preserving X)

def originalArrow : (n : Nat) → C.Hom (view.obj (objects 0)) (view.obj (objects n))
  | 0 => C.id _
  | n+1 => C.thenDo (originalArrow n) (legs n).arrow

/-- Successive graph comparisons paste by pre- and postwhiskering on
    the whole refinement nerves, at every simplicial degree. -/
theorem chainComparison (n : Nat) : SimplicialZigzag
    ((preservingChain view marked system X objects legs n).comp (render view marked weak preserves X (objects n)))
    ((render view marked weak preserves X (objects 0)).comp (originalChain view marked weak system X objects legs n)) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    exact .trans ((legs n).comparison (weak := weak) preserves X |>.whiskerBefore
        (preservingChain view marked system X objects legs n))
      (ih.whiskerAfter ((legs n).original (weak := weak) X))

private theorem collapse (n : Nat) : SimplicialZigzag (originalChain view marked weak system X objects legs n)
    (post weak (view.obj X) (originalArrow view marked system objects legs n)) := by
  induction n with
  | zero => exact .step (Nerve.transformationHomotopy (postUnit weak (view.obj X) _))
  | succ n ih =>
    exact .trans (ih.whiskerAfter ((legs n).original (weak := weak) X))
      (.step (Nerve.transformationHomotopy (postPair weak (view.obj X)
        (originalArrow view marked system objects legs n) (legs n).arrow)))

/-- Compare the successive preserving graph actions to postcomposition
    by the whole original composite, retaining all the strict nerves. -/
theorem compositeComparison (n : Nat) : SimplicialZigzag
    ((preservingChain view marked system X objects legs n).comp (render view marked weak preserves X (objects n)))
    ((render view marked weak preserves X (objects 0)).comp
      (post weak (view.obj X) (originalArrow view marked system objects legs n))) :=
  .trans (chainComparison view marked weak preserves system X objects legs n)
    ((collapse view marked weak system X objects legs n).whiskerBefore (render view marked weak preserves X (objects 0)))

end
end NatCubical.Glue.Sections.SignatureGraphRoofPostcomparison
