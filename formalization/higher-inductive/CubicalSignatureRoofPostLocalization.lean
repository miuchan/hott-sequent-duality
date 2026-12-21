import CubicalSignatureCocycleNerveInitiality
import CubicalSignatureMarkedRoofTargetChange
import CubicalSignatureGuardedCarrierReflection

namespace NatCubical.Glue.Sections.SignatureRoofPostLocalization

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle HypercoverSystem)
open RoofLocalization (Functor Transformation Inverse)
open GuardedCarrierReflection (mapInverse)
open GuardedCarrierReflection.Localization (category includeMaps descend)
open GuardedHomotopyZigzags (SimplicialZigzag)
open SignatureMarkedRoofTargetChange (post pull sourceHomotopy targetHomotopy)
open RoofNerves

universe u v

noncomputable section

variable {C : SortCategory.{u,v}} (weak : ∀ {A B : C.Obj}, C.Hom A B → Prop) (source : C.Obj)

private abbrev Roofs (target : C.Obj) := Cocycle.category weak source target

private def comparisons (first next : C.Obj) : Setoid (Functor (Roofs weak source first) (Roofs weak source next)) where
  r := SimplicialZigzag
  iseqv := ⟨SimplicialZigzag.refl, SimplicialZigzag.reverse, SimplicialZigzag.trans⟩

private def image {first next : C.Obj} (map : Functor (Roofs weak source first) (Roofs weak source next)) :
    Quotient (comparisons weak source first next) := Quotient.mk _ map

private def compose {first middle next : C.Obj}
    (one : Quotient (comparisons weak source first middle)) (two : Quotient (comparisons weak source middle next)) :
    Quotient (comparisons weak source first next) :=
  Quotient.liftOn one
    (fun f => Quotient.liftOn two (fun g => image weak source (f.comp g))
      (fun _ _ path => Quotient.sound (path.whiskerBefore f)))
    (fun _ _ path => Quotient.inductionOn two fun g => Quotient.sound (path.whiskerAfter g))

/-- Arrows are functors of actual roof categories modulo simplicial
    homotopy zigzags, formed before any groupoid completion. -/
def actions : SortCategory where
  Obj := C.Obj
  Hom := fun first next => Quotient (comparisons weak source first next)
  id target := image weak source (Nerve.identity (Roofs weak source target))
  thenDo := compose weak source
  id_then f := Quotient.inductionOn f (fun _ => rfl)
  then_id f := Quotient.inductionOn f (fun _ => rfl)
  assoc f g h := Quotient.inductionOn f fun _ => Quotient.inductionOn g fun _ =>
    Quotient.inductionOn h fun _ => rfl

private def postId (target : C.Obj) :
    Transformation (Nerve.identity (Roofs weak source target)) (post weak source (C.id target)) where
  component roof := ⟨C.id roof.apex, C.id_then _, (C.id_then _).trans (C.then_id _)⟩
  natural move := Cocycle.Refinement.ext weak ((C.then_id move.value).trans (C.id_then move.value).symm)

private def postCompose {A B D : C.Obj} (first : C.Hom A B) (next : C.Hom B D) :
    Transformation ((post weak source first).comp (post weak source next))
      (post weak source (C.thenDo first next)) where
  component roof := ⟨C.id roof.apex, C.id_then _, (C.id_then _).trans (C.assoc roof.right first next).symm⟩
  natural move := Cocycle.Refinement.ext weak ((C.then_id move.value).trans (C.id_then move.value).symm)

/-- Postcomposition by a strict arrow acts on the whole target roof nerve. -/
def strict : Functor C (actions weak source) where
  obj := id
  map f := image weak source (post weak source f)
  map_id target := Quotient.sound (.reverse (.step (Nerve.transformationHomotopy (postId weak source target))))
  map_comp first next := Quotient.sound (.reverse (.step (Nerve.transformationHomotopy (postCompose weak source first next))))

variable (system : HypercoverSystem weak)

private def invert {A B : C.Obj} (f : C.Hom A B) (marked : weak f) :
    Inverse ((strict weak source).map f) where
  inv := image weak source (pull weak system f marked source)
  forward_inv := Quotient.sound (.reverse (.step (sourceHomotopy weak system f marked source)))
  inv_forward := Quotient.sound (.step (targetHomotopy weak system f marked source))

/-- Inverting a marked arrow acts by the actual chosen pullback of
    roofs. Its two comparisons hold on all simplices. -/
def localized : Functor (category weak) (actions weak source) :=
  descend weak (strict weak source) (invert weak source system)

theorem localized_graph : (includeMaps weak).comp (localized weak source system) = strict weak source :=
  rfl

include system in
/-- An equality between localized strict arrows gives an all-degree
    comparison of their actual postcomposition functors. -/
theorem ofEquality {A B : C.Obj} (first next : C.Hom A B)
    (same : (includeMaps weak).map first = (includeMaps weak).map next) :
    SimplicialZigzag (post weak source first) (post weak source next) :=
  Quotient.exact (s := comparisons weak source A B) (congrArg (localized weak source system).map same)

/-- An inverse for the postcomposition functor up to simplicial
    homotopy zigzags of the actual roof nerves. -/
structure PostInverse {A B : C.Obj} (f : C.Hom A B) where
  back : Functor (Roofs weak source B) (Roofs weak source A)
  before : SimplicialZigzag ((post weak source f).comp back) (Nerve.identity (Roofs weak source A))
  after : SimplicialZigzag (back.comp (post weak source f)) (Nerve.identity (Roofs weak source B))

/-- Any strict arrow that becomes invertible in ordinary localization
    acts by a homotopy equivalence of the entire target roof nerves.
    This uses functorial postcomposition, not uniqueness of components. -/
def ofInverse {A B : C.Obj} (f : C.Hom A B) (inverse : Inverse ((includeMaps weak).map f)) :
    PostInverse weak source f := by
  let mapped := mapInverse (localized weak source system) inverse
  let back := Classical.choose (Quotient.exists_rep mapped.inv)
  have names := Classical.choose_spec (Quotient.exists_rep mapped.inv)
  refine ⟨back, Quotient.exact (s := comparisons weak source A A) ?_,
    Quotient.exact (s := comparisons weak source B B) ?_⟩
  · exact (congrArg (compose weak source (image weak source (post weak source f))) names).trans mapped.forward_inv
  · exact (congrArg (fun g => compose weak source g (image weak source (post weak source f))) names).trans mapped.inv_forward

end
end NatCubical.Glue.Sections.SignatureRoofPostLocalization
