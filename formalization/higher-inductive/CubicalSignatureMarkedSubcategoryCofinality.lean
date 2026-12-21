import CubicalSignatureMarkedComma
import CubicalSignatureCocycleNerveInitiality

namespace NatCubical.Glue.Sections.SignatureMarkedSubcategoryCofinality

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open GuardedCarrierReflection
open Localization (MarkedFactor)
open SignatureCocycleNerveInitiality (Contraction constant)
open RoofNerves

universe u v

noncomputable section

variable {C : SortCategory.{u,v}} (marks : ∀ {X Y : C.Obj}, C.Hom X Y → Prop)
  (identities : ∀ X, marks (C.id X))
  (composition : ∀ {X Y Z : C.Obj} {a : C.Hom X Y} {b : C.Hom Y Z}, marks a → marks b → marks (C.thenDo a b))

/-- The wide subcategory of arrows carrying the original mark. -/
def category : SortCategory.{u,v} where
  Obj := C.Obj
  Hom a b := {f : C.Hom a b // marks f}
  id a := ⟨C.id a, identities a⟩
  thenDo f g := ⟨C.thenDo f.val g.val, composition f.property g.property⟩
  id_then f := Subtype.ext (C.id_then f.val)
  then_id f := Subtype.ext (C.then_id f.val)
  assoc f g h := Subtype.ext (C.assoc f.val g.val h.val)

def include_ : Functor (category marks identities composition) C where
  obj := id
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

variable (seed : C.Obj)

/-- The actual comma under one old object and the wide marked inclusion.
    Its routes can be arbitrary original arrows. Its morphisms are marked. -/
abbrev Comma := MarkedComma.category (include_ marks identities composition) seed

/-- Functorial synchronized factors of all comma routes. Each motion is
    the actual marked arrow between the middle objects, keeping the
    graph and both projections strictly compatible. -/
structure Factors where
  factor : ∀ object : (Comma marks identities composition seed).Obj, MarkedFactor marks object.route
  map : ∀ {first next : (Comma marks identities composition seed).Obj},
    (Comma marks identities composition seed).Hom first next → C.Hom (factor first).apex (factor next).apex
  marked : ∀ {first next} (f : (Comma marks identities composition seed).Hom first next), marks (map f)
  graph : ∀ {first next} (f : (Comma marks identities composition seed).Hom first next),
    C.thenDo (factor first).graph (map f) = (factor next).graph
  left : ∀ {first next} (f : (Comma marks identities composition seed).Hom first next),
    C.thenDo (map f) (factor next).left = (factor first).left
  right : ∀ {first next} (f : (Comma marks identities composition seed).Hom first next),
    C.thenDo (map f) (factor next).right = C.thenDo (factor first).right f.val.val
  identity : ∀ first, map ((Comma marks identities composition seed).id first) = C.id (factor first).apex
  compose : ∀ {first middle last} (f : (Comma marks identities composition seed).Hom first middle)
    (g : (Comma marks identities composition seed).Hom middle last),
    map ((Comma marks identities composition seed).thenDo f g) = C.thenDo (map f) (map g)

variable {marks identities composition seed} (chosen : Factors marks identities composition seed)

private abbrev categoryOfRoutes := Comma marks identities composition seed

/-- Concurrent replacement of an actual comma route by its strict graph. -/
def middle : Functor (categoryOfRoutes (marks := marks) (identities := identities) (composition := composition) (seed := seed))
    (categoryOfRoutes (marks := marks) (identities := identities) (composition := composition) (seed := seed)) where
  obj object := ⟨(chosen.factor object).apex, (chosen.factor object).graph⟩
  map f := ⟨⟨chosen.map f, chosen.marked f⟩, chosen.graph f⟩
  map_id object := Subtype.ext (Subtype.ext (chosen.identity object))
  map_comp f g := Subtype.ext (Subtype.ext (chosen.compose f g))

abbrev identityRoute : (Comma marks identities composition seed).Obj := ⟨seed, C.id seed⟩

/-- The original marked upper projection gives a strict comparison
    to every original comma route in all ordinal degrees. -/
def toOriginal : Transformation (middle chosen) (Nerve.identity (Comma marks identities composition seed)) where
  component object := ⟨⟨(chosen.factor object).right, (chosen.factor object).right_marked⟩, (chosen.factor object).graph_right⟩
  natural f := Subtype.ext (Subtype.ext (chosen.right f))

/-- The original marked lower projection gives a strict comparison
    to the identity route throughout the same comma category. -/
def toIdentity : Transformation (middle chosen)
    (constant (Comma marks identities composition seed) (Comma marks identities composition seed)
      (identityRoute (marks := marks) (identities := identities) (composition := composition) (seed := seed))) where
  component object := ⟨⟨(chosen.factor object).left, (chosen.factor object).left_marked⟩, (chosen.factor object).graph_left⟩
  natural {first _next} f := Subtype.ext (Subtype.ext ((chosen.left f).trans (C.then_id (chosen.factor first).left).symm))

/-- The two coherent marked projections contract the actual comma,
    with the identity route as the center of the strict nerve. -/
def contraction : Contraction (Comma marks identities composition seed) :=
  ⟨identityRoute, .trans (.reverse (.step (Nerve.transformationHomotopy (toOriginal chosen))))
    (.step (Nerve.transformationHomotopy (toIdentity chosen)))⟩

end
end NatCubical.Glue.Sections.SignatureMarkedSubcategoryCofinality
