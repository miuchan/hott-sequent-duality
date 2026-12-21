import CubicalSignatureLocalizedRoofRefinements

namespace NatCubical.Glue.Sections.SignatureLocalizedLiftedGraphFactor

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)
open GuardedCarrierReflection
open SignatureLocalizedRoofRefinements (StrictLift)

universe u v x y

noncomputable section

variable {S : SortCategory.{u,v}} {C : SortCategory.{x,y}} (view : Functor S C)
  (marked : ∀ {X Y}, C.Hom X Y → Prop) (weak : ∀ {X Y}, S.Hom X Y → Prop)
  (strict : StrictLift view) (marks : ∀ {X Y} (f : S.Hom X Y), marked (view.map f) ↔ weak f)

variable {X Y Anchor Vertex : S.Obj} (f : S.Hom X Y)
  (left : C.Hom (view.obj Vertex) (view.obj X)) (right : C.Hom (view.obj Vertex) (view.obj Y))
  (anchor : C.Hom (view.obj Anchor) (view.obj X)) (into : C.Hom (view.obj Anchor) (view.obj Vertex))

include marks in
private theorem marked_lift {A B : S.Obj} (map : C.Hom (view.obj A) (view.obj B)) (isMarked : marked map) :
    weak (strict.lift map) :=
  (marks (strict.lift map)).mp ((strict.reads map).symm ▸ isMarked)

def factor (denominator : marked left) : Cocycle weak X Y :=
  ⟨Vertex, strict.lift left, strict.lift right, marked_lift view marked weak strict marks left denominator⟩

include strict in
private theorem lift_faithful {A B : S.Obj} {first next : S.Hom A B}
    (reads : view.map first = view.map next) : first = next :=
  (strict.recovers first).symm.trans ((congrArg strict.lift reads).trans (strict.recovers next))

private theorem lift_square {A B Z : S.Obj} (first : C.Hom (view.obj A) (view.obj B))
    (next : C.Hom (view.obj B) (view.obj Z)) (last : C.Hom (view.obj A) (view.obj Z))
    (same : C.thenDo first next = last) : S.thenDo (strict.lift first) (strict.lift next) = strict.lift last := by
  apply lift_faithful view strict
  rw [view.map_comp, strict.reads, strict.reads, strict.reads, same]

variable (cover : marked anchor) (denominator : marked left)
  (readsLeft : C.thenDo into left = anchor) (readsRight : C.thenDo into right = C.thenDo anchor (view.map f))

include cover readsLeft readsRight in
/-- A strict ambient factorization with selected apex and anchor
    descends to the original marked source, including its triangle
    equality there. This uses strict faithfulness before localization. -/
theorem fraction_reads :
    Localization.fraction weak (factor view marked weak strict marks left right denominator) =
      (Localization.includeMaps weak).map f := by
  let a := strict.lift anchor
  let h := strict.lift into
  let W := marked_lift view marked weak strict marks anchor cover
  let q := Localization.includeMaps weak
  let L := Localization.category weak
  let liftInv := Localization.inverts weak a W
  have leftTriangle : S.thenDo h (strict.lift left) = a :=
    lift_square view strict into left anchor readsLeft
  have rightTriangle : S.thenDo h (strict.lift right) = S.thenDo a f :=
    (lift_square view strict into right (C.thenDo anchor (view.map f)) readsRight).trans
      ((lift_square view strict anchor (view.map f) (C.thenDo anchor (view.map f)) rfl).symm.trans
        (congrArg (S.thenDo a) (strict.recovers f)))
  let start : Cocycle weak X Y := ⟨Anchor, a, S.thenDo a f, W⟩
  have compares := Localization.fraction_refines weak
    (before := start) (after := factor view marked weak strict marks left right denominator)
    ⟨h, leftTriangle, rightTriangle⟩
  refine compares.symm.trans ?_
  change L.thenDo liftInv.inv (q.map (S.thenDo a f)) = q.map f
  exact (congrArg (L.thenDo liftInv.inv) (q.map_comp a f)).trans
    ((L.assoc _ _ _).symm.trans ((congrArg (fun leg => L.thenDo leg (q.map f)) liftInv.inv_forward).trans
      (L.id_then _)))

end
end NatCubical.Glue.Sections.SignatureLocalizedLiftedGraphFactor
