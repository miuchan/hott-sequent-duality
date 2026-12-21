import CubicalSignatureLocalizedRestrictionInitiality

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection

open PrincipalMatching (SortCategory)
open RoofLocalization (Functor Transformation Inverse)

universe u v w x

noncomputable section

namespace Localization

variable {C : SortCategory.{u,v}} {E : SortCategory.{w,x}} (marked : ∀ {X Y}, C.Hom X Y → Prop)
  {F G : Functor (category marked) E} (components : ∀ X, E.Hom (F.obj X) (G.obj X))
  (onOriginal : ∀ {X Y} (f : C.Hom X Y),
    E.thenDo (F.map ((includeMaps marked).map f)) (components Y) = E.thenDo (components X) (G.map ((includeMaps marked).map f)))

include onOriginal in
private theorem onWord {X Y : C.Obj} (word : Word marked X Y) :
    E.thenDo (F.map (read marked word)) (components Y) = E.thenDo (components X) (G.map (read marked word)) := by
  induction word with
  | id X =>
    exact (congrArg (fun f => E.thenDo f (components X)) (F.map_id X)).trans ((E.id_then _).trans
      ((E.then_id _).symm.trans (congrArg (E.thenDo (components X)) (G.map_id X).symm)))
  | send f => exact onOriginal f
  | undo f proof =>
    let left := mapInverse F (inverts marked f proof)
    let right := mapInverse G (inverts marked f proof)
    apply Inverse.cancel_right right
    exact (E.assoc _ _ _).trans
      ((congrArg (E.thenDo left.inv) (onOriginal f).symm).trans
        ((E.assoc _ _ _).symm.trans
          ((congrArg (fun map => E.thenDo map (components _)) left.inv_forward).trans
            ((E.id_then _).trans ((E.then_id _).symm.trans
              ((congrArg (E.thenDo (components _)) right.inv_forward.symm).trans (E.assoc _ _ _).symm))))))
  | append first next firstLaw nextLaw =>
    have firstMap := F.map_comp (read marked first) (read marked next)
    have nextMap := G.map_comp (read marked first) (read marked next)
    exact (congrArg (fun map => E.thenDo map (components _)) firstMap).trans
      ((E.assoc _ _ _).trans ((congrArg (E.thenDo (F.map (read marked first))) nextLaw).trans
        ((E.assoc _ _ _).symm.trans ((congrArg (fun map => E.thenDo map (G.map (read marked next))) firstLaw).trans
          ((E.assoc _ _ _).trans (congrArg (E.thenDo (components _)) nextMap.symm))))))

/-- Naturality on actual arrows extends to every localized arrow,
    including formal inverses of marks. -/
def transformation : Transformation F G where
  component := components
  natural f := by
    obtain ⟨word, rfl⟩ := Quotient.exists_rep f
    exact onWord marked components onOriginal word

end Localization

namespace Localization

/-- A split factorization through two actual marked maps. This retains
    the strict maps and equations used to invert the original arrow. -/
structure MarkedFactor {C : SortCategory.{u,v}} (marks : ∀ {X Y}, C.Hom X Y → Prop)
    {X Y : C.Obj} (f : C.Hom X Y) where
  apex : C.Obj
  graph : C.Hom X apex
  left : C.Hom apex X
  right : C.Hom apex Y
  graph_left : C.thenDo graph left = C.id X
  graph_right : C.thenDo graph right = f
  left_marked : marks left
  right_marked : marks right

def MarkedFactor.inverse {C : SortCategory.{u,v}} {marks : ∀ {X Y}, C.Hom X Y → Prop}
    {X Y : C.Obj} {f : C.Hom X Y} (factor : MarkedFactor marks f) :
    Inverse ((includeMaps marks).map f) := by
  let Q := includeMaps marks
  let L := category marks
  let left := inverts marks factor.left factor.left_marked
  let right := inverts marks factor.right factor.right_marked
  have graphLeft : L.thenDo (Q.map factor.graph) (Q.map factor.left) = L.id _ :=
    (Q.map_comp _ _).symm.trans ((congrArg Q.map factor.graph_left).trans (Q.map_id _))
  have leftGraph : L.thenDo (Q.map factor.left) (Q.map factor.graph) = L.id _ := by
    apply Inverse.cancel_right left
    exact (L.assoc _ _ _).trans ((congrArg (L.thenDo (Q.map factor.left)) graphLeft).trans
      ((L.then_id _).trans (L.id_then _).symm))
  let graphInverse : Inverse (E := L) (Q.map factor.graph) := ⟨Q.map factor.left, graphLeft, leftGraph⟩
  exact ((Q.map_comp _ _).symm.trans (congrArg Q.map factor.graph_right)) ▸ composeInverse graphInverse right

end Localization

namespace InvertibleSquare

variable {E : SortCategory.{u,v}} {a b c d : E.Obj} {f : E.Hom a b} {g : E.Hom c d}
  {u₁ : E.Hom a c} {u₂ : E.Hom b d} (square : E.thenDo f u₂ = E.thenDo u₁ g)
  (left : Inverse u₁) (right : Inverse u₂)

/-- Three invertible maps in a commutative square determine the fourth. -/
def top (below : Inverse g) : Inverse f := by
  let back : Inverse right.inv := ⟨u₂, right.inv_forward, right.forward_inv⟩
  have same : E.thenDo (E.thenDo u₁ g) right.inv = f := by
    apply Inverse.cancel_right right
    exact (E.assoc _ _ _).trans ((congrArg (E.thenDo (E.thenDo u₁ g)) right.inv_forward).trans
      ((E.then_id _).trans square.symm))
  exact same ▸ composeInverse (composeInverse left below) back

def bottom (above : Inverse f) : Inverse g := by
  let back : Inverse left.inv := ⟨u₁, left.inv_forward, left.forward_inv⟩
  have same : E.thenDo left.inv (E.thenDo f u₂) = g := by
    apply Inverse.cancel_left left
    exact (E.assoc _ _ _).symm.trans ((congrArg (fun map => E.thenDo map (E.thenDo f u₂)) left.forward_inv).trans
      ((E.id_then _).trans square))
  exact same ▸ composeInverse back (composeInverse above right)

end InvertibleSquare

namespace LocalizedEquivalence

variable {C : SortCategory.{u,v}} {D : SortCategory.{w,x}} {F G H : Functor C D}

def reverse (change : Transformation F G) (inverse : ∀ X, Inverse (change.component X)) : Transformation G F where
  component X := (inverse X).inv
  natural {X Y} f := by
    apply Inverse.cancel_right (inverse Y)
    have lhs : D.thenDo (D.thenDo (G.map f) (inverse Y).inv) (change.component Y) = G.map f :=
      (D.assoc _ _ _).trans ((congrArg (D.thenDo (G.map f)) (inverse Y).inv_forward).trans (D.then_id _))
    have rhs : D.thenDo (D.thenDo (inverse X).inv (F.map f)) (change.component Y) = G.map f :=
      (D.assoc _ _ _).trans ((congrArg (D.thenDo (inverse X).inv) (change.natural f)).trans
        ((D.assoc _ _ _).symm.trans
          ((congrArg (fun map => D.thenDo map (G.map f)) (inverse X).inv_forward).trans (D.id_then _))))
    exact lhs.trans rhs.symm

def compose (first : Transformation F G) (next : Transformation G H) : Transformation F H where
  component X := D.thenDo (first.component X) (next.component X)
  natural {X Y} f := by
    exact (D.assoc _ _ _).symm.trans
      ((congrArg (fun map => D.thenDo map (next.component Y)) (first.natural f)).trans
        ((D.assoc _ _ _).trans ((congrArg (D.thenDo (first.component X)) (next.natural f)).trans (D.assoc _ _ _).symm)))

def precomp {E : SortCategory} (view : Functor E C) (change : Transformation F G) :
    Transformation (view.comp F) (view.comp G) where
  component X := change.component (view.obj X)
  natural f := change.natural (view.map f)

def postcomp {E : SortCategory} (change : Transformation F G) (view : Functor D E) :
    Transformation (F.comp view) (G.comp view) where
  component X := view.map (change.component X)
  natural f := ((view.map_comp _ _).symm.trans (congrArg view.map (change.natural f))).trans (view.map_comp _ _)

/-- Two functors with the ordinary natural isomorphisms witnessing a
    categorical equivalence. -/
structure Data (C : SortCategory.{u,v}) (D : SortCategory.{w,x}) where
  forward : Functor C D
  backward : Functor D C
  unit : Transformation (RoofNerves.Nerve.identity C) (forward.comp backward)
  counit : Transformation (backward.comp forward) (RoofNerves.Nerve.identity D)
  unitInverse : ∀ X, Inverse (unit.component X)
  counitInverse : ∀ Y, Inverse (counit.component Y)

/-- Compose two equivalences through their common target. -/
def Data.through {E : SortCategory} (first : Data C E) (second : Data D E) : Data C D where
  forward := first.forward.comp second.backward
  backward := second.forward.comp first.backward
  unit := compose first.unit
    (precomp first.forward (postcomp (reverse second.counit second.counitInverse) first.backward))
  counit := compose (precomp second.forward (postcomp first.counit second.backward))
    (reverse second.unit second.unitInverse)
  unitInverse X := composeInverse (first.unitInverse X)
    (mapInverse first.backward ⟨second.counit.component (first.forward.obj X),
      (second.counitInverse (first.forward.obj X)).inv_forward, (second.counitInverse (first.forward.obj X)).forward_inv⟩)
  counitInverse Y := composeInverse (mapInverse second.backward (first.counitInverse (second.forward.obj Y)))
    ⟨second.unit.component Y, (second.unitInverse Y).inv_forward, (second.unitInverse Y).forward_inv⟩

open GuardedDerivedInitiality (Initial) in
/-- Equivalences carry the chosen initial object to an initial object. -/
def Data.initialForward (equivalence : Data C D) {start : C.Obj} (initial : Initial (D := C) start) :
    Initial (D := D) (equivalence.forward.obj start) where
  arrow Y := D.thenDo (equivalence.forward.map (initial.arrow (equivalence.backward.obj Y)))
    (equivalence.counit.component Y)
  unique Y other := by
    let x := equivalence.forward.obj start
    let chosen := D.thenDo (equivalence.forward.map (initial.arrow (equivalence.backward.obj Y)))
      (equivalence.counit.component Y)
    have backwardAgrees : equivalence.backward.map other = equivalence.backward.map chosen := by
      apply Inverse.cancel_left (equivalence.unitInverse start)
      exact (initial.unique _ _).trans (initial.unique _ _).symm
    apply Inverse.cancel_left (equivalence.counitInverse x)
    exact (equivalence.counit.natural other).symm.trans
      ((congrArg (fun f => D.thenDo (equivalence.forward.map f) (equivalence.counit.component Y)) backwardAgrees).trans
        (equivalence.counit.natural chosen))

end LocalizedEquivalence

end
end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection
