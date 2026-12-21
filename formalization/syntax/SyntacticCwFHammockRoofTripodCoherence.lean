import CubicalSignatureHypercoverSpanComposition
import SyntacticCwFHammockSaturatedRoofs

namespace SyntacticCwF.Hammock.RoofTripodCoherence

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofNerves
open RoofLocalization (Functor Transformation)
open OperationalHypercovers (Cocycle HypercoverSystem Pullback)
open NatCubical.Glue.Sections.SignatureHypercoverSpanComposition (Tripod pair compose leftTripod rightTripod liftRight liftRight_first liftRight_last detect reassociate refine refine_left refine_right)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)

universe u
noncomputable section

variable {D : SortCategory.{u,u}} {W : ∀ {A B : D.Obj}, D.Hom A B → Prop}
  (system : HypercoverSystem (D := D) W) {A B C E : D.Obj}
  (a : Cocycle W A B) (b : Cocycle W B C) (c : Cocycle W C E)
local infixr:70 " ≫ " => D.thenDo

variable {a b c}

/-- Read all three coordinates of a comparison, including the
    middle apex omitted by the two exterior roof triangles. -/
structure Reads {X Y : D.Obj} (source : Tripod a b c X) (into : Tripod a b c Y) (f : D.Hom X Y) : Prop where
  first : f ≫ into.first = source.first
  middle : f ≫ into.middle = source.middle
  last : f ≫ into.last = source.last

private theorem chain_read {X Y Z F : D.Obj} {f : D.Hom X Y} {g : D.Hom Y Z} {p : D.Hom Z F}
    {q : D.Hom Y F} {r : D.Hom X F} (first : f ≫ q = r) (next : g ≫ p = q) : (f ≫ g) ≫ p = r :=
  (D.assoc _ _ _).trans ((congrArg (D.thenDo f) next).trans first)

private theorem right_middle {X : D.Obj} (cone : Tripod a b c X) :
    liftRight system cone ≫ (rightTripod system a b c).middle = cone.middle := by
  let q := pair system b c
  let p := pair system a (compose system b c)
  change liftRight system cone ≫ (p.right ≫ q.left) = _
  exact (D.assoc _ _ _).symm.trans ((congrArg (· ≫ q.left) (p.lift_right _ _ _)).trans
    (q.lift_left _ _ cone.atLast))

private def liftLeft {X : D.Obj} (cone : Tripod a b c X) : D.Hom X (compose system (compose system a b) c).apex := by
  let p := pair system a b
  let q := pair system (compose system a b) c
  let inner := p.lift cone.first cone.middle cone.atFirst
  have aligns : inner ≫ (compose system a b).right = cone.last ≫ c.left :=
    (D.assoc _ _ _).symm.trans ((congrArg (· ≫ b.right) (p.lift_right _ _ cone.atFirst)).trans cone.atLast)
  exact q.lift inner cone.last aligns

private theorem left_reads {X : D.Obj} (cone : Tripod a b c X) : Reads cone (leftTripod system a b c) (liftLeft system cone) := by
  let p := pair system a b
  let q := pair system (compose system a b) c
  refine ⟨?_, ?_, q.lift_right _ _ _⟩
  · change liftLeft system cone ≫ (q.left ≫ p.left) = _
    exact (D.assoc _ _ _).symm.trans ((congrArg (· ≫ p.left) (q.lift_left _ _ _)).trans (p.lift_left _ _ cone.atFirst))
  · change liftLeft system cone ≫ (q.left ≫ p.right) = _
    exact (D.assoc _ _ _).symm.trans ((congrArg (· ≫ p.right) (q.lift_left _ _ _)).trans (p.lift_right _ _ cone.atFirst))

private theorem different_bracketing_detect {X Y K : D.Obj} {f g : D.Hom X Y} (r : D.Hom Y K)
    {T : D.Obj} (p : D.Hom K T) (same : f ≫ (r ≫ p) = g ≫ (r ≫ p)) :
    (f ≫ r) ≫ p = (g ≫ r) ≫ p :=
  (D.assoc _ _ _).trans (same.trans (D.assoc _ _ _).symm)

private theorem left_detect {X : D.Obj} {f g : D.Hom X (compose system (compose system a b) c).apex}
    (cone : Tripod a b c X) (one : Reads cone (leftTripod system a b c) f) (two : Reads cone (leftTripod system a b c) g) : f = g := by
  let p := pair system a b
  let q := pair system (compose system a b) c
  apply detect q
  · exact detect p (different_bracketing_detect q.left p.left (one.first.trans two.first.symm))
      (different_bracketing_detect q.left p.right (one.middle.trans two.middle.symm))
  · exact one.last.trans two.last.symm

private theorem right_detect {X : D.Obj} {f g : D.Hom X (compose system a (compose system b c)).apex}
    (cone : Tripod a b c X) (one : Reads cone (rightTripod system a b c) f) (two : Reads cone (rightTripod system a b c) g) : f = g := by
  let q := pair system b c
  let p := pair system a (compose system b c)
  apply detect p
  · exact one.first.trans two.first.symm
  · exact detect q (different_bracketing_detect p.right q.left (one.middle.trans two.middle.symm))
      (different_bracketing_detect p.right q.right (one.last.trans two.last.symm))

/-- The complete chosen limit of the two matching triangles, with
    the original outer left mark for insertion into a hammock. -/
structure Universal (a : Cocycle W A B) (b : Cocycle W B C) (c : Cocycle W C E) where
  apex : D.Obj
  cone : Tripod a b c apex
  mark : W (cone.first ≫ a.left)
  lift : ∀ {X}, (source : Tripod a b c X) → {f : D.Hom X apex // Reads source cone f}
  unique : ∀ {X} (source : Tripod a b c X) {f g : D.Hom X apex}, Reads source cone f → Reads source cone g → f = g

variable (a b c)

def left : Universal a b c where
  apex := (compose system (compose system a b) c).apex
  cone := leftTripod system a b c
  mark := (D.assoc _ _ _).symm ▸ (compose system (compose system a b) c).cover
  lift cone := ⟨liftLeft system cone, left_reads system cone⟩
  unique := fun {_} cone {_ _} one two => left_detect system cone one two

def right : Universal a b c where
  apex := (compose system a (compose system b c)).apex
  cone := rightTripod system a b c
  mark := (compose system a (compose system b c)).cover
  lift cone := ⟨liftRight system cone, liftRight_first system cone, right_middle system cone, liftRight_last system cone⟩
  unique := fun {_} cone {_ _} one two => right_detect system cone one two

/-- All chosen presentations of the same three-way matching cone form
    a category with a unique strict arrow between any two objects. -/
def category : SortCategory.{u,u} where
  Obj := Universal a b c
  Hom a b := {f : D.Hom a.apex b.apex // Reads a.cone b.cone f}
  id _ := ⟨D.id _, D.id_then _, D.id_then _, D.id_then _⟩
  thenDo f g := ⟨f.val ≫ g.val, chain_read f.property.first g.property.first,
    chain_read f.property.middle g.property.middle, chain_read f.property.last g.property.last⟩
  id_then f := Subtype.ext (D.id_then f.val)
  then_id f := Subtype.ext (D.then_id f.val)
  assoc f g h := Subtype.ext (D.assoc f.val g.val h.val)

def chosen (first next : (category a b c).Obj) : (category a b c).Hom first next := next.lift first.cone

theorem unique {first next : (category a b c).Obj} (f g : (category a b c).Hom first next) : f = g :=
  Subtype.ext (next.unique first.cone f.property g.property)

theorem chosen_comp {first mid next : (category a b c).Obj} :
    (category a b c).thenDo (chosen a b c first mid) (chosen a b c mid next) = chosen a b c first next :=
  unique a b c _ _

/-- There is a simplicial coherent comparison for every sequence of
    chosen three-way matching cones, preserving all three projections. -/
def simplex {n : Nat} (choices : Fin (n+1) → (category a b c).Obj) : Nerve.Simplex (category a b c) n where
  obj := choices
  map {i j} _ := chosen a b c (choices i) (choices j)
  map_id _ := unique a b c _ _
  map_comp _ _ := unique a b c _ _

theorem simplex_restrict {m n : Nat} (shape : Nerve.OrdinalMap m n) (choices : Fin (n+1) → (category a b c).Obj) :
    Nerve.restrict (simplex a b c choices) shape = simplex a b c (choices ∘ shape.value) := rfl

def roof : Functor (category a b c) (Cocycle.category (D := D) W A E) where
  obj t := ⟨t.apex, t.cone.first ≫ a.left, t.cone.last ≫ c.right, t.mark⟩
  map e := ⟨e.val, (D.assoc _ _ _).symm.trans (congrArg (· ≫ a.left) e.property.first),
    (D.assoc _ _ _).symm.trans (congrArg (· ≫ c.right) e.property.last)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem roofExt {X : D.Obj} {l l' : D.Hom X A} {r r' : D.Hom X E}
    (mark : W l) (mark' : W l') (left : l = l') (right : r = r') :
    (Cocycle.mk X l r mark : Cocycle W A E) = Cocycle.mk X l' r' mark' := by
  cases left
  cases right
  rfl

theorem left_roof : (roof a b c).obj (left system a b c) = compose system (compose system a b) c :=
  roofExt _ _ (D.assoc _ _ _) rfl

theorem right_roof : (roof a b c).obj (right system a b c) = compose system a (compose system b c) :=
  roofExt _ _ rfl (D.assoc _ _ _)


theorem chosen_reassociate : (chosen a b c (left system a b c) (right system a b c)).val =
    (reassociate system a b c).value := rfl

section Refinements

variable {a b c} {a' : Cocycle W A B} {b' : Cocycle W B C} {c' : Cocycle W C E}
  (f : Cocycle.Refinement W a a') (g : Cocycle.Refinement W b b') (h : Cocycle.Refinement W c c')

private def mapCone {X : D.Obj} (cone : Tripod a b c X) : Tripod a' b' c' X :=
  ⟨cone.first ≫ f.value, cone.middle ≫ g.value, cone.last ≫ h.value,
    (D.assoc _ _ _).trans ((congrArg (D.thenDo cone.first) f.right).trans
      (cone.atFirst.trans ((congrArg (D.thenDo cone.middle) g.left).symm.trans (D.assoc _ _ _).symm))),
    (D.assoc _ _ _).trans ((congrArg (D.thenDo cone.middle) g.right).trans
      (cone.atLast.trans ((congrArg (D.thenDo cone.last) h.left).symm.trans (D.assoc _ _ _).symm)))⟩

/-- Refine an arbitrary chosen matching cone by the original three
    strict roof refinements, with exact apex coordinates. -/
def liftMove (first : Universal a b c) (next : Universal a' b' c') :
    {e : D.Hom first.apex next.apex // Reads (mapCone f g h first.cone) next.cone e} :=
  next.lift (mapCone f g h first.cone)

private theorem paste_lift {X Y Z F G : D.Obj} {t : D.Hom X Y} {left : D.Hom Y F} {left' : D.Hom X F}
    {move : D.Hom F G} {read : D.Hom Z G} {s : D.Hom Y Z}
    (first : t ≫ left = left') (next : s ≫ read = left ≫ move) : (t ≫ s) ≫ read = left' ≫ move :=
  (D.assoc _ _ _).trans ((congrArg (D.thenDo t) next).trans
    ((D.assoc _ _ _).symm.trans (congrArg (· ≫ move) first)))

/-- Choosing and changing bracketings is natural for arbitrary strict
    original refinements. Uniqueness uses all three apex projections. -/
theorem liftMove_natural (first next : Universal a b c) (first' next' : Universal a' b' c') :
    (chosen a b c first next).val ≫ (liftMove f g h next next').val =
      (liftMove f g h first first').val ≫ (chosen a' b' c' first' next').val := by
  let a := chosen a b c first next
  let b := chosen a' b' c' first' next'
  let into := liftMove f g h first first'
  let after := liftMove f g h next next'
  exact next'.unique (mapCone f g h first.cone)
    ⟨paste_lift a.property.first after.property.first, paste_lift a.property.middle after.property.middle,
      paste_lift a.property.last after.property.last⟩
    ⟨chain_read into.property.first b.property.first, chain_read into.property.middle b.property.middle,
      chain_read into.property.last b.property.last⟩

private theorem read_nested {X Y Z Z' F F' : D.Obj} {arrow : D.Hom X Y}
    {a : D.Hom X Z} {a' : D.Hom Y Z'} {p : D.Hom Z Z'} {b : D.Hom Z F} {b' : D.Hom Z' F'} {q : D.Hom F F'}
    (outer : arrow ≫ a' = a ≫ p) (inner : p ≫ b' = b ≫ q) :
    arrow ≫ (a' ≫ b') = (a ≫ b) ≫ q :=
  (D.assoc _ _ _).symm.trans ((congrArg (· ≫ b') outer).trans ((D.assoc _ _ _).trans
    ((congrArg (D.thenDo a) inner).trans (D.assoc _ _ _).symm)))

theorem left_move : (liftMove f g h (left system a b c) (left system a' b' c')).val =
    (refine system (refine system f g) h).value :=
  (left system a' b' c').unique (mapCone f g h (left system a b c).cone) (liftMove f g h _ _).property
    ⟨read_nested (refine_left system (refine system f g) h) (refine_left system f g),
      read_nested (refine_left system (refine system f g) h) (refine_right system f g),
      refine_right system (refine system f g) h⟩

theorem right_move : (liftMove f g h (right system a b c) (right system a' b' c')).val =
    (refine system f (refine system g h)).value :=
  (right system a' b' c').unique (mapCone f g h (right system a b c).cone) (liftMove f g h _ _).property
    ⟨refine_left system f (refine system g h),
      read_nested (refine_right system f (refine system g h)) (refine_left system g h),
      read_nested (refine_right system f (refine system g h)) (refine_right system g h)⟩

/-- The original chosen associator agrees strictly with the actual
    nested pullback refinements on each side of a composable triple. -/
theorem reassociate_natural :
    (reassociate system a b c).value ≫ (refine system f (refine system g h)).value =
    (refine system (refine system f g) h).value ≫ (reassociate system a' b' c').value := by
  rw [← chosen_reassociate, ← chosen_reassociate, ← left_move, ← right_move]
  exact liftMove_natural f g h _ _ _ _

end Refinements

/-- The coherent comparison is rendered by the actual saturated
    roof entrance, using the original two exterior legs. -/
def hammock (M : Marking D) (keeps : ∀ {X Y} (f : D.Hom X Y), W f → M.weak f) :
    Simplicial.Map (Simplicial.nerve (category a b c)) (mappingSpace (SaturatedRoofs.marking M) A E) :=
  (Simplicial.nerveMap (roof a b c)).thenMap
    (RoofWords.toHammock (SaturatedRoofs.marking M) W
      (fun {source target} e => SaturatedRoofs.cancel_right M (SaturatedRoofs.includesOriginal M _ (keeps _ target.cover))
        (e.left.symm ▸ SaturatedRoofs.includesOriginal M _ (keeps _ source.cover)))
      (fun f mark => SaturatedRoofs.includesOriginal M f (keeps f mark)))

end
end SyntacticCwF.Hammock.RoofTripodCoherence
