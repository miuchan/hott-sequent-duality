import SyntacticCwFPiLifting

namespace SyntacticCwF

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)

universe u v w t

/-- The pullback of an identity arrow. -/
def identityPullback {D : SortCategory.{u,v}} {A B : D.Obj} (f : D.Hom A B) :
    Pullback (D := D) f (D.id B) where
  apex := A
  left := D.id A
  right := f
  square := (D.id_then f).trans (D.then_id f).symm
  lift p _ _ := p
  lift_left p _ _ := D.then_id p
  lift_right _ q eq := eq.trans (D.then_id q)
  unique _ _ _ g eq _ := (D.then_id g).symm.trans eq

section Pasting

variable {D : SortCategory.{u,v}} {A B E X : D.Obj}
  {f : D.Hom A B} {q : D.Hom E B} {p : D.Hom X E}
  (outer : Pullback (D := D) f q) (inner : Pullback (D := D) outer.right p)

private def outerLift {Z : D.Obj} (l : D.Hom Z A) (r : D.Hom Z X)
    (agrees : D.thenDo l f = D.thenDo r (D.thenDo p q)) : D.Hom Z outer.apex :=
  outer.lift l (D.thenDo r p) (agrees.trans (D.assoc r p q).symm)

/-- Paste two pullback squares along their common leg. -/
def pastePullbacks : Pullback (D := D) f (D.thenDo p q) where
  apex := inner.apex
  left := D.thenDo inner.left outer.left
  right := inner.right
  square := (D.assoc inner.left outer.left f).trans
    ((congrArg (D.thenDo inner.left) outer.square).trans
      ((D.assoc inner.left outer.right q).symm.trans
        ((congrArg (fun map => D.thenDo map q) inner.square).trans (D.assoc inner.right p q))))
  lift l r agrees := inner.lift (outerLift outer l r agrees) r
    (outer.lift_right l (D.thenDo r p) (agrees.trans (D.assoc r p q).symm))
  lift_left l r agrees := by
    have eq := outer.lift_right l (D.thenDo r p) (agrees.trans (D.assoc r p q).symm)
    exact (D.assoc (inner.lift (outerLift outer l r agrees) r eq) inner.left outer.left).symm.trans
      ((congrArg (fun map => D.thenDo map outer.left) (inner.lift_left _ _ eq)).trans
        (outer.lift_left l (D.thenDo r p) (agrees.trans (D.assoc r p q).symm)))
  lift_right l r agrees := inner.lift_right (outerLift outer l r agrees) r
    (outer.lift_right l (D.thenDo r p) (agrees.trans (D.assoc r p q).symm))
  unique l r agrees g gLeft gRight := by
    apply inner.unique
    · apply outer.unique
      · exact (D.assoc g inner.left outer.left).trans gLeft
      · exact (D.assoc g inner.left outer.right).trans
          ((congrArg (D.thenDo g) inner.square).trans
            ((D.assoc g inner.right p).symm.trans
              (congrArg (fun map => D.thenDo map p) gRight)))
    · exact gRight

end Pasting

/-- Interchange the two legs of a pullback. -/
def swapPullback {D : SortCategory.{u,v}} {A B X : D.Obj}
    {f : D.Hom A X} {g : D.Hom B X} (P : Pullback (D := D) f g) : Pullback (D := D) g f where
  apex := P.apex
  left := P.right
  right := P.left
  square := P.square.symm
  lift l r agrees := P.lift r l agrees.symm
  lift_left l r agrees := P.lift_right r l agrees.symm
  lift_right l r agrees := P.lift_left r l agrees.symm
  unique l r agrees map readsLeft readsRight := P.unique r l agrees.symm map readsRight readsLeft

/-- The canonical comparison of pullbacks preserves the two strict legs. -/
structure PullbackComparison {D : SortCategory.{u,v}} {A B X : D.Obj}
    {f : D.Hom A X} {g : D.Hom B X} (first next : Pullback (D := D) f g) where
  forward : D.Hom first.apex next.apex
  inverse : Inverse (E := D) forward
  readsLeft : D.thenDo forward next.left = first.left
  readsRight : D.thenDo forward next.right = first.right

/-- The comparison isomorphism of two chosen pullbacks of a span. -/
def comparePullbacks {D : SortCategory.{u,v}} {A B X : D.Obj}
    {f : D.Hom A X} {g : D.Hom B X} (first next : Pullback (D := D) f g) : PullbackComparison first next := by
  let forward := next.lift first.left first.right first.square
  let backward := first.lift next.left next.right next.square
  have forwardLeft := next.lift_left first.left first.right first.square
  have forwardRight := next.lift_right first.left first.right first.square
  have backwardLeft := first.lift_left next.left next.right next.square
  have backwardRight := first.lift_right next.left next.right next.square
  have self (P : Pullback (D := D) f g) : P.lift P.left P.right P.square = D.id P.apex :=
    (P.unique _ _ _ _ (D.id_then _) (D.id_then _)).symm
  exact ⟨forward, ⟨backward,
    (first.unique _ _ _ _
      ((D.assoc _ _ _).trans ((congrArg (D.thenDo forward) backwardLeft).trans forwardLeft))
      ((D.assoc _ _ _).trans ((congrArg (D.thenDo forward) backwardRight).trans forwardRight))).trans (self first),
    (next.unique _ _ _ _
      ((D.assoc _ _ _).trans ((congrArg (D.thenDo backward) forwardLeft).trans backwardLeft))
      ((D.assoc _ _ _).trans ((congrArg (D.thenDo backward) forwardRight).trans backwardRight))).trans (self next)⟩,
    forwardLeft, forwardRight⟩

/-- A finite dependent sequence of context extensions. -/
inductive Telescope (C : Comprehension.{u,v,w,t}) (B : C.contexts.Obj) : C.contexts.Obj → Type (max u w) where
  | empty : Telescope C B B
  | snoc {E : C.contexts.Obj} : Telescope C B E → (A : C.Ty E) → Telescope C B (C.extend A)

namespace Telescope

variable {C : Comprehension.{u,v,w,t}} {B X : C.contexts.Obj}

/-- Project a telescope one declaration at a time. -/
def projection {E : C.contexts.Obj} (tower : Telescope C B E) : C.contexts.Hom E B :=
  match tower with
  | .empty => C.contexts.id B
  | .snoc earlier A => C.contexts.thenDo (C.project A) (projection earlier)

/-- The chosen pullback is another telescope projection, with its literal
    lifted substitution supplied by the pullback data. -/
structure Reindexed {E : C.contexts.Obj} (tower : Telescope C B E) (f : C.contexts.Hom X B) where
  pullback : Pullback (D := C.contexts) f tower.projection
  telescope : Telescope C X pullback.apex
  projection_eq : telescope.projection = pullback.left

def reindex {E : C.contexts.Obj} (tower : Telescope C B E) (f : C.contexts.Hom X B) : Reindexed tower f :=
  match tower with
  | .empty => ⟨identityPullback f, .empty, rfl⟩
  | .snoc previous A =>
    let earlier := reindex previous f
    let inner := C.projectionPullback A earlier.pullback.right
    ⟨pastePullbacks earlier.pullback inner,
      .snoc earlier.telescope (C.pullTy A earlier.pullback.right),
      congrArg (C.contexts.thenDo inner.left) earlier.projection_eq⟩

/-- Pullback by successive substitutions, with the two lifted legs composed. -/
def successivePullback {E Y : C.contexts.Obj} (tower : Telescope C B E) (f : C.contexts.Hom X B)
    (g : C.contexts.Hom Y X) : Pullback (D := C.contexts) (C.contexts.thenDo g f) tower.projection :=
  let first := tower.reindex f
  let second := first.telescope.reindex g
  let inner : Pullback (D := C.contexts) g first.pullback.left := first.projection_eq ▸ second.pullback
  swapPullback (pastePullbacks (swapPullback first.pullback) (swapPullback inner))

/-- The canonical comparison between successive and composite reindexing
    is invertible and preserves the actual context and telescope legs. -/
def reindex_composite {E Y : C.contexts.Obj} (tower : Telescope C B E) (f : C.contexts.Hom X B)
    (g : C.contexts.Hom Y X) :
    PullbackComparison (tower.successivePullback f g) (tower.reindex (C.contexts.thenDo g f)).pullback :=
  comparePullbacks _ _

/-- The single-declaration lifting property implies lifting against
    the full dependent telescope. -/
theorem leftLifts {E Γ Δ : C.contexts.Obj} {i : C.contexts.Hom Δ Γ}
    (lifts : C.LiftsProjections i) (tower : Telescope C B E) : C.LeftLifts i tower.projection := by
  induction tower with
  | empty =>
    intro top bottom agrees
    exact ⟨bottom, agrees.trans (C.contexts.then_id top), C.contexts.then_id bottom⟩
  | snoc previous A earlier =>
    intro top bottom agrees
    obtain ⟨middle, middleTop, middleBottom⟩ := earlier (C.contexts.thenDo top (C.project A)) bottom
      (agrees.trans (C.contexts.assoc top (C.project A) previous.projection).symm)
    obtain ⟨fill, readsTop, readsMiddle⟩ := lifts A top middle middleTop
    exact ⟨fill, readsTop, (C.contexts.assoc fill (C.project A) previous.projection).symm.trans
      ((congrArg (fun map => C.contexts.thenDo map previous.projection) readsMiddle).trans middleBottom)⟩

/-- The pullback of a map with the display lifting property retains
    it along every finite telescope projection. -/
theorem lifted_lifts {E : C.contexts.Obj} (products : DependentProducts C) (tower : Telescope C B E)
    (i : C.contexts.Hom X B) (lifts : C.LiftsProjections i) :
    C.LiftsProjections (tower.reindex i).pullback.right := by
  induction tower with
  | empty => exact lifts
  | snoc previous A earlier => exact C.liftsProjections_lift products A (previous.reindex i).pullback.right earlier

end Telescope
end SyntacticCwF
