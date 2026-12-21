import SyntacticCwFHammockMovingRoofs
import CubicalSignatureGuardedHomotopyZigzags

namespace SyntacticCwF.Hammock.CoarseBackwardFusion

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open RoofNerves
open OperationalHypercovers (HypercoverSystem Pullback)
open Reversals (WeakArrow)
open MovingRoofs (Roof Move Replacement)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C)
local infixr:70 " ≫ " => C.thenDo

structure Pair where
  incoming : C.Obj
  middle : C.Obj
  outgoing : C.Obj
  first : C.Hom middle incoming
  next : C.Hom outgoing middle
  firstMarked : M.weak first
  nextMarked : M.weak next

structure Square (a b : Pair M) where
  incoming : C.Hom a.incoming b.incoming
  middle : C.Hom a.middle b.middle
  outgoing : C.Hom a.outgoing b.outgoing
  first : middle ≫ b.first = a.first ≫ incoming
  next : outgoing ≫ b.next = a.next ≫ middle

theorem Square.ext {a b : Pair M} {f g : Square M a b}
    (left : f.incoming = g.incoming) (middle : f.middle = g.middle) (right : f.outgoing = g.outgoing) : f = g := by
  cases f
  cases g
  cases left
  cases middle
  cases right
  rfl

/-- The input of a literal backward fusion, with its three moving
    vertices and arbitrary strict side squares. -/
def category : SortCategory.{u,u} where
  Obj := Pair M
  Hom := Square M
  id p := ⟨C.id p.incoming, C.id p.middle, C.id p.outgoing,
    (C.id_then _).trans (C.then_id _).symm, (C.id_then _).trans (C.then_id _).symm⟩
  thenDo f g := ⟨f.incoming ≫ g.incoming, f.middle ≫ g.middle, f.outgoing ≫ g.outgoing,
    MovingRoofs.paste f.first g.first, MovingRoofs.paste f.next g.next⟩
  id_then _ := Square.ext M (C.id_then _) (C.id_then _) (C.id_then _)
  then_id _ := Square.ext M (C.then_id _) (C.then_id _) (C.then_id _)
  assoc _ _ _ := Square.ext M (C.assoc _ _ _) (C.assoc _ _ _) (C.assoc _ _ _)

private abbrev Arrows := UnrestrictedArrowSquares.category M

def firstArrow : Functor (category M) (Arrows M) where
  obj a := ⟨a.middle, a.incoming, a.first, a.firstMarked⟩
  map f := ⟨f.middle, f.incoming, f.first.symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def nextArrow : Functor (category M) (Arrows M) where
  obj a := ⟨a.outgoing, a.middle, a.next, a.nextMarked⟩
  map f := ⟨f.outgoing, f.middle, f.next.symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def fusedArrow : Functor (category M) (Arrows M) where
  obj a := ⟨a.outgoing, a.incoming, a.next ≫ a.first, M.compose a.nextMarked a.firstMarked⟩
  map {a b} f := ⟨f.outgoing, f.incoming, ((C.assoc f.outgoing b.next b.first).symm.trans
    ((congrArg (· ≫ b.first) f.next).trans
      ((C.assoc a.next f.middle b.first).trans
        ((congrArg (C.thenDo a.next) f.first).trans (C.assoc a.next a.first f.incoming).symm)))).symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable (V : Marking C) (keeps : ∀ {A B} (f : C.Hom A B), V.weak f → M.weak f)
  (data : Replacement V M) (covers : HypercoverSystem (D := C) V.weak)

private abbrev Strong := MovingRoofs.category V
private abbrev Coarse := MovingRoofs.category M

/-- Reversal of a displayed arrow as a roof, keeping both actual
    endpoint diagrams and all chosen natural squares. -/
def reverseArrow : Functor (Arrows M) (Strong V) where
  obj a := ⟨a.target, a.source, data.selected.obj a, data.cover.component a, data.exit.component a, data.coverMarked a⟩
  map s := ⟨s.target, s.source, data.selected.map s, data.cover.natural s, data.exit.natural s⟩
  map_id a := Move.ext rfl rfl (data.selected.map_id a)
  map_comp first next := Move.ext rfl rfl (data.selected.map_comp first next)

abbrev firstRoof := (firstArrow M).comp (reverseArrow M V data)
abbrev nextRoof := (nextArrow M).comp (reverseArrow M V data)

/-- The selected strong roof for the single fused backwards edge. -/
abbrev direct := (fusedArrow M).comp (reverseArrow M V data)

private abbrev firstAt (a : Pair M) := (firstRoof M V data).obj a
private abbrev nextAt (a : Pair M) := (nextRoof M V data).obj a
private abbrev picked (a : Pair M) := covers.baseChange (firstAt M V data a).right (nextAt M V data a).left (nextAt M V data a).marked
abbrev pairAt (a : Pair M) := (picked M V data covers a).val

private def compositionObject (a : Pair M) : Roof V :=
  let p := pairAt M V data covers a
  ⟨a.incoming, a.outgoing, p.apex, p.left ≫ (firstAt M V data a).left,
    p.right ≫ (nextAt M V data a).right, covers.composition (picked M V data covers a).property (firstAt M V data a).marked⟩

private theorem pullback_ext {A B D E : C.Obj} {a : C.Hom A D} {b : C.Hom B D}
    (p : Pullback a b) {f g : C.Hom E p.apex}
    (left : f ≫ p.left = g ≫ p.left) (right : f ≫ p.right = g ≫ p.right) : f = g := by
  have fit : (g ≫ p.left) ≫ a = (g ≫ p.right) ≫ b :=
    (C.assoc _ _ _).trans ((congrArg (C.thenDo g) p.square).trans (C.assoc _ _ _).symm)
  exact (p.unique _ _ fit f left right).trans (p.unique _ _ fit g rfl rfl).symm

section ComposeMove

variable {a b : Pair M} (s : Square M a b)

private abbrev src := pairAt M V data covers a
private abbrev dst := pairAt M V data covers b
private abbrev fmove := (firstRoof M V data).map s
private abbrev gmove := (nextRoof M V data).map s

private theorem moveFits :
    ((src M V data covers (a := a)).left ≫ (fmove M V data s).apex) ≫ (firstAt M V data b).right =
      ((src M V data covers (a := a)).right ≫ (gmove M V data s).apex) ≫ (nextAt M V data b).left := by
  let p := src M V data covers (a := a)
  exact (C.assoc _ _ _).trans
    ((congrArg (C.thenDo p.left) (fmove M V data s).readsRight).trans
      ((C.assoc _ _ _).symm.trans ((congrArg (· ≫ s.middle) p.square).trans
        ((C.assoc _ _ _).trans
          ((congrArg (C.thenDo p.right) (gmove M V data s).readsLeft).symm.trans (C.assoc _ _ _).symm)))))

private def chosenMove : C.Hom (src M V data covers (a := a)).apex (dst M V data covers (b := b)).apex :=
  (dst M V data covers (b := b)).lift _ _ (moveFits M V data covers s)

private theorem moveLeft :
    chosenMove M V data covers s ≫ (dst M V data covers (b := b)).left =
      (src M V data covers (a := a)).left ≫ (fmove M V data s).apex :=
  (dst M V data covers (b := b)).lift_left _ _ _

private theorem moveRight :
    chosenMove M V data covers s ≫ (dst M V data covers (b := b)).right =
      (src M V data covers (a := a)).right ≫ (gmove M V data s).apex :=
  (dst M V data covers (b := b)).lift_right _ _ _

private def compositionMove : Move (compositionObject M V data covers a) (compositionObject M V data covers b) :=
  ⟨s.incoming, s.outgoing, chosenMove M V data covers s,
    (C.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (firstAt M V data b).left) (moveLeft M V data covers s)).trans
        ((C.assoc _ _ _).trans ((congrArg (C.thenDo (src M V data covers (a := a)).left)
          (fmove M V data s).readsLeft).trans (C.assoc _ _ _).symm))),
    (C.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (nextAt M V data b).right) (moveRight M V data covers s)).trans
        ((C.assoc _ _ _).trans ((congrArg (C.thenDo (src M V data covers (a := a)).right)
          (gmove M V data s).readsRight).trans (C.assoc _ _ _).symm)))⟩

end ComposeMove

/-- Compose the original two chosen reversals by the actual strong
    hypercover base change. Pullback uniqueness handles moving
    middle objects as well as fixed ones. -/
def composite : Functor (category M) (Strong V) where
  obj := compositionObject M V data covers
  map := compositionMove M V data covers
  map_id a := Move.ext rfl rfl (pullback_ext _
    ((moveLeft M V data covers ((category M).id a)).trans
      ((congrArg (C.thenDo (pairAt M V data covers a).left) (congrArg Move.apex ((firstRoof M V data).map_id a))).trans
        ((C.then_id _).trans (C.id_then _).symm)))
    ((moveRight M V data covers ((category M).id a)).trans
      ((congrArg (C.thenDo (pairAt M V data covers a).right) (congrArg Move.apex ((nextRoof M V data).map_id a))).trans
        ((C.then_id _).trans (C.id_then _).symm))))
  map_comp {a b c} first next := by
    refine Move.ext (a := compositionMove M V data covers ((category M).thenDo first next))
      (b := (Strong V).thenDo (compositionMove M V data covers first) (compositionMove M V data covers next)) rfl rfl ?_
    apply pullback_ext (pairAt M V data covers c)
    · have mapComp := congrArg (fun f => f.apex) ((firstRoof M V data).map_comp first next)
      have read := (moveLeft M V data covers ((category M).thenDo first next)).trans
        (congrArg (C.thenDo (pairAt M V data covers a).left) mapComp)
      have compare := (C.assoc (chosenMove M V data covers first) (chosenMove M V data covers next)
        (pairAt M V data covers c).left).trans
          (congrArg (C.thenDo (chosenMove M V data covers first)) (moveLeft M V data covers next))
      have tail := (C.assoc _ _ _).symm.trans ((congrArg (· ≫ (fmove M V data next).apex)
        (moveLeft M V data covers first)).trans (C.assoc _ _ _))
      exact read.trans (compare.trans tail).symm
    · have mapComp := congrArg (fun f => f.apex) ((nextRoof M V data).map_comp first next)
      have read := (moveRight M V data covers ((category M).thenDo first next)).trans
        (congrArg (C.thenDo (pairAt M V data covers a).right) mapComp)
      have compare := (C.assoc (chosenMove M V data covers first) (chosenMove M V data covers next)
        (pairAt M V data covers c).right).trans
          (congrArg (C.thenDo (chosenMove M V data covers first)) (moveRight M V data covers next))
      have tail := (C.assoc _ _ _).symm.trans ((congrArg (· ≫ (gmove M V data next).apex)
        (moveRight M V data covers first)).trans (C.assoc _ _ _))
      exact read.trans (compare.trans tail).symm


/-- The actual pullback apex as a functor, retaining its original row maps. -/
def pullbackApex : Functor (category M) C where
  obj a := (pairAt M V data covers a).apex
  map s := chosenMove M V data covers s
  map_id a := congrArg Move.apex ((composite M V data covers).map_id a)
  map_comp f g := congrArg Move.apex ((composite M V data covers).map_comp f g)

def pullbackToFirst : Transformation (pullbackApex M V data covers) ((firstArrow M).comp data.selected) where
  component a := (pairAt M V data covers a).left
  natural s := moveLeft M V data covers s

def pullbackToNext : Transformation (pullbackApex M V data covers) ((nextArrow M).comp data.selected) where
  component a := (pairAt M V data covers a).right
  natural s := moveRight M V data covers s

theorem pullbackToFirst_strong (a : Pair M) : V.weak ((pullbackToFirst M V data covers).component a) :=
  (picked M V data covers a).property

theorem pullbackSquare (a : Pair M) :
    (pullbackToFirst M V data covers).component a ≫ (firstAt M V data a).right =
      (pullbackToNext M V data covers).component a ≫ (nextAt M V data a).left :=
  (pairAt M V data covers a).square


/-- The unstrengthened composite roof has the original composite
    as denominator and the literal identity as return. -/
def seed : Functor (category M) (Coarse M) where
  obj a := ⟨a.incoming, a.outgoing, a.outgoing, a.next ≫ a.first, C.id a.outgoing,
    M.compose a.nextMarked a.firstMarked⟩
  map s := ⟨s.incoming, s.outgoing, s.outgoing, ((fusedArrow M).map s).commutes.symm,
    (C.then_id _).trans (C.id_then _).symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The graph of the composite arrow refines its chosen strong roof
    strictly, with identity exterior components. -/
def seedToDirect :
    Transformation (seed M) ((direct M V data).comp (MovingRoofs.widen V M keeps)) where
  component a := ⟨C.id _, C.id _, data.graph.component ((fusedArrow M).obj a),
    (data.graph_cover ((fusedArrow M).obj a)).trans (C.then_id _).symm,
    (data.graph_exit ((fusedArrow M).obj a)).trans (C.id_then _).symm⟩
  natural s := Move.ext ((C.then_id _).trans (C.id_then _).symm)
    ((C.then_id _).trans (C.id_then _).symm) (data.graph.natural ((fusedArrow M).map s))

private abbrev firstGraph (a : Pair M) := data.graph.component ((firstArrow M).obj a)
private abbrev nextGraph (a : Pair M) := data.graph.component ((nextArrow M).obj a)

private theorem graphFits (a : Pair M) :
    (a.next ≫ firstGraph M V data a) ≫ (firstAt M V data a).right =
      nextGraph M V data a ≫ (nextAt M V data a).left :=
  (C.assoc _ _ _).trans ((congrArg (C.thenDo a.next) (data.graph_exit ((firstArrow M).obj a))).trans
    ((C.then_id _).trans (data.graph_cover ((nextArrow M).obj a)).symm))

private def graphPair (a : Pair M) : C.Hom a.outgoing (pairAt M V data covers a).apex :=
  (pairAt M V data covers a).lift (a.next ≫ firstGraph M V data a) (nextGraph M V data a)
    (graphFits M V data a)

theorem graphPair_left (a : Pair M) :
    graphPair M V data covers a ≫ (pairAt M V data covers a).left = a.next ≫ firstGraph M V data a :=
  (pairAt M V data covers a).lift_left _ _ _

theorem graphPair_right (a : Pair M) :
    graphPair M V data covers a ≫ (pairAt M V data covers a).right = nextGraph M V data a :=
  (pairAt M V data covers a).lift_right _ _ _

private theorem graphPair_natural {a b : Pair M} (s : Square M a b) :
    graphPair M V data covers a ≫ chosenMove M V data covers s =
      s.outgoing ≫ graphPair M V data covers b := by
  apply pullback_ext (pairAt M V data covers b)
  · have first := (C.assoc _ _ _).trans (congrArg (C.thenDo (graphPair M V data covers a)) (moveLeft M V data covers s))
    have second := (C.assoc _ _ _).symm.trans (congrArg (· ≫ (fmove M V data s).apex) (graphPair_left M V data covers a))
    have third := (C.assoc _ _ _).trans (congrArg (C.thenDo a.next) (data.graph.natural ((firstArrow M).map s)).symm)
    have fourth := (C.assoc _ _ _).symm.trans ((congrArg (· ≫ firstGraph M V data b) s.next.symm).trans (C.assoc _ _ _))
    have last := (C.assoc _ _ _).trans (congrArg (C.thenDo s.outgoing) (graphPair_left M V data covers b))
    exact first.trans (second.trans (third.trans (fourth.trans last.symm)))
  · have first := (C.assoc _ _ _).trans (congrArg (C.thenDo (graphPair M V data covers a)) (moveRight M V data covers s))
    have second := (C.assoc _ _ _).symm.trans (congrArg (· ≫ (gmove M V data s).apex) (graphPair_right M V data covers a))
    have third := (data.graph.natural ((nextArrow M).map s)).symm
    have last := (C.assoc _ _ _).trans (congrArg (C.thenDo s.outgoing) (graphPair_right M V data covers b))
    exact first.trans (second.trans (third.trans last.symm))

/-- The graph into the actual chosen pullback refines the literal
    fused coarse arrow, preserving both triangles and all moving
    side squares. -/
def seedToComposite :
    Transformation (seed M) ((composite M V data covers).comp (MovingRoofs.widen V M keeps)) where
  component a := ⟨C.id _, C.id _, graphPair M V data covers a,
    (C.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (firstAt M V data a).left) (graphPair_left M V data covers a)).trans
        ((C.assoc _ _ _).trans ((congrArg (C.thenDo a.next) (data.graph_cover ((firstArrow M).obj a))).trans
          (C.then_id _).symm))),
    (C.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (nextAt M V data a).right) (graphPair_right M V data covers a)).trans
        ((data.graph_exit ((nextArrow M).obj a)).trans (C.id_then _).symm))⟩
  natural s := Move.ext ((C.then_id _).trans (C.id_then _).symm)
    ((C.then_id _).trans (C.id_then _).symm) (graphPair_natural M V data covers s).symm

private def before {A B D : SortCategory.{u,u}} {F G : Functor B D}
    (f : Functor A B) (h : Transformation F G) : Transformation (f.comp F) (f.comp G) :=
  ⟨fun i => h.component (f.obj i), fun x => h.natural (f.map x)⟩

private def after {A B D : SortCategory.{u,u}} {F G : Functor A B}
    (h : Transformation F G) (f : Functor B D) : Transformation (F.comp f) (G.comp f) :=
  ⟨fun i => f.map (h.component i), fun x => (f.map_comp _ _).symm.trans
    ((congrArg f.map (h.natural x)).trans (f.map_comp _ _))⟩

private abbrev withNormalized := (MovingRoofs.widen V M keeps).comp (MovingRoofs.normalize V M data)

abbrev normalizedSeed := (seed M).comp (MovingRoofs.normalize V M data)
abbrev normalizedDirect := (direct M V data).comp (withNormalized M V keeps data)
abbrev normalizedComposite := (composite M V data covers).comp (withNormalized M V keeps data)

def directToNormalized : Transformation (direct M V data) (normalizedDirect M V keeps data) :=
  before (direct M V data) (MovingRoofs.unitStrong V M keeps data)

def normalizedSeedToDirect : Transformation (normalizedSeed M V data) (normalizedDirect M V keeps data) :=
  after (seedToDirect M V keeps data) (MovingRoofs.normalize V M data)

def normalizedSeedToComposite :
    Transformation (normalizedSeed M V data) (normalizedComposite M V keeps data covers) :=
  after (seedToComposite M V keeps data covers) (MovingRoofs.normalize V M data)

def compositeToNormalized :
    Transformation (composite M V data covers) (normalizedComposite M V keeps data covers) :=
  before (composite M V data covers) (MovingRoofs.unitStrong V M keeps data)

include keeps in
/-- The two strong roof diagrams for an ambient weak fusion are
    connected by four actual natural comparisons, entirely in
    the category with strong denominators. No joint product or
    same-class cancellation is needed to build this corridor. -/
theorem normalizedFusion :
    GuardedHomotopyZigzags.SimplicialZigzag (direct M V data) (composite M V data covers) :=
  .trans (.step (Nerve.transformationHomotopy (directToNormalized M V keeps data)))
    (.trans (.reverse (.step (Nerve.transformationHomotopy (normalizedSeedToDirect M V keeps data))))
      (.trans (.step (Nerve.transformationHomotopy (normalizedSeedToComposite M V keeps data covers)))
        (.reverse (.step (Nerve.transformationHomotopy (compositeToNormalized M V keeps data covers))))))

end
end SyntacticCwF.Hammock.CoarseBackwardFusion
