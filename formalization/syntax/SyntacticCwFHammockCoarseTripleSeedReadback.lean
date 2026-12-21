import SyntacticCwFHammockCoarseTripleSeed
import SyntacticCwFHammockCoarseBackwardFusion
import SyntacticCwFHammockCoarseTripleCriticalPair

namespace SyntacticCwF.Hammock.CoarseTripleSeedReadback

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open RoofNerves
open OperationalHypercovers (HypercoverSystem)
open CoarseBackwardFusion (Pair Square category fusedArrow firstArrow nextArrow seed direct seedToDirect seedToComposite)
open CoarseTripleCriticalPair (MarkedArrow)
open MovingRoofs (Replacement Move)
open Reversals (WeakArrow)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M V : Marking C) (data : Replacement V M)
  (covers : HypercoverSystem (D := C) V.weak)
  (keeps : ∀ {A B} (f : C.Hom A B), V.weak f → M.weak f)
local infixr:70 " ≫ " => C.thenDo

/-- Generalized seed composition uses the very same graph as the old
    literal backward-pair implementation. -/
theorem binary_seed (p : Pair M) :
    (CoarseTripleSeed.merged covers
      (CoarseTripleSeed.selectedGraph V M data p.first p.firstMarked)
      (CoarseTripleSeed.selectedGraph V M data p.next p.nextMarked)).value =
    ((seedToComposite M V keeps data covers).component p).apex := rfl

variable {J : SortCategory.{u,u}} {A B D E : Functor J C}
  (a : MarkedArrow M B A) (b : MarkedArrow M D B) (c : MarkedArrow M E D)

def horizontal {F G H : Functor J C} (f : MarkedArrow M F G) (g : MarkedArrow M G H) : MarkedArrow M F H :=
  ⟨GuardedCarrierReflection.LocalizedEquivalence.compose f.value g.value, fun i => M.compose (f.marked i) (g.marked i)⟩

private def pair {P Q R : Functor J C} (f : MarkedArrow M Q P) (g : MarkedArrow M R Q) :
    Functor J (category M) where
  obj i := ⟨P.obj i, Q.obj i, R.obj i, f.value.component i, g.value.component i, f.marked i, g.marked i⟩
  map s := ⟨P.map s, Q.map s, R.map s, f.value.natural s, g.value.natural s⟩
  map_id i := Square.ext M (P.map_id i) (Q.map_id i) (R.map_id i)
  map_comp s t := Square.ext M (P.map_comp s t) (Q.map_comp s t) (R.map_comp s t)

/-- The two literal outer backward pairs for the moving triple. -/
def leftPair : Functor J (category M) := pair M (horizontal M b a) c

def rightPair : Functor J (category M) := pair M a (horizontal M c b)

private abbrev Arrows := UnrestrictedArrowSquares.category M

private theorem weakArrowEq {X Y : C.Obj} {f g : C.Hom X Y} (hf : M.weak f) (hg : M.weak g) (same : f = g) :
    (WeakArrow.mk X Y f hf : WeakArrow M) = WeakArrow.mk X Y g hg := by
  cases same
  rfl

private theorem squareHEq {p q p' q' : WeakArrow M} (left : p = p') (right : q = q')
    (f : (Arrows M).Hom p q) (g : (Arrows M).Hom p' q')
    (source : HEq f.source g.source) (target : HEq f.target g.target) : HEq f g := by
  cases left
  cases right
  exact heq_of_eq (UnrestrictedArrowSquares.Square.ext M (eq_of_heq source) (eq_of_heq target))

/-- The two actual coarse fusions have literally the same moving
    arrow functor. Only ordinary arrow associativity is used. -/
theorem fused : (leftPair M a b c).comp (fusedArrow M) = (rightPair M a b c).comp (fusedArrow M) := by
  have objs (i : J.Obj) : ((leftPair M a b c).comp (fusedArrow M)).obj i = ((rightPair M a b c).comp (fusedArrow M)).obj i :=
    weakArrowEq M _ _ (C.assoc (c.value.component i) (b.value.component i) (a.value.component i)).symm
  exact Functor.ext_pointwise objs (fun {_ _} _ => squareHEq M (objs _) (objs _) _ _ HEq.rfl HEq.rfl)

private def coarseSeed : Functor (Arrows M) (MovingRoofs.category M) where
  obj f := ⟨f.target, f.source, f.source, f.value, C.id _, f.weak⟩
  map s := ⟨s.target, s.source, s.source, s.commutes.symm, (C.then_id _).trans (C.id_then _).symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The two old binary corridors start from exactly the same original
    moving seed, including its literal identity return. -/
theorem seeds : (leftPair M a b c).comp (seed M) = (rightPair M a b c).comp (seed M) :=
  congrArg (fun F => F.comp (coarseSeed M)) (fused M a b c)

/-- Choosing the strong reversal after either fused coarse bracketing
    gives the same actual moving roof functor. -/
theorem selected : (leftPair M a b c).comp (direct M V data) = (rightPair M a b c).comp (direct M V data) :=
  congrArg (fun F => F.comp (CoarseBackwardFusion.reverseArrow M V data)) (fused M a b c)

private def intoSelected : Transformation (coarseSeed M)
    ((CoarseBackwardFusion.reverseArrow M V data).comp (MovingRoofs.widen V M keeps)) where
  component f := ⟨C.id _, C.id _, data.graph.component f,
    (data.graph_cover f).trans (C.then_id _).symm,
    (data.graph_exit f).trans (C.id_then _).symm⟩
  natural s := Move.ext ((C.then_id _).trans (C.id_then _).symm) ((C.then_id _).trans (C.id_then _).symm)
    (data.graph.natural s)

private def along {I K D : SortCategory.{u,u}} (F : Functor I K) {p q : Functor K D} (h : Transformation p q) :
    Transformation (F.comp p) (F.comp q) :=
  ⟨fun i => h.component (F.obj i), fun f => h.natural (F.map f)⟩

private theorem triangle_congr {F G : Functor J (Arrows M)} (same : F = G) :
    HEq (along F (intoSelected M V data keeps)) (along G (intoSelected M V data keeps)) := by
  cases same
  rfl

/-- The exact original seed-to-direct transformation of each binary
    corridor agrees after the strict change of coarse parentheses. -/
theorem seed_to_selected : HEq (along (leftPair M a b c) (seedToDirect M V keeps data))
    (along (rightPair M a b c) (seedToDirect M V keeps data)) :=
  triangle_congr M V data keeps (fused M a b c)

/-- Normalization uses one and the same seed under both original
    fold orders, without changing their moving exterior coordinates. -/
theorem normalized_seeds : (leftPair M a b c).comp (CoarseBackwardFusion.normalizedSeed M V data) =
    (rightPair M a b c).comp (CoarseBackwardFusion.normalizedSeed M V data) :=
  congrArg (fun F => F.comp (MovingRoofs.normalize V M data)) (seeds M a b c)

/-- The selected normalized direct roof in the old binary corridor
    also agrees strictly under this retag. -/
theorem normalized_selected : (leftPair M a b c).comp (CoarseBackwardFusion.normalizedDirect M V keeps data) =
    (rightPair M a b c).comp (CoarseBackwardFusion.normalizedDirect M V keeps data) :=
  congrArg (fun F => F.comp ((MovingRoofs.widen V M keeps).comp (MovingRoofs.normalize V M data))) (selected M V data a b c)

end
end SyntacticCwF.Hammock.CoarseTripleSeedReadback
