import SyntacticCwFHammockCoarseBackwardFusion
import CubicalSignatureHypercoverSpanComposition

namespace SyntacticCwF.Hammock.CoarseBackwardRightUnit

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open RoofNerves
open OperationalHypercovers (HypercoverSystem)
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open NatCubical.Glue.Sections.SignatureHypercoverSpanComposition (detect)
open Reversals (WeakArrow)
open MovingRoofs (Replacement Move)
open CoarseBackwardFusion (pairAt firstArrow nextArrow reverseArrow composite direct seed fusedArrow graphPair_left graphPair_right)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M V : Marking C) (data : Replacement V M)
  (covers : HypercoverSystem (D := C) V.weak)
local infixr:70 " ≫ " => C.thenDo

private abbrev Arrows := UnrestrictedArrowSquares.category M
private abbrev Strong := MovingRoofs.category V
private abbrev Coarse := MovingRoofs.category M

/-- Append the original identity backward edge to a moving coarse
    arrow without changing either of its exterior side arrows. -/
def pad : Functor (Arrows M) (CoarseBackwardFusion.category M) where
  obj f := ⟨f.target, f.source, f.source, f.value, C.id f.source, f.weak, M.identity _⟩
  map s := ⟨s.target, s.source, s.source, s.commutes.symm, (C.then_id _).trans (C.id_then _).symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem arrow_eq {A B : C.Obj} {f g : C.Hom A B} (fm : M.weak f) (gm : M.weak g) (same : f = g) :
    (WeakArrow.mk A B f fm : WeakArrow M) = WeakArrow.mk A B g gm := by
  cases same
  rfl

private theorem sameArrow {f g f' g' : WeakArrow M} {s : (Arrows M).Hom f g} {t : (Arrows M).Hom f' g'}
    (readF : f = f') (readG : g = g') (left : HEq s.source t.source) (right : HEq s.target t.target) : HEq s t := by
  cases readF
  cases readG
  exact heq_of_eq (UnrestrictedArrowSquares.Square.ext M (eq_of_heq left) (eq_of_heq right))

/-- Literal backward fusion of a following identity recovers the
    same whole coarse arrow, even on arbitrary strict squares. -/
theorem fused_is_original : (pad M).comp (fusedArrow M) = Nerve.identity (Arrows M) := by
  have objects (f : WeakArrow M) : ((pad M).comp (fusedArrow M)).obj f = f := by
    cases f with
    | mk A B f marked => exact arrow_eq M _ _ (C.id_then f)
  exact Functor.ext_pointwise objects (fun {_ _} _ => sameArrow M (objects _) (objects _) HEq.rfl HEq.rfl)

abbrev original := reverseArrow M V data
abbrev pulled := (pad M).comp (composite M V data covers)

private abbrev firstAt (f : WeakArrow M) := (original M V data).obj f
private abbrev idAt (f : WeakArrow M) := ((pad M).comp (nextArrow M)).obj f
private abbrev identityGraph (f : WeakArrow M) := data.graph.component (idAt M f)
private abbrev chosen (f : WeakArrow M) := pairAt M V data covers ((pad M).obj f)

private theorem fits (f : WeakArrow M) :
    C.id (firstAt M V data f).apex ≫ (firstAt M V data f).right =
      ((firstAt M V data f).right ≫ identityGraph M V data f) ≫ data.cover.component (idAt M f) :=
  (C.id_then _).trans ((C.assoc _ _ _).trans ((congrArg (C.thenDo (firstAt M V data f).right)
    (data.graph_cover (idAt M f))).trans (C.then_id _))).symm

/-- The actual section of the unit pullback, built from the chosen
    identity graph and the original return of the selected roof. -/
def insert (f : WeakArrow M) : C.Hom (firstAt M V data f).apex (chosen M V data covers f).apex :=
  (chosen M V data covers f).lift _ _ (fits M V data f)

theorem insert_left (f : WeakArrow M) : insert M V data covers f ≫ (chosen M V data covers f).left = C.id _ :=
  (chosen M V data covers f).lift_left _ _ _

theorem insert_right (f : WeakArrow M) : insert M V data covers f ≫ (chosen M V data covers f).right =
    (firstAt M V data f).right ≫ identityGraph M V data f :=
  (chosen M V data covers f).lift_right _ _ _

private theorem insert_natural {f g : WeakArrow M} (change : (Arrows M).Hom f g) :
    ((original M V data).map change).apex ≫ insert M V data covers g =
      insert M V data covers f ≫ ((pulled M V data covers).map change).apex := by
  let lf := ((original M V data).map change).apex
  let qt := ((pulled M V data covers).map change).apex
  let rf := data.selected.map (((pad M).comp (nextArrow M)).map change)
  apply detect (chosen M V data covers g)
  · have toLeft : qt ≫ (chosen M V data covers g).left = (chosen M V data covers f).left ≫ lf :=
      (CoarseBackwardFusion.pullbackToFirst M V data covers).natural ((pad M).map change)
    have left : (lf ≫ insert M V data covers g) ≫ (chosen M V data covers g).left = lf :=
      (C.assoc _ _ _).trans ((congrArg (C.thenDo lf) (insert_left M V data covers g)).trans (C.then_id _))
    have right : (insert M V data covers f ≫ qt) ≫ (chosen M V data covers g).left = lf :=
      (C.assoc _ _ _).trans ((congrArg (C.thenDo (insert M V data covers f)) toLeft).trans
        ((C.assoc _ _ _).symm.trans ((congrArg (· ≫ lf) (insert_left M V data covers f)).trans (C.id_then _))))
    exact left.trans right.symm
  · have toRight : qt ≫ (chosen M V data covers g).right = (chosen M V data covers f).right ≫ rf :=
      (CoarseBackwardFusion.pullbackToNext M V data covers).natural ((pad M).map change)
    have returnReads := ((original M V data).map change).readsRight
    have graphReads := data.graph.natural (((pad M).comp (nextArrow M)).map change)
    have left : (lf ≫ insert M V data covers g) ≫ (chosen M V data covers g).right =
        (firstAt M V data f).right ≫ (identityGraph M V data f ≫ rf) :=
      (C.assoc _ _ _).trans ((congrArg (C.thenDo lf) (insert_right M V data covers g)).trans
        ((C.assoc _ _ _).symm.trans ((congrArg (· ≫ identityGraph M V data g) returnReads).trans
          ((C.assoc _ _ _).trans (congrArg (C.thenDo (firstAt M V data f).right) graphReads)))))
    have right : (insert M V data covers f ≫ qt) ≫ (chosen M V data covers g).right =
        (firstAt M V data f).right ≫ (identityGraph M V data f ≫ rf) :=
      (C.assoc _ _ _).trans ((congrArg (C.thenDo (insert M V data covers f)) toRight).trans
        ((C.assoc _ _ _).symm.trans ((congrArg (· ≫ rf) (insert_right M V data covers f)).trans (C.assoc _ _ _))))
    exact left.trans right.symm

/-- The unit refinement is a strict natural transformation of the
    actual strong roofs with unchanged moving exterior endpoints. -/
def insertion : Transformation (original M V data) (pulled M V data covers) where
  component f :=
    ⟨C.id _, C.id _, insert M V data covers f,
      (C.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (insert_left M V data covers f)).trans
        ((C.id_then _).trans (C.then_id _).symm)),
      (C.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (insert_right M V data covers f)).trans
        ((C.assoc _ _ _).trans ((congrArg (C.thenDo _) (data.graph_exit (idAt M f))).trans rfl)))⟩
  natural s := Move.ext ((C.then_id _).trans (C.id_then _).symm)
    ((C.then_id _).trans (C.id_then _).symm) (insert_natural M V data covers s)

theorem direct_is_original : (pad M).comp (direct M V data) = original M V data :=
  congrArg (fun F => F.comp (original M V data)) (fused_is_original M)

variable (keeps : ∀ {A B} (f : C.Hom A B), V.weak f → M.weak f)

theorem readGraph {f g : WeakArrow M} (same : f = g) : HEq (data.graph.component f) (data.graph.component g) := by
  cases same
  rfl

/-- The graph into the chosen unit pullback is exactly the original
    graph followed by the unit refinement. This is a prequotient
    comparison of both actual pullback projections. -/
theorem seed_apex_triangle (f : WeakArrow M) :
    data.graph.component f ≫ insert M V data covers f =
      ((CoarseBackwardFusion.seedToComposite M V keeps data covers).component ((pad M).obj f)).apex := by
  apply detect (chosen M V data covers f)
  · have left := graphPair_left M V data covers ((pad M).obj f)
    exact (C.assoc _ _ _).trans ((congrArg (C.thenDo _) (insert_left M V data covers f)).trans
      ((C.then_id _).trans ((C.id_then _).symm.trans left.symm)))
  · exact (C.assoc _ _ _).trans ((congrArg (C.thenDo _) (insert_right M V data covers f)).trans
      ((C.assoc _ _ _).symm.trans ((congrArg (· ≫ identityGraph M V data f) (data.graph_exit f)).trans
        ((C.id_then _).trans (graphPair_right M V data covers ((pad M).obj f)).symm))))


private theorem transformationExt {F G : Functor (Arrows M) (Coarse M)} {f g : Transformation F G}
    (same : ∀ i, f.component i = g.component i) : f = g := by
  cases f
  cases g
  cases funext same
  rfl

abbrev originalSeed := (pad M).comp (seed M)

/-- The old fused seed mapped to the selected reversal of the
    unpadded coarse arrow. -/
def seedToOriginal : Transformation (originalSeed M) ((original M V data).comp (MovingRoofs.widen V M keeps)) where
  component f := ⟨C.id _, C.id _, data.graph.component f,
    (data.graph_cover f).trans ((C.then_id (C.id _ ≫ f.value)).trans (C.id_then f.value)).symm,
    (data.graph_exit f).trans (C.id_then _).symm⟩
  natural s := Move.ext ((C.then_id _).trans (C.id_then _).symm)
    ((C.then_id _).trans (C.id_then _).symm) (data.graph.natural s)

private def precompose {I J D : SortCategory.{u,u}} (k : Functor I J) {F G : Functor J D}
    (f : Transformation F G) : Transformation (k.comp F) (k.comp G) :=
  ⟨fun i => f.component (k.obj i), fun g => f.natural (k.map g)⟩

private def postcompose {I J D : SortCategory.{u,u}} {F G : Functor I J}
    (f : Transformation F G) (k : Functor J D) : Transformation (F.comp k) (G.comp k) :=
  ⟨fun i => k.map (f.component i), fun g => (k.map_comp _ _).symm.trans
    ((congrArg k.map (f.natural g)).trans (k.map_comp _ _))⟩

private theorem transformationHEq {F G G' : Functor (Arrows M) (Coarse M)} (target : G = G')
    (f : Transformation F G) (g : Transformation F G') (same : ∀ i, HEq (f.component i) (g.component i)) : HEq f g := by
  cases target
  exact heq_of_eq (transformationExt M (fun i => eq_of_heq (same i)))

private theorem moveHEq {P Q R : MovingRoofs.Roof M} (dest : Q = R) (f : Move P Q) (g : Move P R)
    (left : HEq f.left g.left) (right : HEq f.right g.right) (apex : HEq f.apex g.apex) : HEq f g := by
  cases dest
  exact heq_of_eq (Move.ext (eq_of_heq left) (eq_of_heq right) (eq_of_heq apex))

/-- The seed-to-original arrow is exactly the old seed-to-direct
    arrow after removing the literal identity from the coarse fuse. -/
theorem seedToOriginal_reads : HEq (seedToOriginal M V data keeps)
    (precompose (pad M) (CoarseBackwardFusion.seedToDirect M V keeps data)) := by
  have targets := congrArg (fun F => F.comp (MovingRoofs.widen V M keeps)) (direct_is_original M V data).symm
  refine transformationHEq M targets _ _ ?_
  intro f
  have target := congrArg (fun F : Functor (Arrows M) (Coarse M) => F.obj f) targets
  have coarseRead := congrArg (fun F : Functor (Arrows M) (Arrows M) => F.obj f) (fused_is_original M).symm
  exact moveHEq M target _ _ HEq.rfl HEq.rfl (readGraph M V data coarseRead)

abbrev widenInsertion := postcompose (insertion M V data covers) (MovingRoofs.widen V M keeps)
abbrev seedToPulled := precompose (pad M) (CoarseBackwardFusion.seedToComposite M V keeps data covers)

/-- The actual seed triangle of moving strict coarse roofs commutes
    prior to any dagger or hammock quotient. -/
theorem seed_triangle : compose (seedToOriginal M V data keeps) (widenInsertion M V data covers keeps) =
    seedToPulled M V data covers keeps :=
  transformationExt M fun f => Move.ext (C.id_then _) (C.id_then _) (seed_apex_triangle M V data covers keeps f)

abbrev normalize := MovingRoofs.normalize V M data
abbrev normalizedFromSeed := postcompose (seedToOriginal M V data keeps) (normalize M V data)
abbrev normalizedToPulled := postcompose (widenInsertion M V data covers keeps) (normalize M V data)
abbrev normalizedDirectToPulled := postcompose (seedToPulled M V data covers keeps) (normalize M V data)

private theorem strongTransExt {F G : Functor (Arrows M) (Strong V)} {f g : Transformation F G}
    (same : ∀ i, f.component i = g.component i) : f = g := by
  cases f
  cases g
  cases funext same
  rfl

/-- Normalizing the actual right-unit triangle preserves its three
    exact original arrows and their composite. -/
theorem normalized_triangle : compose (normalizedFromSeed M V data keeps) (normalizedToPulled M V data covers keeps) =
    normalizedDirectToPulled M V data covers keeps := by
  apply strongTransExt M V
  intro f
  exact ((normalize M V data).map_comp _ _).symm.trans
    (congrArg (normalize M V data).map (congrArg (fun r => r.component f) (seed_triangle M V data covers keeps)))

/-- The old chosen normalization units fit the strict natural square
    comparing the normalized and unnormalized right-unit lifts. -/
theorem unit_square (f : WeakArrow M) :
    (Strong V).thenDo ((MovingRoofs.unitStrong V M keeps data).component ((original M V data).obj f))
      ((normalizedToPulled M V data covers keeps).component f) =
    (Strong V).thenDo ((insertion M V data covers).component f)
      ((MovingRoofs.unitStrong V M keeps data).component ((pulled M V data covers).obj f)) :=
  ((MovingRoofs.unitStrong V M keeps data).natural ((insertion M V data covers).component f)).symm

end
end SyntacticCwF.Hammock.CoarseBackwardRightUnit
