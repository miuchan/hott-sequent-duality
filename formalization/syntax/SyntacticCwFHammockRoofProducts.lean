import CubicalSignatureSimplicialProductRealization
import CubicalSignatureHypercoverSpanComposition
import CubicalSignatureMarkedRoofTargetChange

namespace SyntacticCwF.Hammock.RoofProducts

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle HypercoverSystem Pullback)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Transformation Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial Realization)
open NatCubical.Glue.Sections.SignatureSimplicialMappingObject (product)
open NatCubical.Glue.Sections.SignatureMarkedRoofTargetChange (post)
open NatCubical.Glue.Sections.SignatureSimplicialProductRealization (pair)
open NatCubical.Glue.Sections
open SignatureHypercoverSpanComposition (detect)

universe u v w

private def productCategory (A B : SortCategory.{u,u}) : SortCategory.{u,u} where
  Obj := A.Obj × B.Obj
  Hom first next := A.Hom first.1 next.1 × B.Hom first.2 next.2
  id p := (A.id p.1, B.id p.2)
  thenDo f g := (A.thenDo f.1 g.1, B.thenDo f.2 g.2)
  id_then f := Prod.ext (A.id_then f.1) (B.id_then f.2)
  then_id f := Prod.ext (A.then_id f.1) (B.then_id f.2)
  assoc f g h := Prod.ext (A.assoc f.1 g.1 h.1) (B.assoc f.2 g.2 h.2)

private def fstFunctor (A B : SortCategory.{u,u}) : Functor (productCategory A B) A where
  obj p := p.1
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

private def sndFunctor (A B : SortCategory.{u,u}) : Functor (productCategory A B) B where
  obj p := p.2
  map f := f.2
  map_id _ := rfl
  map_comp _ _ := rfl

private def nerveProduct (A B : SortCategory.{u,u}) :
    Simplicial.Map (Simplicial.nerve (productCategory A B)) (product (Simplicial.nerve A) (Simplicial.nerve B)) :=
  pair (Simplicial.nerveMap (fstFunctor A B)) (Simplicial.nerveMap (sndFunctor A B))

private def nerveProductBack (A B : SortCategory.{u,u}) :
    Simplicial.Map (product (Simplicial.nerve A) (Simplicial.nerve B)) (Simplicial.nerve (productCategory A B)) where
  apply x :=
    ⟨fun i => (x.1.obj i, x.2.obj i), fun move => (x.1.map move, x.2.map move),
      fun i => Prod.ext (x.1.map_id i) (x.2.map_id i),
      fun first second => Prod.ext (x.1.map_comp first second) (x.2.map_comp first second)⟩
  natural _ _ := rfl

private def nerveProductInverse (A B : SortCategory.{u,u}) :
    Inverse (E := Simplicial.category) (nerveProduct A B) :=
  ⟨nerveProductBack A B, rfl, rfl⟩

variable {C : SortCategory.{u,u}} {W : ∀ {A B : C.Obj}, C.Hom A B → Prop}
  (system : HypercoverSystem (D := C) W)
variable {S X Y : C.Obj} {l : C.Hom X S} {r : C.Hom Y S} (P : Pullback (D := C) l r)
  (terminal : ∀ {A : C.Obj} (first next : C.Hom A S), first = next)

local infixr:70 " ≫ " => C.thenDo

private abbrev RoofPairs := productCategory (Cocycle.category W S X) (Cocycle.category W S Y)
private abbrev ProductRoofs := Cocycle.category W S P.apex

private def split : Functor (ProductRoofs (W := W) P) (RoofPairs (W := W) (X := X) (Y := Y) (S := S)) where
  obj a := ((post W S P.left).obj a, (post W S P.right).obj a)
  map f := ((post W S P.left).map f, (post W S P.right).map f)
  map_id _ := rfl
  map_comp _ _ := rfl

private def anchor (roof : Cocycle W S X) : Cocycle W S S :=
  ⟨roof.apex, roof.left, roof.left, roof.cover⟩

private def anchorMove {first next : Cocycle W S X} (move : Cocycle.Refinement W first next) :
    Cocycle.Refinement W (anchor first) (anchor next) :=
  ⟨move.value, move.left, move.left⟩

private def joint (x : Cocycle W S X) (y : Cocycle W S Y) : Pullback (D := C) x.left y.left :=
  SignatureHypercoverSpanComposition.pair system (anchor x) y

private def alongJoint {x x' : Cocycle W S X} {y y' : Cocycle W S Y}
    (f : Cocycle.Refinement W x x') (g : Cocycle.Refinement W y y') :=
  SignatureHypercoverSpanComposition.refine system (anchorMove f) g

private theorem through {A B D E : C.Obj} (a : C.Hom A B) {b : C.Hom B D} {c : C.Hom D E}
    {s : C.Hom B E} (same : b ≫ c = s) : (a ≫ b) ≫ c = a ≫ s :=
  (C.assoc _ _ _).trans (congrArg (a ≫ ·) same)

private theorem fromPrefix {A B D E : C.Obj} {a : C.Hom A B} {b : C.Hom B D} (c : C.Hom D E)
    {s : C.Hom A D} (same : a ≫ b = s) : a ≫ b ≫ c = s ≫ c :=
  (C.assoc _ _ _).symm.trans (congrArg (· ≫ c) same)

private def merged (x : Cocycle W S X) (y : Cocycle W S Y) : Cocycle W S P.apex :=
  let meet := SignatureHypercoverSpanComposition.compose system (anchor x) y
  let p := joint system x y
  ⟨p.apex, meet.left, P.lift (p.left ≫ x.right) (p.right ≫ y.right) (terminal _ _), meet.cover⟩

private theorem merged_left (x : Cocycle W S X) (y : Cocycle W S Y) :
    (merged system P terminal x y).right ≫ P.left = (joint system x y).left ≫ x.right :=
  P.lift_left _ _ _

private theorem merged_right (x : Cocycle W S X) (y : Cocycle W S Y) :
    (merged system P terminal x y).right ≫ P.right = (joint system x y).right ≫ y.right :=
  P.lift_right _ _ _

private def mergedMove {x x' : Cocycle W S X} {y y' : Cocycle W S Y}
    (f : Cocycle.Refinement W x x') (g : Cocycle.Refinement W y y') :
    Cocycle.Refinement W (merged system P terminal x y) (merged system P terminal x' y') := by
  let changed := alongJoint system f g
  refine ⟨changed.value, changed.left, ?_⟩
  apply detect P
  · exact (through changed.value (merged_left system P terminal x' y')).trans
      ((fromPrefix x'.right (SignatureHypercoverSpanComposition.refine_left system (anchorMove f) g)).trans
        ((through (joint system x y).left f.right).trans (merged_left system P terminal x y).symm))
  · exact (through changed.value (merged_right system P terminal x' y')).trans
      ((fromPrefix y'.right (SignatureHypercoverSpanComposition.refine_right system (anchorMove f) g)).trans
        ((through (joint system x y).right g.right).trans (merged_right system P terminal x y).symm))

/-- Merge two actual roofs by the original common marked apex,
    then name both whole right legs by the specified product limit. -/
private def merge : Functor (RoofPairs (W := W) (X := X) (Y := Y) (S := S)) (ProductRoofs (W := W) P) where
  obj x := merged system P terminal x.1 x.2
  map f := mergedMove system P terminal f.1 f.2
  map_id x := by
    apply Cocycle.Refinement.ext (D := C) W
    have values := congrArg Cocycle.Refinement.value (SignatureHypercoverSpanComposition.refine_id system (anchor x.1) x.2)
    exact values
  map_comp a b := by
    apply Cocycle.Refinement.ext (D := C) W
    have values := congrArg Cocycle.Refinement.value (SignatureHypercoverSpanComposition.refine_compose system
      (anchorMove a.1) a.2 (anchorMove b.1) b.2)
    exact values

private def toSplit : Transformation ((merge system P terminal).comp (split P)) (Nerve.identity (RoofPairs (W := W) (X := X) (Y := Y) (S := S))) where
  component x :=
    ⟨⟨(joint system x.1 x.2).left, rfl, (merged_left system P terminal x.1 x.2).symm⟩,
     ⟨(joint system x.1 x.2).right, (joint system x.1 x.2).square.symm, (merged_right system P terminal x.1 x.2).symm⟩⟩
  natural f := Prod.ext
    (Cocycle.Refinement.ext W (SignatureHypercoverSpanComposition.refine_left system (anchorMove f.1) f.2))
    (Cocycle.Refinement.ext W (SignatureHypercoverSpanComposition.refine_right system (anchorMove f.1) f.2))

private def duplicate (roof : Cocycle W S P.apex) :
    C.Hom roof.apex (joint system ((split P).obj roof).1 ((split P).obj roof).2).apex :=
  (joint system ((split P).obj roof).1 ((split P).obj roof).2).lift (C.id _) (C.id _) rfl

private theorem duplicate_left (roof : Cocycle W S P.apex) :
    duplicate system P roof ≫ (joint system ((split P).obj roof).1 ((split P).obj roof).2).left = C.id _ :=
  (joint system ((split P).obj roof).1 ((split P).obj roof).2).lift_left _ _ _

private theorem duplicate_right (roof : Cocycle W S P.apex) :
    duplicate system P roof ≫ (joint system ((split P).obj roof).1 ((split P).obj roof).2).right = C.id _ :=
  (joint system ((split P).obj roof).1 ((split P).obj roof).2).lift_right _ _ _

private def fromOriginal : Transformation (Nerve.identity (ProductRoofs (W := W) P)) ((split P).comp (merge system P terminal)) where
  component roof := by
    let splitRoof := (split P).obj roof
    let p := joint system splitRoof.1 splitRoof.2
    refine ⟨duplicate system P roof,
      (fromPrefix roof.left (duplicate_left system P roof)).trans (C.id_then _), ?_⟩
    apply detect P
    · exact (through (duplicate system P roof) (merged_left system P terminal splitRoof.1 splitRoof.2)).trans
        ((fromPrefix (roof.right ≫ P.left) (duplicate_left system P roof)).trans (C.id_then _))
    · exact (through (duplicate system P roof) (merged_right system P terminal splitRoof.1 splitRoof.2)).trans
        ((fromPrefix (roof.right ≫ P.right) (duplicate_right system P roof)).trans (C.id_then _))
  natural {first next} f := by
    apply Cocycle.Refinement.ext W
    let x := (split P).obj first
    let y := (split P).obj next
    let m := (split P).map f
    let old := duplicate system P first
    let new := duplicate system P next
    apply detect (joint system y.1 y.2)
    · exact ((through f.value (duplicate_left system P next)).trans (C.then_id _)).trans
        (((through old (SignatureHypercoverSpanComposition.refine_left system (anchorMove m.1) m.2)).trans
          ((fromPrefix f.value (duplicate_left system P first)).trans (C.id_then _))).symm)
    · exact ((through f.value (duplicate_right system P next)).trans (C.then_id _)).trans
        (((through old (SignatureHypercoverSpanComposition.refine_right system (anchorMove m.1) m.2)).trans
          ((fromPrefix f.value (duplicate_right system P first)).trans (C.id_then _))).symm)

variable {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)

/-- Send the original roof to its two actual postcomposed projections.
    This comparison uses the literal simplicial product of nerves. -/
def compare : Simplicial.Map (Simplicial.nerve (ProductRoofs (W := W) P))
    (product (Simplicial.nerve (Cocycle.category W S X)) (Simplicial.nerve (Cocycle.category W S Y))) :=
  (Simplicial.nerveMap (split P)).thenMap (nerveProduct _ _)

theorem compare_reads : compare (W := W) P = pair (Simplicial.nerveMap (post W S P.left)) (Simplicial.nerveMap (post W S P.right)) := rfl

/-- The two independent original roof chains and the common apex
    replacement are inverse up to genuine all-degree homotopies. -/
def realizedInverse : Inverse (eval.functor.map (compare (W := W) P)) := by
  let r := eval.nerveFunctor
  let s := split (W := W) P
  let m := merge system P terminal
  have old : Inverse (r.map s) :=
    ⟨r.map m,
      (r.map_comp s m).symm.trans
        ((eval.homotopy (Simplicial.nerveHomotopy (Nerve.transformationHomotopy (fromOriginal system P terminal)))).symm.trans (r.map_id _)),
      (r.map_comp m s).symm.trans
        ((eval.homotopy (Simplicial.nerveHomotopy (Nerve.transformationHomotopy (toSplit system P terminal)))).trans (r.map_id _))⟩
  let exactChart := nerveProductInverse (Cocycle.category W S X) (Cocycle.category W S Y)
  exact eval.composed old (eval.strictInverse _ exactChart.inv exactChart.forward_inv exactChart.inv_forward)

end SyntacticCwF.Hammock.RoofProducts
