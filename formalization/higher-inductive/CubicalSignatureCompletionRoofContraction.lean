import CubicalSignatureRoofPostLocalization
import CubicalSignatureHypercoverSpanComposition

namespace NatCubical.Glue.Sections.SignatureCompletionRoofContraction

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle HypercoverSystem)
open RoofLocalization (Functor Transformation Inverse)
open RoofNerves
open GuardedCarrierReflection.Localization (includeMaps)
open GuardedHomotopyZigzags (SimplicialZigzag)
open SignatureMarkedRoofTargetChange (post)
open SignatureCocycleNerveInitiality (Contraction constant)
open SignatureRoofPostLocalization (ofInverse)

universe u v

noncomputable section

variable {C : SortCategory.{u,v}} (W : ∀ {Y Z : C.Obj}, C.Hom Y Z → Prop) (covers : HypercoverSystem W)
  (replace : Functor C C) {start : C.Obj}
  (preserves : ∀ {Y : C.Obj} (move : C.Hom Y start), W move → W (replace.map move))
  (unit : Transformation (Nerve.identity C) replace)
  (cone : Transformation (constant C C start) replace)
  (atStart : cone.component start = unit.component start)

private abbrev Roofs (Y : C.Obj) := Cocycle.category W start Y

private abbrev choice {Y : C.Obj} (roof : Cocycle W start Y) :=
  covers.baseChange (unit.component start) (replace.map roof.left) (preserves roof.left roof.cover)

private abbrev square {Y : C.Obj} (roof : Cocycle W start Y) :=
  (choice W covers replace preserves unit roof).val

private def replaced {Y : C.Obj} (roof : Cocycle W start Y) : Cocycle W start (replace.obj Y) :=
  let pull := square W covers replace preserves unit roof
  ⟨pull.apex, pull.left, C.thenDo pull.right (replace.map roof.right), (choice W covers replace preserves unit roof).property⟩

private theorem map_triangle {A B D : C.Obj} (first : C.Hom A B) (next : C.Hom B D) (whole : C.Hom A D)
    (same : C.thenDo first next = whole) : C.thenDo (replace.map first) (replace.map next) = replace.map whole :=
  (replace.map_comp first next).symm.trans (congrArg replace.map same)

private def replacedMap {Y : C.Obj} {a b : Cocycle W start Y} (move : Cocycle.Refinement W a b) :
    Cocycle.Refinement W (replaced W covers replace preserves unit a) (replaced W covers replace preserves unit b) := by
  let first := square W covers replace preserves unit a
  let next := square W covers replace preserves unit b
  let changed := C.thenDo first.right (replace.map move.value)
  have fits : C.thenDo first.left (unit.component start) = C.thenDo changed (replace.map b.left) :=
    first.square.trans (((C.assoc _ _ _).trans
      (congrArg (C.thenDo first.right) (map_triangle replace move.value b.left a.left move.left))).symm)
  let value := next.lift first.left changed fits
  exact ⟨value, next.lift_left _ _ fits,
    (C.assoc _ _ _).symm.trans ((congrArg (fun map => C.thenDo map (replace.map b.right)) (next.lift_right _ _ fits)).trans
      ((C.assoc _ _ _).trans (congrArg (C.thenDo first.right) (map_triangle replace move.value b.right a.right move.right))))⟩

private theorem replaced_left {Y : C.Obj} {a b : Cocycle W start Y} (move : Cocycle.Refinement W a b) :
    C.thenDo (replacedMap W covers replace preserves unit move).value (square W covers replace preserves unit b).left =
      (square W covers replace preserves unit a).left := (replacedMap W covers replace preserves unit move).left

private theorem replaced_right {Y : C.Obj} {a b : Cocycle W start Y} (move : Cocycle.Refinement W a b) :
    C.thenDo (replacedMap W covers replace preserves unit move).value (square W covers replace preserves unit b).right =
      C.thenDo (square W covers replace preserves unit a).right (replace.map move.value) :=
  (square W covers replace preserves unit b).lift_right _ _ _

private theorem square_ext {Y Z : C.Obj} (roof : Cocycle W start Y)
    {first next : C.Hom Z (square W covers replace preserves unit roof).apex}
    (left : C.thenDo first (square W covers replace preserves unit roof).left =
      C.thenDo next (square W covers replace preserves unit roof).left)
    (right : C.thenDo first (square W covers replace preserves unit roof).right =
      C.thenDo next (square W covers replace preserves unit roof).right) : first = next := by
  let p := square W covers replace preserves unit roof
  have agrees : C.thenDo (C.thenDo first p.left) (unit.component start) =
      C.thenDo (C.thenDo first p.right) (replace.map roof.left) :=
    (C.assoc _ _ _).trans ((congrArg (C.thenDo first) p.square).trans (C.assoc _ _ _).symm)
  exact (p.unique _ _ agrees first rfl rfl).trans (p.unique _ _ agrees next left.symm right.symm).symm

/-- Replace the apex and pull its marked left leg back over the
    original source using the natural unit. -/
def roofReplacement (target : C.Obj) : Functor (Roofs W (start := start) target)
    (Roofs W (start := start) (replace.obj target)) where
  obj := replaced W covers replace preserves unit
  map move := replacedMap W covers replace preserves unit move
  map_id roof := by
    apply Cocycle.Refinement.ext W
    apply square_ext W covers replace preserves unit roof
    · exact (replaced_left W covers replace preserves unit _).trans (C.id_then _).symm
    · exact (replaced_right W covers replace preserves unit _).trans
        ((congrArg (C.thenDo (square W covers replace preserves unit roof).right) (replace.map_id _)).trans
          ((C.then_id _).trans (C.id_then _).symm))
  map_comp {a b c} first next := by
    apply Cocycle.Refinement.ext W
    apply square_ext W covers replace preserves unit c
    · exact (replaced_left W covers replace preserves unit _).trans ((C.assoc _ _ _).trans
        ((congrArg (C.thenDo _) (replaced_left W covers replace preserves unit next)).trans
          (replaced_left W covers replace preserves unit first))).symm
    · exact (replaced_right W covers replace preserves unit _).trans
        ((congrArg (C.thenDo _) (replace.map_comp first.value next.value)).trans
          ((C.assoc _ _ _).symm.trans
            ((congrArg (fun f => C.thenDo f (replace.map next.value)) (replaced_right W covers replace preserves unit first).symm).trans
              ((C.assoc _ _ _).trans ((congrArg (C.thenDo _) (replaced_right W covers replace preserves unit next).symm).trans
                (C.assoc _ _ _).symm)))))

variable (target : C.Obj)

private def liftUnit (roof : Cocycle W start target) :
    Cocycle.Refinement W ((post W start (unit.component target)).obj roof) (replaced W covers replace preserves unit roof) := by
  let p := square W covers replace preserves unit roof
  let value := p.lift roof.left (unit.component roof.apex) (unit.natural roof.left)
  exact ⟨value, p.lift_left _ _ _, (C.assoc _ _ _).symm.trans
    ((congrArg (fun f => C.thenDo f (replace.map roof.right)) (p.lift_right _ _ _)).trans
      (unit.natural roof.right).symm)⟩

private theorem liftUnit_right (roof : Cocycle W start target) :
    C.thenDo (liftUnit W covers replace preserves unit target roof).value
      (square W covers replace preserves unit roof).right = unit.component roof.apex :=
  (square W covers replace preserves unit roof).lift_right _ _ _

private def fromOriginal :
    Transformation (post W start (unit.component target)) (roofReplacement W covers replace preserves unit target) where
  component := liftUnit W covers replace preserves unit target
  natural {a b} move := by
    apply Cocycle.Refinement.ext W
    apply square_ext W covers replace preserves unit b
    · exact ((C.assoc _ _ _).trans ((congrArg (C.thenDo _) (liftUnit W covers replace preserves unit target b).left).trans move.left)).trans
        ((C.assoc _ _ _).trans ((congrArg (C.thenDo _) (replaced_left W covers replace preserves unit move)).trans
          (liftUnit W covers replace preserves unit target a).left)).symm
    · exact ((C.assoc _ _ _).trans ((congrArg (C.thenDo _) (liftUnit_right W covers replace preserves unit target b)).trans
          (unit.natural move.value))).trans
        ((C.assoc _ _ _).trans ((congrArg (C.thenDo _) (replaced_right W covers replace preserves unit move)).trans
          ((C.assoc _ _ _).symm.trans (congrArg (fun f => C.thenDo f (replace.map move.value))
            (liftUnit_right W covers replace preserves unit target a))))).symm

private abbrev graph : Cocycle W start (replace.obj target) :=
  SignatureHypercoverSpanComposition.graph covers (cone.component target)

private def liftGraph (roof : Cocycle W start target) :
    Cocycle.Refinement W (graph W covers replace cone target) (replaced W covers replace preserves unit roof) := by
  let p := square W covers replace preserves unit roof
  have fits : C.thenDo (C.id start) (unit.component start) = C.thenDo (cone.component roof.apex) (replace.map roof.left) :=
    (congrArg (C.thenDo (C.id start)) atStart.symm).trans (cone.natural roof.left)
  exact ⟨p.lift (C.id start) (cone.component roof.apex) fits, p.lift_left _ _ _,
    ((C.assoc _ _ _).symm.trans ((congrArg (fun f => C.thenDo f (replace.map roof.right))
      (p.lift_right _ _ _)).trans (cone.natural roof.right).symm)).trans (C.id_then _)⟩

private theorem liftGraph_right (roof : Cocycle W start target) :
    C.thenDo (liftGraph W covers replace preserves unit cone atStart target roof).value
      (square W covers replace preserves unit roof).right = cone.component roof.apex :=
  (square W covers replace preserves unit roof).lift_right _ _ _

private def fromGraph : Transformation
    (constant (Roofs W (start := start) target) (Roofs W (start := start) (replace.obj target)) (graph W covers replace cone target))
    (roofReplacement W covers replace preserves unit target) where
  component := liftGraph W covers replace preserves unit cone atStart target
  natural {a b} move := by
    apply Cocycle.Refinement.ext W
    change C.thenDo (C.id start) (liftGraph W covers replace preserves unit cone atStart target b).value =
      C.thenDo (liftGraph W covers replace preserves unit cone atStart target a).value
        (replacedMap W covers replace preserves unit move).value
    refine (C.id_then _).trans ?_
    apply square_ext W covers replace preserves unit b
    · exact (liftGraph W covers replace preserves unit cone atStart target b).left.trans
        ((C.assoc _ _ _).trans ((congrArg (C.thenDo _) (replaced_left W covers replace preserves unit move)).trans
          (liftGraph W covers replace preserves unit cone atStart target a).left)).symm
    · exact (liftGraph_right W covers replace preserves unit cone atStart target b).trans
        ((C.assoc _ _ _).trans ((congrArg (C.thenDo _) (replaced_right W covers replace preserves unit move)).trans
          ((C.assoc _ _ _).symm.trans ((congrArg (fun f => C.thenDo f (replace.map move.value))
            (liftGraph_right W covers replace preserves unit cone atStart target a)).trans
              ((cone.natural move.value).symm.trans (C.id_then _)))))).symm

include preserves atStart in
/-- The postcomposed cocycle nerve has a coherent comparison to the
    constant graph using the natural replacement and its chosen pullback. -/
theorem comparison :
    SimplicialZigzag (post W start (unit.component target))
      (constant (Roofs W (start := start) target) (Roofs W (start := start) (replace.obj target))
        (graph W covers replace cone target)) :=
  .trans (.step (Nerve.transformationHomotopy (fromOriginal W covers replace preserves unit target)))
    (.reverse (.step (Nerve.transformationHomotopy (fromGraph W covers replace preserves unit cone atStart target))))

/-- The completed cone yields higher initiality at this target when
    completion preserves marked left legs into the source and its target unit is invertible.
    Invertibility is used on whole roof nerves through postcomposition. -/
def contract (inverse : Inverse ((includeMaps W).map (unit.component target))) :
    Contraction (Roofs W (start := start) target) := by
  let change := ofInverse W start covers (unit.component target) inverse
  let point := graph W covers replace cone target
  have constantMap : ((constant (Roofs W (start := start) target) (Roofs W (start := start) (replace.obj target))
      point).comp change.back) = constant _ _ (change.back.obj point) := by
    apply Functor.ext (first := ((constant (Roofs W (start := start) target)
      (Roofs W (start := start) (replace.obj target)) point).comp change.back))
      (next := constant (Roofs W (start := start) target) (Roofs W (start := start) target) (change.back.obj point)) rfl
    apply heq_of_eq
    funext _ _ _
    exact change.back.map_id point
  exact ⟨change.back.obj point, .trans (.reverse change.before)
    (constantMap ▸ (comparison W covers replace preserves unit cone atStart target).whiskerAfter change.back)⟩

end
end NatCubical.Glue.Sections.SignatureCompletionRoofContraction
