import CubicalSignatureMarkedRoofTargetChange
import CubicalSignatureRoofPostLocalization
import CubicalSignatureSimplicialFibrantReduction
import SyntacticCwFHammockWords

namespace NatCubical.Glue.Sections.SignatureRoofPostSelectedPullbacks

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open OperationalHypercovers (Cocycle Pullback)
open RoofNerves
open SignatureMarkedRoofTargetChange (post)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SyntacticCwF.Hammock (Marking)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (W : Marking C) (source : C.Obj) {A B : C.Obj} (arrow : C.Hom A B)

local infixr:70 " ≫ " => C.thenDo

/-- Only the pullbacks of this arrow against right legs of the given
    roofs are needed. The other leg and all refinements remain free. -/
abbrev Choices := ∀ roof : Cocycle (D := C) W.weak source B,
  {p : Pullback roof.right arrow // W.weak p.left}

variable (choose : Choices W source arrow)

private abbrev inRoofs := Cocycle.category W.weak source A
private abbrev outRoofs := Cocycle.category W.weak source B
private abbrev push := post W.weak source arrow

private def pullRoof (r : (outRoofs W source (B := B)).Obj) : (inRoofs W source (A := A)).Obj :=
  ⟨(choose r).1.apex, (choose r).1.left ≫ r.left, (choose r).1.right, W.compose (choose r).2 r.cover⟩

private def projection (r : (outRoofs W source (B := B)).Obj) :
    (outRoofs W source (B := B)).Hom ((push W source arrow).obj (pullRoof W source arrow choose r)) r :=
  ⟨(choose r).1.left, rfl, (choose r).1.square⟩

private def lower {d : (inRoofs W source (A := A)).Obj} {r : (outRoofs W source (B := B)).Obj}
    (m : (inRoofs W source (A := A)).Hom d (pullRoof W source arrow choose r)) :
    (outRoofs W source (B := B)).Hom ((push W source arrow).obj d) r :=
  (outRoofs W source).thenDo ((push W source arrow).map m) (projection W source arrow choose r)

private def lift {d : (inRoofs W source (A := A)).Obj} {r : (outRoofs W source (B := B)).Obj}
    (m : (outRoofs W source (B := B)).Hom ((push W source arrow).obj d) r) :
    (inRoofs W source (A := A)).Hom d (pullRoof W source arrow choose r) :=
  let p := (choose r).1
  ⟨p.lift m.value d.right m.right,
    (C.assoc _ _ _).symm.trans ((congrArg (· ≫ r.left) (p.lift_left _ _ _)).trans m.left), p.lift_right _ _ _⟩

private theorem lift_reads {d : (inRoofs W source (A := A)).Obj} {r : (outRoofs W source (B := B)).Obj}
    (m : (outRoofs W source (B := B)).Hom ((push W source arrow).obj d) r) :
    lower W source arrow choose (lift W source arrow choose m) = m :=
  Cocycle.Refinement.ext W.weak ((choose r).1.lift_left _ _ _)

private theorem lower_injective {d : (inRoofs W source (A := A)).Obj} {r : (outRoofs W source (B := B)).Obj}
    {f g : (inRoofs W source (A := A)).Hom d (pullRoof W source arrow choose r)}
    (same : lower W source arrow choose f = lower W source arrow choose g) : f = g :=
  Cocycle.Refinement.ext W.weak (((choose r).1.unique _ _ (lower W source arrow choose g).right f.value
    (congrArg Cocycle.Refinement.value same) f.right).trans
      ((choose r).1.unique _ _ (lower W source arrow choose g).right g.value rfl g.right).symm)

private def pullArrow {r s : (outRoofs W source (B := B)).Obj} (m : (outRoofs W source (B := B)).Hom r s) :=
  lift W source arrow choose ((outRoofs W source).thenDo (projection W source arrow choose r) m)

private theorem pull_reads {r s : (outRoofs W source (B := B)).Obj} (m : (outRoofs W source (B := B)).Hom r s) :
    lower W source arrow choose (pullArrow W source arrow choose m) =
      (outRoofs W source).thenDo (projection W source arrow choose r) m :=
  lift_reads W source arrow choose _

private theorem lower_pre {d e : (inRoofs W source (A := A)).Obj} {r : (outRoofs W source (B := B)).Obj}
    (f : (inRoofs W source).Hom d e) (g : (inRoofs W source).Hom e (pullRoof W source arrow choose r)) :
    lower W source arrow choose ((inRoofs W source).thenDo f g) =
      (outRoofs W source).thenDo ((push W source arrow).map f) (lower W source arrow choose g) :=
  Cocycle.Refinement.ext W.weak (C.assoc _ _ _)

private def pull : Functor (outRoofs W source (B := B)) (inRoofs W source (A := A)) where
  obj := pullRoof W source arrow choose
  map := pullArrow W source arrow choose
  map_id r := by
    apply lower_injective W source arrow choose
    rw [pull_reads, (outRoofs W source).then_id]
    exact Cocycle.Refinement.ext W.weak (C.id_then _).symm
  map_comp f g := by
    apply lower_injective W source arrow choose
    rw [pull_reads, lower_pre, pull_reads, ← (outRoofs W source).assoc, ← pull_reads, lower]
    exact (outRoofs W source).assoc _ _ _

private def graph (d : (inRoofs W source (A := A)).Obj) :=
  lift W source arrow choose ((outRoofs W source).id ((push W source arrow).obj d))

private def unit : Transformation (Nerve.identity (inRoofs W source (A := A)))
    ((push W source arrow).comp (pull W source arrow choose)) where
  component := graph W source arrow choose
  natural f := by
    apply lower_injective W source arrow choose
    change lower W source arrow choose ((inRoofs W source).thenDo f (graph W source arrow choose _)) =
      lower W source arrow choose ((inRoofs W source).thenDo (graph W source arrow choose _) (pullArrow W source arrow choose _))
    rw [lower_pre, lower_pre, graph, graph, lift_reads, pull_reads, (outRoofs W source).then_id,
      ← (outRoofs W source).assoc, ← lower, lift_reads, (outRoofs W source).id_then]

private def counit : Transformation ((pull W source arrow choose).comp (push W source arrow))
    (Nerve.identity (outRoofs W source (B := B))) := ⟨projection W source arrow choose, pull_reads W source arrow choose⟩

/-- The two exact natural transformations invert postcomposition at
    the given target arrow, without a global hypercover condition. -/
def realizedInverse : Inverse (nativeRealization.nerveFunctor.map (post W.weak source arrow)) :=
  let R := nativeRealization.nerveFunctor
  let d := pull W source arrow choose
  let f := push W source arrow
  ⟨R.map d, (R.map_comp f d).symm.trans
    ((nativeRealization.nerveZigzag (.step (Nerve.transformationHomotopy (unit W source arrow choose)))).symm.trans (R.map_id _)),
    (R.map_comp d f).symm.trans
      ((nativeRealization.nerveZigzag (.step (Nerve.transformationHomotopy (counit W source arrow choose)))).trans (R.map_id _))⟩

private abbrev K := SignatureSimplicialKanHomotopyCategory.category

/-- Realize the complete fixed-source roof action through its actual
    nerve and before changing any target arrow. -/
def realizedActions : Functor (SignatureRoofPostLocalization.actions W.weak source) K where
  obj target := nativeRealization.nerveFunctor.obj (Cocycle.category W.weak source target)
  map := fun f => Quotient.liftOn f nativeRealization.nerveFunctor.map
    (fun _ _ same => nativeRealization.nerveZigzag same)
  map_id _ := nativeRealization.nerveFunctor.map_id _
  map_comp f g := Quotient.inductionOn f (fun a => Quotient.inductionOn g (fun b =>
    nativeRealization.nerveFunctor.map_comp a b))

abbrev postFunctor := (SignatureRoofPostLocalization.strict W.weak source).comp (realizedActions W source)

/-- A strict split into two arrows whose roof actions are inverted
    suffices to invert the original postcomposition. -/
def realizedFactorInverse {A B T : C.Obj} (f : C.Hom A B)
    (graph : C.Hom A T) (left : C.Hom T A) (right : C.Hom T B)
    (retracts : graph ≫ left = C.id A) (reads : graph ≫ right = f)
    (leftInv : Inverse (nativeRealization.nerveFunctor.map (post W.weak source left)))
    (rightInv : Inverse (nativeRealization.nerveFunctor.map (post W.weak source right))) :
    Inverse (nativeRealization.nerveFunctor.map (post W.weak source f)) := by
  let R := postFunctor W source
  have restored : K.thenDo (R.map graph) (R.map left) = K.id _ :=
    (R.map_comp graph left).symm.trans ((congrArg R.map retracts).trans (R.map_id A))
  have other : K.thenDo (R.map left) (R.map graph) = K.id _ := by
    apply Inverse.cancel_right leftInv
    exact (K.assoc _ _ _).trans ((congrArg (K.thenDo (R.map left)) restored).trans
      ((K.then_id _).trans (K.id_then _).symm))
  let selected : Inverse (R.map graph) := ⟨R.map left, restored, other⟩
  exact ((R.map_comp graph right).symm.trans (congrArg R.map reads)) ▸
    GuardedCarrierReflection.composeInverse selected rightInv

/-- Compose target changes at the original strict arrows. -/
def realizedCompositeInverse {A B D : C.Obj} (first : C.Hom A B) (next : C.Hom B D)
    (i : Inverse (nativeRealization.nerveFunctor.map (post W.weak source first)))
    (j : Inverse (nativeRealization.nerveFunctor.map (post W.weak source next))) :
    Inverse (nativeRealization.nerveFunctor.map (post W.weak source (first ≫ next))) :=
  (postFunctor W source).map_comp first next ▸ GuardedCarrierReflection.composeInverse i j

end
end NatCubical.Glue.Sections.SignatureRoofPostSelectedPullbacks
