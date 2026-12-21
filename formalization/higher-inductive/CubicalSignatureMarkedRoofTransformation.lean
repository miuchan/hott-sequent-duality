import CubicalSignatureGraphRoofPostcomparison
import CubicalSignatureMarkedRoofSourceChange
import CubicalSignatureSimplicialRealization
import CubicalSignatureLocalizationTransformations

namespace NatCubical.Glue.Sections.SignatureMarkedRoofTransformation

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle HypercoverSystem Pullback)
open RoofLocalization (Functor Inverse Transformation)
open GuardedCarrierReflection (composeInverse)

open RoofNerves
open SignatureGraphRoofPostcomparison (render)
open SignatureMarkedRoofTargetChange (post)
open SignatureSimplicialRealization (Simplicial Realization)

universe u v w x a b

noncomputable section

section Roofs

variable {D : SortCategory.{u,v}} {C : SortCategory.{w,x}}
  (old : ∀ {X Y : D.Obj}, D.Hom X Y → Prop) (marked : ∀ {X Y : C.Obj}, C.Hom X Y → Prop)
  (system : HypercoverSystem (D := C) marked) {F G : Functor D C}
  (firstMarked : ∀ {X Y} (f : D.Hom X Y), old f → marked (F.map f))
  (nextMarked : ∀ {X Y} (f : D.Hom X Y), old f → marked (G.map f))
  (change : Transformation F G) (X Y : D.Obj)

local infixr:70 " ≫ " => C.thenDo

/-- Render along the first functor and postcompose by the original right component. -/
def viaTarget : Functor (Cocycle.category old X Y) (Cocycle.category marked (F.obj X) (G.obj Y)) :=
  (render F old marked firstMarked X Y).comp (post marked (F.obj X) (change.component Y))

/-- Render along the second functor and use the chosen pullback of the
    original marked left leg along the left component. -/
def viaSource : Functor (Cocycle.category old X Y) (Cocycle.category marked (F.obj X) (G.obj Y)) :=
  (render G old marked nextMarked X Y).comp
    (SignatureMarkedRoofSourceChange.pull marked system (change.component X) (G.obj Y))

/-- The comparison uses the actual chosen pullback of the second image roof. -/
abbrev chosen (roof : Cocycle old X Y) :=
  (SignatureMarkedRoofSourceChange.square marked system (change.component X)
    ((render G old marked nextMarked X Y).obj roof)).val

/-- The original naturality square induces its exact pairing into the
    chosen marked pullback, with no change to either roof leg. -/
def comparisonValue (roof : Cocycle old X Y) : C.Hom (F.obj roof.apex) (chosen old marked system nextMarked change X Y roof).apex :=
  (chosen old marked system nextMarked change X Y roof).lift (F.map roof.left) (change.component roof.apex)
    (change.natural roof.left)

theorem comparison_left (roof : Cocycle old X Y) :
    comparisonValue old marked system nextMarked change X Y roof ≫ (chosen old marked system nextMarked change X Y roof).left =
      F.map roof.left :=
  (chosen old marked system nextMarked change X Y roof).lift_left _ _ _

theorem comparison_right (roof : Cocycle old X Y) :
    comparisonValue old marked system nextMarked change X Y roof ≫ (chosen old marked system nextMarked change X Y roof).right =
      change.component roof.apex :=
  (chosen old marked system nextMarked change X Y roof).lift_right _ _ _

private def comparisonComponent (roof : Cocycle old X Y) : Cocycle.Refinement marked
    ((viaTarget old marked firstMarked change X Y).obj roof) ((viaSource old marked system nextMarked change X Y).obj roof) where
  value := comparisonValue old marked system nextMarked change X Y roof
  left := comparison_left old marked system nextMarked change X Y roof
  right := (C.assoc _ _ _).symm.trans
    ((congrArg (fun map => map ≫ G.map roof.right) (comparison_right old marked system nextMarked change X Y roof)).trans
      (change.natural roof.right).symm)

private theorem pullbackExt {A B T R : C.Obj} {a : C.Hom A T} {b : C.Hom B T} (pullback : Pullback a b)
    {first next : C.Hom R pullback.apex} (left : first ≫ pullback.left = next ≫ pullback.left)
    (right : first ≫ pullback.right = next ≫ pullback.right) : first = next := by
  have across := (C.assoc first pullback.left a).trans
    ((congrArg (C.thenDo first) pullback.square).trans (C.assoc first pullback.right b).symm)
  exact (pullback.unique _ _ across first rfl rfl).trans (pullback.unique _ _ across next left.symm right.symm).symm

private theorem pullMove_right {first next : Cocycle old X Y} (move : Cocycle.Refinement old first next) :
    ((viaSource old marked system nextMarked change X Y).map move).value ≫
        (chosen old marked system nextMarked change X Y next).right =
      (chosen old marked system nextMarked change X Y first).right ≫ G.map move.value :=
  (chosen old marked system nextMarked change X Y next).lift_right _ _ _

/-- The actual pairings are a natural transformation on the entire roof
    categories, including all original refinement arrows. -/
def comparison : Transformation (viaTarget old marked firstMarked change X Y)
    (viaSource old marked system nextMarked change X Y) where
  component := comparisonComponent old marked system firstMarked nextMarked change X Y
  natural {first next} move := by
    let nextPull := chosen old marked system nextMarked change X Y next
    let sourceMove := (viaSource old marked system nextMarked change X Y).map move
    let left := comparisonValue old marked system nextMarked change X Y first
    let right := comparisonValue old marked system nextMarked change X Y next
    apply Cocycle.Refinement.ext marked
    apply pullbackExt nextPull
    · calc
        (F.map move.value ≫ right) ≫ nextPull.left = F.map first.left :=
          (C.assoc _ _ _).trans
            ((congrArg (C.thenDo (F.map move.value)) (comparison_left old marked system nextMarked change X Y next)).trans
              (((render F old marked firstMarked X Y).map move).left))
        _ = (left ≫ sourceMove.value) ≫ nextPull.left :=
          ((C.assoc _ _ _).trans ((congrArg (C.thenDo left) sourceMove.left).trans
            (comparison_left old marked system nextMarked change X Y first))).symm
    · have viaFirst : (F.map move.value ≫ right) ≫ nextPull.right = change.component first.apex ≫ G.map move.value :=
        (C.assoc _ _ _).trans
          ((congrArg (C.thenDo (F.map move.value)) (comparison_right old marked system nextMarked change X Y next)).trans
            (change.natural move.value))
      have viaNext : (left ≫ sourceMove.value) ≫ nextPull.right = change.component first.apex ≫ G.map move.value :=
        (C.assoc _ _ _).trans ((congrArg (C.thenDo left) (pullMove_right old marked system nextMarked change X Y move)).trans
          ((C.assoc _ _ _).symm.trans (congrArg (fun g => g ≫ G.map move.value)
            (comparison_right old marked system nextMarked change X Y first))))
      exact viaFirst.trans viaNext.symm

/-- The direct comparison after pushing the left endpoint, with the
    unchanged natural-transformation component at each original apex. -/
def pushedComparison (leftMarked : marked (change.component X)) : Transformation
    ((viaTarget old marked firstMarked change X Y).comp
      (SignatureMarkedRoofSourceChange.push marked system (change.component X) leftMarked (G.obj Y)))
    (render G old marked nextMarked X Y) where
  component roof := ⟨change.component roof.apex, (change.natural roof.left).symm, (change.natural roof.right).symm⟩
  natural move := Cocycle.Refinement.ext marked (change.natural move.value)

/-- All-degree nerve homotopy of the actual postcomposition and pullback. -/
def homotopy := Nerve.transformationHomotopy (comparison old marked system firstMarked nextMarked change X Y)

end Roofs

section Realized

variable {D C : SortCategory.{u,u}} {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)
  (old : ∀ {X Y : D.Obj}, D.Hom X Y → Prop) (marked : ∀ {X Y : C.Obj}, C.Hom X Y → Prop)
  (system : HypercoverSystem (D := C) marked) {F G : Functor D C}
  (firstMarked : ∀ {X Y} (f : D.Hom X Y), old f → marked (F.map f))
  (nextMarked : ∀ {X Y} (f : D.Hom X Y), old f → marked (G.map f))
  (change : Transformation F G) (X Y : D.Obj)

/-- After realization, the exact chosen endpoint changes give the same map. -/
theorem realized : eval.nerveFunctor.map (viaTarget old marked firstMarked change X Y) =
    eval.nerveFunctor.map (viaSource old marked system nextMarked change X Y) :=
  eval.homotopy (Simplicial.nerveHomotopy (homotopy old marked system firstMarked nextMarked change X Y))

/-- Express the same equality in terms of the original realized roof maps
    and endpoint-change arrows separately. -/
theorem realized_components : T.thenDo (eval.nerveFunctor.map (render F old marked firstMarked X Y))
      (eval.nerveFunctor.map (post marked (F.obj X) (change.component Y))) =
    T.thenDo (eval.nerveFunctor.map (render G old marked nextMarked X Y))
      (eval.nerveFunctor.map (SignatureMarkedRoofSourceChange.pull marked system (change.component X) (G.obj Y))) :=
  (eval.nerveFunctor.map_comp _ _).symm.trans
    ((realized eval old marked system firstMarked nextMarked change X Y).trans (eval.nerveFunctor.map_comp _ _))

variable {A B : C.Obj} (arrow : C.Hom A B) (covered : marked arrow) (anchor : C.Obj)

/-- Reindexing the source along a mark is inverted, using the actual
    push and pull, with the verified graph and projection comparisons. -/
def realizedSourcePullInverse :
    Inverse (eval.nerveFunctor.map (SignatureMarkedRoofSourceChange.pull marked system arrow anchor)) :=
  ⟨eval.nerveFunctor.map (SignatureMarkedRoofSourceChange.push marked system arrow covered anchor),
    (eval.nerveFunctor.map_comp _ _).symm.trans ((eval.homotopy (Simplicial.nerveHomotopy
      (Nerve.transformationHomotopy (SignatureMarkedRoofSourceChange.counit marked system arrow covered anchor)))).trans
      (eval.nerveFunctor.map_id _)),
    (eval.nerveFunctor.map_comp _ _).symm.trans ((eval.homotopy (Simplicial.nerveHomotopy
      (Nerve.transformationHomotopy (SignatureMarkedRoofSourceChange.unit marked system arrow covered anchor)))).symm.trans
      (eval.nerveFunctor.map_id _))⟩

/-- Postcomposing a roof by a mark is inverted, using the actual target
    pullback and both strict refinement comparisons. -/
def realizedTargetPostInverse : Inverse (eval.nerveFunctor.map (post marked anchor arrow)) :=
  ⟨eval.nerveFunctor.map (SignatureMarkedRoofTargetChange.pull marked system arrow covered anchor),
    (eval.nerveFunctor.map_comp _ _).symm.trans ((eval.homotopy (Simplicial.nerveHomotopy
      (SignatureMarkedRoofTargetChange.sourceHomotopy marked system arrow covered anchor))).symm.trans
      (eval.nerveFunctor.map_id _)),
    (eval.nerveFunctor.map_comp _ _).symm.trans ((eval.homotopy (Simplicial.nerveHomotopy
      (SignatureMarkedRoofTargetChange.targetHomotopy marked system arrow covered anchor))).trans
      (eval.nerveFunctor.map_id _))⟩


variable (leftMarked : marked (change.component X)) (rightMarked : marked (change.component Y))

/-- Transfer inversion from the second actual roof functor to the first
    along the two marked endpoint changes. -/
def firstInverseOfNext (inverted : Inverse (eval.nerveFunctor.map (render G old marked nextMarked X Y))) :
    Inverse (eval.nerveFunctor.map (render F old marked firstMarked X Y)) := by
  let sourceChange := realizedSourcePullInverse eval marked system (change.component X) leftMarked (G.obj Y)
  let targetChange := realizedTargetPostInverse eval marked system (change.component Y) rightMarked (F.obj X)
  let bottom := composeInverse inverted sourceChange
  have commute := (realized_components eval old marked system firstMarked nextMarked change X Y).trans (T.id_then _).symm
  exact GuardedCarrierReflection.InvertibleSquare.top commute ⟨T.id _, T.id_then _, T.id_then _⟩ targetChange bottom

/-- The same exact comparison transfers inversion from the first actual
    roof functor to the second. -/
def nextInverseOfFirst (inverted : Inverse (eval.nerveFunctor.map (render F old marked firstMarked X Y))) :
    Inverse (eval.nerveFunctor.map (render G old marked nextMarked X Y)) := by
  let sourceChange := realizedSourcePullInverse eval marked system (change.component X) leftMarked (G.obj Y)
  let targetChange := realizedTargetPostInverse eval marked system (change.component Y) rightMarked (F.obj X)
  let bottom := composeInverse inverted targetChange
  have commute := (realized_components eval old marked system firstMarked nextMarked change X Y).symm.trans (T.id_then _).symm
  exact GuardedCarrierReflection.InvertibleSquare.top commute ⟨T.id _, T.id_then _, T.id_then _⟩ sourceChange bottom

end Realized
end
end NatCubical.Glue.Sections.SignatureMarkedRoofTransformation
