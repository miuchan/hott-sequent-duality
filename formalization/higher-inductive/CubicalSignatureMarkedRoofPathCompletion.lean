import CubicalSignatureMarkedRoofTargetChange

namespace NatCubical.Glue.Sections.SignatureMarkedRoofPathCompletion

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle HypercoverSystem)
open RoofLocalization (Transformation)
open RoofNerves
open SignatureMarkedRoofTargetChange (pull pullback pull_left pull_right post)

universe u v

variable {C : SortCategory.{u,v}} (marked : ∀ {X Y}, C.Hom X Y → Prop)
  (covers : HypercoverSystem (D := C) marked) {target path : C.Obj}
  (lower upper : C.Hom path target) (covered : marked lower) (source : C.Obj)

/-- Replace each right leg by pulling back the same lower path
    evaluation and then evaluating at the upper end. This choice acts
    functorially on all strict roof refinements. -/
def complete := (pull marked covers lower covered source).comp (post marked source upper)

variable (reflexivity : C.Hom target path)
  (lower_refl : C.thenDo reflexivity lower = C.id target)
  (upper_refl : C.thenDo reflexivity upper = C.id target)

include lower_refl in
private theorem square (roof : Cocycle marked source target) : C.thenDo (C.id roof.apex) roof.right =
    C.thenDo (C.thenDo roof.right reflexivity) lower :=
  (C.id_then _).trans (((C.assoc _ _ _).trans
    ((congrArg (C.thenDo roof.right) lower_refl).trans (C.then_id _))).symm)

omit upper upper_refl in
private def graphValue (roof : Cocycle marked source target) :=
  (pullback marked covers lower covered roof).lift (C.id roof.apex) (C.thenDo roof.right reflexivity)
    (square marked lower source reflexivity lower_refl roof)

omit upper upper_refl in
theorem graph_left (roof : Cocycle marked source target) :
    C.thenDo (graphValue marked covers lower covered source reflexivity lower_refl roof)
      (pullback marked covers lower covered roof).left = C.id roof.apex :=
  (pullback marked covers lower covered roof).lift_left _ _ _

omit upper upper_refl in
theorem graph_right (roof : Cocycle marked source target) :
    C.thenDo (graphValue marked covers lower covered source reflexivity lower_refl roof)
      (pullback marked covers lower covered roof).right = C.thenDo roof.right reflexivity :=
  (pullback marked covers lower covered roof).lift_right _ _ _

/-- The reflexivity graph over the fixed path object preserves both of
    the original roof legs exactly. -/
def graph (roof : Cocycle marked source target) : Cocycle.Refinement marked roof
    ((complete marked covers lower upper covered source).obj roof) where
  value := graphValue marked covers lower covered source reflexivity lower_refl roof
  left := (C.assoc _ _ _).symm.trans
    ((congrArg (fun f => C.thenDo f roof.left) (graph_left marked covers lower covered source reflexivity lower_refl roof)).trans
      (C.id_then _))
  right := (C.assoc _ _ _).symm.trans
    ((congrArg (fun f => C.thenDo f upper) (graph_right marked covers lower covered source reflexivity lower_refl roof)).trans
      ((C.assoc _ _ _).trans ((congrArg (C.thenDo roof.right) upper_refl).trans (C.then_id _))))

/-- Reflexivity gives one natural graph for the whole earlier roof
    category. Its nerve comparison commutes with every simplex restriction. -/
def unit : Transformation (Nerve.identity (Cocycle.category marked source target))
    (complete marked covers lower upper covered source) where
  component := graph marked covers lower upper covered source reflexivity lower_refl upper_refl
  natural {first next} move := by
    apply Cocycle.Refinement.ext marked
    let p := pullback marked covers lower covered next
    let firstGraph := graphValue marked covers lower covered source reflexivity lower_refl first
    let nextGraph := graphValue marked covers lower covered source reflexivity lower_refl next
    let lifted := ((pull marked covers lower covered source).map move).value
    have afterLeft : C.thenDo (C.thenDo move.value nextGraph) p.left = move.value :=
      (C.assoc _ _ _).trans
        ((congrArg (C.thenDo move.value) (graph_left marked covers lower covered source reflexivity lower_refl next)).trans
          (C.then_id _))
    have beforeLeft : C.thenDo (C.thenDo firstGraph lifted) p.left = move.value :=
      (C.assoc _ _ _).trans ((congrArg (C.thenDo firstGraph) (pull_left marked covers lower covered move)).trans
        ((C.assoc _ _ _).symm.trans
          ((congrArg (fun f => C.thenDo f move.value) (graph_left marked covers lower covered source reflexivity lower_refl first)).trans
            (C.id_then _))))
    have afterRight : C.thenDo (C.thenDo move.value nextGraph) p.right = C.thenDo first.right reflexivity :=
      (C.assoc _ _ _).trans
        ((congrArg (C.thenDo move.value) (graph_right marked covers lower covered source reflexivity lower_refl next)).trans
          ((C.assoc _ _ _).symm.trans (congrArg (fun f => C.thenDo f reflexivity) move.right)))
    have beforeRight : C.thenDo (C.thenDo firstGraph lifted) p.right = C.thenDo first.right reflexivity :=
      (C.assoc _ _ _).trans ((congrArg (C.thenDo firstGraph) (pull_right marked covers lower covered move)).trans
        (graph_right marked covers lower covered source reflexivity lower_refl first))
    have agrees := (C.assoc (C.thenDo move.value nextGraph) p.left next.right).trans
      ((congrArg (C.thenDo (C.thenDo move.value nextGraph)) p.square).trans
        (C.assoc (C.thenDo move.value nextGraph) p.right lower).symm)
    -- The common projections determine the arrow into the chosen pullback.
    exact (p.unique _ _ agrees _ rfl rfl).trans
      (p.unique _ _ agrees _ (beforeLeft.trans afterLeft.symm) (beforeRight.trans afterRight.symm)).symm

end NatCubical.Glue.Sections.SignatureMarkedRoofPathCompletion
