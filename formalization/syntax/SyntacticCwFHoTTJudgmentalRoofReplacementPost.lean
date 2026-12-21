import SyntacticCwFHoTTJudgmentalAcyclicRoofReplacement
import CubicalSignatureMarkedRoofTargetChange

namespace SyntacticCwF.HoTTComprehension.Judgmental.WeakRoofReplacement.Post

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Cocycle Pullback)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Transformation)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureMarkedRoofTargetChange (post)

local infixr:70 " ≫ " => comp

variable {A B C R : TelescopeContext}

private theorem through (a : Arrow A B) {b : Arrow B C} {c : Arrow C R} {d : Arrow B R}
    (reads : b ≫ c = d) : (a ≫ b) ≫ c = a ≫ d :=
  (category.assoc a b c).trans (congrArg (comp a) reads)

private theorem fromPrefix {a : Arrow A B} {b : Arrow B C} (c : Arrow C R) {d : Arrow A C}
    (reads : a ≫ b = d) : a ≫ b ≫ c = d ≫ c :=
  (category.assoc a b c).symm.trans (congrArg (fun k => k ≫ c) reads)

private theorem pullback_ext {a : Arrow A C} {b : Arrow B C}
    (p : Pullback (D := category) a b) {first next : Arrow R p.apex}
    (left : first ≫ p.left = next ≫ p.left) (right : first ≫ p.right = next ≫ p.right) : first = next := by
  have fits : (next ≫ p.left) ≫ a = (next ≫ p.right) ≫ b :=
    (through next p.square).trans (category.assoc next p.right b).symm
  exact (p.unique _ _ fits first left right).trans (p.unique _ _ fits next rfl rfl).symm

/-- A whole-context action for one specified substitution, with
    both original endpoints and the actual reflexivity map retained. -/
structure ContextualAction (f : Arrow A B) where
  value : Arrow (contextualPath A).total (contextualPath B).total
  lower : value ≫ (contextualPath B).source = (contextualPath A).source ≫ f
  upper : value ≫ (contextualPath B).target = (contextualPath A).target ≫ f
  reflexive : (contextualPath A).refl ≫ value = f ≫ (contextualPath B).refl

/-- Extend the original reflexivity graph along the actual contextual
    lifting property, keeping both endpoint substitutions. -/
noncomputable def contextualAction (f : Arrow A B) : ContextualAction f := by
  let P := contextualPath A
  let Q := contextualPath B
  let diagonal := f ≫ Q.refl
  have first : diagonal ≫ Q.source = P.refl ≫ P.source ≫ f :=
    ((through f Q.refl_source).trans (category.then_id f)).trans
      ((fromPrefix f P.refl_source).trans (category.id_then f)).symm
  have next : diagonal ≫ Q.target = P.refl ≫ P.target ≫ f :=
    ((through f Q.refl_target).trans (category.then_id f)).trans
      ((fromPrefix f P.refl_target).trans (category.id_then f)).symm
  let chosen := extendContextPath actualEndpointLimit P.refl (reflexivity_liftsWritten (contextInduction A).eliminate)
    (P.source ≫ f) (P.target ≫ f) diagonal first next
  exact ⟨Classical.choose chosen, (Classical.choose_spec chosen).2.1, (Classical.choose_spec chosen).2.2,
    (Classical.choose_spec chosen).1⟩

variable (X : TelescopeContext) {Y Z : TelescopeContext} (f : Arrow Y Z)

/-- Postcomposition on roofs with an arbitrary contextual weak
    denominator retains the original marked leg and apex. -/
def postWeak : Functor (weakRoofs X Y) (weakRoofs X Z) :=
  post (C := category) (fun {_ _} a => Weak a) X f

/-- Postcomposition on the actual acyclic displays has the same raw
    action on roofs and on their refinements. -/
def postAcyclic : Functor (strictRoofCategory X Y) (strictRoofCategory X Z) :=
  post (C := category) RoofDenominator X f

private theorem product_agreement :
    (product X Y).square.left ≫ classOf (forgetAll X) =
      ((product X Y).square.right ≫ f) ≫ classOf (forgetAll Z) :=
  (forget_unique _).trans (forget_unique _).symm

/-- The map of the chosen endpoint products acts by the identity on
    the fixed source and by the original substitution on the target. -/
noncomputable def productMap : Arrow (product X Y).square.apex (product X Z).square.apex :=
  (product X Z).square.lift (product X Y).square.left ((product X Y).square.right ≫ f) (product_agreement X f)

theorem productMap_left : productMap X f ≫ (product X Z).square.left = (product X Y).square.left :=
  (product X Z).square.lift_left _ _ (product_agreement X f)

theorem productMap_right : productMap X f ≫ (product X Z).square.right = (product X Y).square.right ≫ f :=
  (product X Z).square.lift_right _ _ (product_agreement X f)

theorem joint_post (roof : WeakRoof X Y) : joint ((postWeak X f).obj roof) = joint roof ≫ productMap X f := by
  apply pullback_ext (product X Z).square
  · exact (joint_left ((postWeak X f).obj roof)).trans
      ((through (joint roof) (productMap_left X f)).trans (joint_left roof)).symm
  · exact (joint_right ((postWeak X f).obj roof)).trans
      ((through (joint roof) (productMap_right X f)).trans (fromPrefix f (joint_right roof))).symm

/-- A single chosen action on the original endpoint product is used
    for every roof and refinement. -/
noncomputable def pathAction : ContextualAction (productMap X f) :=
  contextualAction (productMap X f)

private theorem compares (roof : WeakRoof X Y) :
    (replacementPath roof).square.left ≫ joint ((postWeak X f).obj roof) =
      ((replacementPath roof).square.right ≫ (pathAction X f).value) ≫ (contextualPath (product X Z).square.apex).source := by
  let P := contextualPath (product X Y).square.apex
  let a := (replacementPath roof).square
  let m := productMap X f
  let motion := pathAction X f
  exact (congrArg (comp a.left) (joint_post X f roof)).trans
    ((fromPrefix m a.square).trans
      (((category.assoc a.right P.source m).trans (congrArg (comp a.right) motion.lower.symm)).trans
        (category.assoc a.right motion.value (contextualPath (product X Z).square.apex).source).symm))

/-- The comparison of actual replacements keeps the original domain
    leg and acts on the whole old product path. -/
noncomputable def comparisonValue (roof : WeakRoof X Y) :
    Arrow (replacementPath roof).square.apex (replacementPath ((postWeak X f).obj roof)).square.apex :=
  (replacementPath ((postWeak X f).obj roof)).square.lift (replacementPath roof).square.left
    ((replacementPath roof).square.right ≫ (pathAction X f).value) (compares X f roof)

theorem comparison_domain (roof : WeakRoof X Y) :
    comparisonValue X f roof ≫ (replacementPath ((postWeak X f).obj roof)).square.left =
      (replacementPath roof).square.left :=
  (replacementPath ((postWeak X f).obj roof)).square.lift_left _ _ (compares X f roof)

theorem comparison_whole (roof : WeakRoof X Y) :
    comparisonValue X f roof ≫ (replacementPath ((postWeak X f).obj roof)).square.right =
      (replacementPath roof).square.right ≫ (pathAction X f).value :=
  (replacementPath ((postWeak X f).obj roof)).square.lift_right _ _ (compares X f roof)

private theorem comparison_endpoint (roof : WeakRoof X Y) :
    comparisonValue X f roof ≫ (replacementPath ((postWeak X f).obj roof)).factor.endpoint =
      (replacementPath roof).factor.endpoint ≫ productMap X f :=
  (fromPrefix (contextualPath (product X Z).square.apex).target (comparison_whole X f roof)).trans
    ((through (replacementPath roof).square.right (pathAction X f).upper).trans
      (category.assoc (replacementPath roof).square.right (contextualPath (product X Y).square.apex).target
        (productMap X f)).symm)

theorem comparison_left (roof : WeakRoof X Y) :
    comparisonValue X f roof ≫ (replaceObject ((postWeak X f).obj roof)).val.left = (replaceObject roof).val.left :=
  (fromPrefix (product X Z).square.left (comparison_endpoint X f roof)).trans
    (through (replacementPath roof).factor.endpoint (productMap_left X f))

theorem comparison_right (roof : WeakRoof X Y) :
    comparisonValue X f roof ≫ (replaceObject ((postWeak X f).obj roof)).val.right =
      (replaceObject roof).val.right ≫ f :=
  (fromPrefix (product X Z).square.right (comparison_endpoint X f roof)).trans
    ((through (replacementPath roof).factor.endpoint (productMap_right X f)).trans
      (category.assoc (replacementPath roof).factor.endpoint (product X Y).square.right f).symm)

theorem comparison_graph (roof : WeakRoof X Y) :
    (replacementPath roof).incoming ≫ comparisonValue X f roof = (replacementPath ((postWeak X f).obj roof)).incoming := by
  let old := replacementPath roof
  let newer := replacementPath ((postWeak X f).obj roof)
  let action := pathAction X f
  apply pullback_ext newer.square
  · exact ((through old.incoming (comparison_domain X f roof)).trans old.incoming_source).trans
      newer.incoming_source.symm
  · have whole : (old.incoming ≫ comparisonValue X f roof) ≫ newer.square.right =
        joint ((postWeak X f).obj roof) ≫ (contextualPath (product X Z).square.apex).refl := by
      calc
        _ = old.incoming ≫ old.square.right ≫ action.value :=
          through old.incoming (comparison_whole X f roof)
        _ = (joint roof ≫ (contextualPath (product X Y).square.apex).refl) ≫ action.value :=
          fromPrefix action.value old.incoming_path
        _ = joint roof ≫ (contextualPath (product X Y).square.apex).refl ≫ action.value :=
          category.assoc (joint roof) (contextualPath (product X Y).square.apex).refl action.value
        _ = (joint roof ≫ productMap X f) ≫ (contextualPath (product X Z).square.apex).refl :=
          (congrArg (comp (joint roof)) action.reflexive).trans
            (category.assoc (joint roof) (productMap X f) (contextualPath (product X Z).square.apex).refl).symm
        _ = _ := congrArg (fun leg => leg ≫ (contextualPath (product X Z).square.apex).refl) (joint_post X f roof).symm
    exact whole.trans newer.incoming_path.symm

theorem comparison_natural {first next : WeakRoof X Y} (move : (weakRoofs X Y).Hom first next) :
    moveValue move ≫ comparisonValue X f next =
      comparisonValue X f first ≫ moveValue ((postWeak X f).map move) := by
  let last := replacementPath ((postWeak X f).obj next)
  let original := replacementPath first
  let moved := moveValue ((postWeak X f).map move)
  let forward := comparisonValue X f first
  apply pullback_ext last.square
  · exact ((through (moveValue move) (comparison_domain X f next)).trans (moveValue_domain move)).trans
      ((through forward (moveValue_domain ((postWeak X f).map move))).trans
        (fromPrefix move.value (comparison_domain X f first))).symm
  · have left : (moveValue move ≫ comparisonValue X f next) ≫ last.square.right =
        original.square.right ≫ (pathAction X f).value :=
      (through (moveValue move) (comparison_whole X f next)).trans
        (fromPrefix (pathAction X f).value (moveValue_path move))
    have right : (forward ≫ moved) ≫ last.square.right = original.square.right ≫ (pathAction X f).value :=
      (through forward (moveValue_path ((postWeak X f).map move))).trans (comparison_whole X f first)
    exact left.trans right.symm

/-- Replacement and arbitrary target postcomposition have a strict
    natural comparison on weak-denominator roofs. Unlike a comparison
    through components, this action retains the whole named product path. -/
noncomputable def compareWeak :
    Transformation (((replace X Y).comp (includeFunctional X Y)).comp (postWeak X f))
      ((postWeak X f).comp ((replace X Z).comp (includeFunctional X Z))) where
  component roof := ⟨comparisonValue X f roof, comparison_left X f roof, comparison_right X f roof⟩
  natural move := Cocycle.Refinement.ext (D := category) (fun {_ _} a => Weak a) (comparison_natural X f move)

/-- The same comparison uses the two actual acyclic-display
    denominators and their unchanged strict refinement. -/
noncomputable def compareAcyclic :
    Transformation ((replaceAcyclic X Y).comp (postAcyclic X f)) ((postWeak X f).comp (replaceAcyclic X Z)) where
  component roof := ⟨comparisonValue X f roof, comparison_left X f roof, comparison_right X f roof⟩
  natural move := Cocycle.Refinement.ext (D := category) RoofDenominator (comparison_natural X f move)

/-- The acyclic comparison acts on all simplicial degrees. -/
noncomputable def postHomotopy := Nerve.transformationHomotopy (compareAcyclic X f)

end SyntacticCwF.HoTTComprehension.Judgmental.WeakRoofReplacement.Post
