import SyntacticCwFHoTTJudgmentalSectionRoofs
import CubicalSignatureMarkedRoofTargetChange
import CubicalSignatureGuardedHomotopyZigzags

namespace SyntacticCwF.HoTTComprehension.Judgmental.RoofPostHomotopy

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle Pullback)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Transformation)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedHomotopyZigzags
  (SimplicialZigzag)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureMarkedRoofTargetChange (post pull pullback pull_left pull_right)

variable (X : TelescopeContext) {Y Z : TelescopeContext} (f : Arrow Y Z)

local infixr:70 " ≫ " => comp

/-- Strict postcomposition changes only the original right leg. -/
def postcompose : Functor (strictRoofCategory X Y) (strictRoofCategory X Z) :=
  post (C := category) RoofDenominator X f

/-- The actual quotient pullback of the target's contextual source
    along the original postcomposed right leg. -/
noncomputable abbrev selected (roof : Cocycle (D := category) RoofDenominator X Y) :=
  pullback (C := category) RoofDenominator sectionHypercoverSystem (contextualPath Z).source
    (contextualSource_denominator Z) ((postcompose X f).obj roof)

/-- The common roof extends the input along the source display, with
    its right leg the actual upper endpoint of the entire new path. -/
noncomputable def common : Functor (strictRoofCategory X Y) (strictRoofCategory X Z) :=
  ((postcompose X f).comp (pull (C := category) RoofDenominator sectionHypercoverSystem (contextualPath Z).source
    (contextualSource_denominator Z) X)).comp (postcompose X (contextualPath Z).target)

theorem common_left (roof : Cocycle (D := category) RoofDenominator X Y) :
    ((common X f).obj roof).left = (selected X f roof).left ≫ roof.left :=
  rfl

theorem common_right (roof : Cocycle (D := category) RoofDenominator X Y) :
    ((common X f).obj roof).right = (selected X f roof).right ≫ (contextualPath Z).target :=
  rfl

private theorem commonMap_left {first next : Cocycle (D := category) RoofDenominator X Y}
    (move : Cocycle.Refinement (D := category) RoofDenominator first next) :
    ((common X f).map move).value ≫ (selected X f next).left = (selected X f first).left ≫ move.value :=
  pull_left (C := category) RoofDenominator sectionHypercoverSystem (contextualPath Z).source (contextualSource_denominator Z)
    ((postcompose X f).map move)

private theorem commonMap_right {first next : Cocycle (D := category) RoofDenominator X Y}
    (move : Cocycle.Refinement (D := category) RoofDenominator first next) :
    ((common X f).map move).value ≫ (selected X f next).right = (selected X f first).right :=
  pull_right (C := category) RoofDenominator sectionHypercoverSystem (contextualPath Z).source (contextualSource_denominator Z)
    ((postcompose X f).map move)

variable (path : Arrow Y (contextualPath Z).total)
  (firstRead : path ≫ (contextualPath Z).source = f)

include firstRead in
private theorem names (roof : Cocycle (D := category) RoofDenominator X Y) :
    category.id roof.apex ≫ (roof.right ≫ f) = (roof.right ≫ path) ≫ (contextualPath Z).source :=
  (category.id_then (roof.right ≫ f)).trans
    ((congrArg (comp roof.right) firstRead.symm).trans (category.assoc roof.right path (contextualPath Z).source).symm)

/-- An actual named whole path gives a strict graph map into the
    selected pullback, with the original input apex as its domain. -/
noncomputable def graph (roof : Cocycle (D := category) RoofDenominator X Y) :
    Arrow roof.apex (selected X f roof).apex :=
  (selected X f roof).lift (category.id roof.apex) (roof.right ≫ path) (names X f path firstRead roof)

theorem graph_left (roof : Cocycle (D := category) RoofDenominator X Y) :
    graph X f path firstRead roof ≫ (selected X f roof).left = category.id roof.apex :=
  (selected X f roof).lift_left _ _ (names X f path firstRead roof)

theorem graph_path (roof : Cocycle (D := category) RoofDenominator X Y) :
    graph X f path firstRead roof ≫ (selected X f roof).right = roof.right ≫ path :=
  (selected X f roof).lift_right _ _ (names X f path firstRead roof)

private theorem pullback_ext {A B C R : TelescopeContext} {a : Arrow A C} {b : Arrow B C}
    (p : Pullback (D := category) a b) {first next : Arrow R p.apex}
    (left : first ≫ p.left = next ≫ p.left) (right : first ≫ p.right = next ≫ p.right) : first = next := by
  have agrees : (next ≫ p.left) ≫ a = (next ≫ p.right) ≫ b :=
    (category.assoc next p.left a).trans
      ((congrArg (comp next) p.square).trans (category.assoc next p.right b).symm)
  exact (p.unique _ _ agrees first left right).trans (p.unique _ _ agrees next rfl rfl).symm

/-- Naming the entire path is natural in every original strict
    refinement, using the two old pullback legs. -/
theorem graph_natural {first next : Cocycle (D := category) RoofDenominator X Y}
    (move : Cocycle.Refinement (D := category) RoofDenominator first next) :
    move.value ≫ graph X f path firstRead next =
      graph X f path firstRead first ≫ ((common X f).map move).value := by
  let p := selected X f next
  let named := graph X f path firstRead first
  let later := graph X f path firstRead next
  let moved := ((common X f).map move).value
  apply pullback_ext p
  · have one : (move.value ≫ later) ≫ p.left = move.value :=
      (category.assoc move.value later p.left).trans
        ((congrArg (comp move.value) (graph_left X f path firstRead next)).trans (category.then_id move.value))
    have two : (named ≫ moved) ≫ p.left = move.value :=
      (category.assoc named moved p.left).trans
        ((congrArg (comp named) (commonMap_left X f move)).trans
          ((category.assoc named (selected X f first).left move.value).symm.trans
            ((congrArg (fun a => a ≫ move.value) (graph_left X f path firstRead first)).trans
              (category.id_then move.value))))
    exact one.trans two.symm
  · have one : (move.value ≫ later) ≫ p.right = first.right ≫ path :=
      (category.assoc move.value later p.right).trans
        ((congrArg (comp move.value) (graph_path X f path firstRead next)).trans
          ((category.assoc move.value next.right path).symm.trans
            (congrArg (fun a => a ≫ path) move.right)))
    have two : (named ≫ moved) ≫ p.right = first.right ≫ path :=
      (category.assoc named moved p.right).trans
        ((congrArg (comp named) (commonMap_right X f move)).trans (graph_path X f path firstRead first))
    exact one.trans two.symm

/-- The original graph map preserves the marked left leg and has
    exactly the postcomposed upper endpoint as its right leg. -/
noncomputable def refineAt {g : Arrow Y Z} (lastRead : path ≫ (contextualPath Z).target = g)
    (roof : Cocycle (D := category) RoofDenominator X Y) :
    Cocycle.Refinement (D := category) RoofDenominator ((postcompose X g).obj roof) ((common X f).obj roof) := by
  let name := graph X f path firstRead roof
  let selectedRoof := selected X f roof
  refine ⟨name, ?_, ?_⟩
  · exact (category.assoc name selectedRoof.left roof.left).symm.trans
      ((congrArg (fun a => a ≫ roof.left) (graph_left X f path firstRead roof)).trans (category.id_then roof.left))
  · exact (category.assoc name selectedRoof.right (contextualPath Z).target).symm.trans
      ((congrArg (fun a => a ≫ (contextualPath Z).target) (graph_path X f path firstRead roof)).trans
        ((category.assoc roof.right path (contextualPath Z).target).trans (congrArg (comp roof.right) lastRead)))

/-- The strict refinements given by an actual named path define a
    natural transformation into the selected comparison roof. -/
noncomputable def toCommon {g : Arrow Y Z} (lastRead : path ≫ (contextualPath Z).target = g) :
    Transformation (postcompose X g) (common X f) where
  component := refineAt X f path firstRead lastRead
  natural move := Cocycle.Refinement.ext (D := category) RoofDenominator (graph_natural X f path firstRead move)

/-- The first endpoint uses the original contextual reflexivity
    substitution followed by the specified first arrow. -/
noncomputable def fromLower : Transformation (postcompose X f) (common X f) :=
  toCommon X f (f ≫ (contextualPath Z).refl)
    ((category.assoc f (contextualPath Z).refl (contextualPath Z).source).trans
      ((congrArg (comp f) (contextualPath Z).refl_source).trans (category.then_id f)))
    ((category.assoc f (contextualPath Z).refl (contextualPath Z).target).trans
      ((congrArg (comp f) (contextualPath Z).refl_target).trans (category.then_id f)))

/-- An actual whole-context homotopy induces a natural zigzag on the
    original strict roof nerves, in every simplicial degree. -/
theorem zigzag {g : Arrow Y Z} (homotopy : (contextualPath Z).Rel f g) :
    SimplicialZigzag (postcompose X f) (postcompose X g) := by
  obtain ⟨path, first, last⟩ := homotopy
  exact .trans (.step (Nerve.transformationHomotopy (fromLower X f)))
    (.reverse (.step (Nerve.transformationHomotopy (toCommon X f path first last))))

end SyntacticCwF.HoTTComprehension.Judgmental.RoofPostHomotopy
