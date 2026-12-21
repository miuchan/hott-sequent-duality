import SyntacticCwFHoTTJudgmentalBrownAxioms
import CubicalSignatureAdaptiveRoofRowImage

namespace SyntacticCwF.HoTTComprehension.Judgmental.WeakRoofReplacement

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Cocycle Pullback)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor Transformation)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

variable (X Y : TelescopeContext)

local infixr:70 " ≫ " => comp

private theorem through {A B C E : TelescopeContext} (a : Arrow A B) {b : Arrow B C} {c : Arrow C E}
    {d : Arrow B E} (reads : b ≫ c = d) : (a ≫ b) ≫ c = a ≫ d :=
  (category.assoc a b c).trans (congrArg (comp a) reads)

private theorem fromPrefix {A B C E : TelescopeContext} {a : Arrow A B} {b : Arrow B C} (c : Arrow C E)
    {d : Arrow A C} (reads : a ≫ b = d) : a ≫ b ≫ c = d ≫ c :=
  (category.assoc a b c).symm.trans (congrArg (fun k => k ≫ c) reads)

private theorem pullback_ext {A B C R : TelescopeContext} {a : Arrow A C} {b : Arrow B C}
    (p : Pullback (D := category) a b) {first next : Arrow R p.apex}
    (left : first ≫ p.left = next ≫ p.left) (right : first ≫ p.right = next ≫ p.right) : first = next := by
  have agrees : (next ≫ p.left) ≫ a = (next ≫ p.right) ≫ b :=
    (through next p.square).trans (category.assoc next p.right b).symm
  exact (p.unique _ _ agrees first left right).trans (p.unique _ _ agrees next rfl rfl).symm

/-- The larger two-legged roof category has arbitrary original
    contextual weak equivalences on its left legs. -/
abbrev WeakRoof := Cocycle (D := category) (fun {_ _} f => Weak f) X Y

abbrev weakRoofs : SortCategory := Cocycle.category (D := category) (fun {_ _} f => Weak f) X Y

/-- The actual binary product of the endpoints, chosen from the
    terminal displayed pullback. -/
noncomputable def product : DisplayedPullback (classOf (forgetAll X)) (classOf (forgetAll Y)) :=
  (terminalDisplay (classOf (forgetAll Y))).pullback (classOf (forgetAll X))

attribute [irreducible] product

private theorem overTerminal (roof : WeakRoof X Y) :
    roof.left ≫ classOf (forgetAll X) = roof.right ≫ classOf (forgetAll Y) :=
  (forget_unique _).trans (forget_unique _).symm

variable {X Y}

/-- The joint arrow is obtained from the two original roof legs. -/
noncomputable def joint (roof : WeakRoof X Y) : Arrow roof.apex (product X Y).square.apex :=
  (product X Y).square.lift roof.left roof.right (overTerminal X Y roof)

theorem joint_left (roof : WeakRoof X Y) : joint roof ≫ (product X Y).square.left = roof.left :=
  (product X Y).square.lift_left _ _ (overTerminal X Y roof)

theorem joint_right (roof : WeakRoof X Y) : joint roof ≫ (product X Y).square.right = roof.right :=
  (product X Y).square.lift_right _ _ (overTerminal X Y roof)

theorem joint_natural {first next : WeakRoof X Y} (move : (weakRoofs X Y).Hom first next) :
    move.value ≫ joint next = joint first := by
  apply pullback_ext (product X Y).square
  · exact (through move.value (joint_left next)).trans (move.left.trans (joint_left first).symm)
  · exact (through move.value (joint_right next)).trans (move.right.trans (joint_right first).symm)

/-- Functional correspondences in the sense of a displayed joint map
    to the original product. The left leg remains a specified weak map. -/
noncomputable abbrev FunctionalRoof (X Y : TelescopeContext) :=
  {roof : WeakRoof X Y // Nonempty (PresentedDisplay (joint roof))}

noncomputable abbrev functionalRoofs (X Y : TelescopeContext) : SortCategory where
  Obj := FunctionalRoof X Y
  Hom first next := (weakRoofs X Y).Hom first.val next.val
  id roof := (weakRoofs X Y).id roof.val
  thenDo f g := (weakRoofs X Y).thenDo f g
  id_then f := (weakRoofs X Y).id_then f
  then_id f := (weakRoofs X Y).then_id f
  assoc f g h := (weakRoofs X Y).assoc f g h

/-- The original weak roof has the same endpoints and apex. -/
noncomputable def includeFunctional (X Y : TelescopeContext) :
    Functor (functionalRoofs X Y) (weakRoofs X Y) where
  obj := Subtype.val
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- An original strict refinement between weak-denominator roofs
    automatically has weak underlying middle arrow. -/
theorem refinement_weak {first next : WeakRoof X Y} (move : (weakRoofs X Y).Hom first next) : Weak move.value := by
  have left : move.value ≫ next.left = first.left := move.left
  exact (weak_two_of_three move.value next.left).2.2 next.cover (left.symm ▸ first.cover)

private theorem functional_denominator (roof : FunctionalRoof X Y) : RoofDenominator roof.val.left :=
  (roofDenominator_iff_acyclic roof.val.left).mpr
    ⟨⟨joint_left roof.val ▸ (Classical.choice roof.property).compose (product X Y).display⟩, roof.val.cover⟩

private noncomputable def toAcyclicRoof (roof : FunctionalRoof X Y) :
    Cocycle (D := category) RoofDenominator X Y :=
  ⟨roof.val.apex, roof.val.left, roof.val.right, functional_denominator roof⟩

/-- Regard a functional correspondence as an original acyclic-display
    roof. Its two original legs and every refinement are untouched. -/
noncomputable def includeFunctionalAcyclic (X Y : TelescopeContext) :
    Functor (functionalRoofs X Y) (strictRoofCategory X Y) where
  obj := toAcyclicRoof
  map f := ⟨f.value, f.left, f.right⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private def toWeakRoof (roof : Cocycle (D := category) RoofDenominator X Y) : WeakRoof X Y :=
  ⟨roof.apex, roof.left, roof.right, WeakUnderPullback.weak roof.cover.2⟩

def includeAcyclic (X Y : TelescopeContext) : Functor (strictRoofCategory X Y) (weakRoofs X Y) where
  obj := toWeakRoof
  map f := ⟨f.value, f.left, f.right⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private noncomputable def replacementData (roof : WeakRoof X Y) :
    {path : SourceMappingPath (joint roof) // Weak path.incoming} :=
  ⟨sourceMappingPath (joint roof), sourceMappingPath_incoming_weak (joint roof)⟩

/-- The actual source-oriented mapping path over the fixed endpoint
    product. The construction needs no functorial paths on varying
    target objects. -/
noncomputable abbrev replacementPath (roof : WeakRoof X Y) : SourceMappingPath (joint roof) :=
  (replacementData roof).val

theorem replacementPath_exact (roof : WeakRoof X Y) :
    replacementPath roof = sourceMappingPath (joint roof) := rfl

attribute [irreducible] replacementData

private noncomputable def newLeft (roof : WeakRoof X Y) : Arrow (replacementPath roof).square.apex X :=
  (replacementPath roof).factor.endpoint ≫ (product X Y).square.left

private noncomputable def newRight (roof : WeakRoof X Y) : Arrow (replacementPath roof).square.apex Y :=
  (replacementPath roof).factor.endpoint ≫ (product X Y).square.right

theorem graph_left (roof : WeakRoof X Y) : (replacementPath roof).incoming ≫ newLeft roof = roof.left :=
  (fromPrefix (product X Y).square.left (replacementPath roof).factor.factors).trans (joint_left roof)

theorem graph_right (roof : WeakRoof X Y) : (replacementPath roof).incoming ≫ newRight roof = roof.right :=
  (fromPrefix (product X Y).square.right (replacementPath roof).factor.factors).trans (joint_right roof)

private theorem newLeft_weak (roof : WeakRoof X Y) : Weak (newLeft roof) :=
  (weak_two_of_three (replacementPath roof).incoming (newLeft roof)).2.1
    (replacementData roof).property ((graph_left roof).symm ▸ roof.cover)

private noncomputable def replacedRoof (roof : WeakRoof X Y) : WeakRoof X Y :=
  ⟨(replacementPath roof).square.apex, newLeft roof, newRight roof, newLeft_weak roof⟩

private theorem newJoint (roof : WeakRoof X Y) :
    joint (replacedRoof roof) = (replacementPath roof).factor.endpoint := by
  apply pullback_ext (product X Y).square
  · exact joint_left (replacedRoof roof)
  · exact joint_right (replacedRoof roof)

/-- The selected replacement keeps the original two endpoints and
    has a displayed joint arrow to their product. -/
noncomputable abbrev replaceObject (roof : WeakRoof X Y) : FunctionalRoof X Y :=
  ⟨replacedRoof roof, ⟨(newJoint roof).symm ▸ (replacementPath roof).targetDisplay⟩⟩

private theorem named {first next : WeakRoof X Y} (move : (weakRoofs X Y).Hom first next) :
    ((replacementPath first).square.left ≫ move.value) ≫ joint next =
      (replacementPath first).square.right ≫ (contextualPath (product X Y).square.apex).source :=
  (through (replacementPath first).square.left (joint_natural move)).trans (replacementPath first).square.square

/-- Each strict refinement lifts with the identical original path
    coordinate in the fixed endpoint product. -/
noncomputable def moveValue {first next : WeakRoof X Y} (move : (weakRoofs X Y).Hom first next) :
    Arrow (replacementPath first).square.apex (replacementPath next).square.apex :=
  (replacementPath next).square.lift ((replacementPath first).square.left ≫ move.value)
    (replacementPath first).square.right (named move)

theorem moveValue_domain {first next : WeakRoof X Y} (move : (weakRoofs X Y).Hom first next) :
    moveValue move ≫ (replacementPath next).square.left = (replacementPath first).square.left ≫ move.value :=
  (replacementPath next).square.lift_left _ _ (named move)

theorem moveValue_path {first next : WeakRoof X Y} (move : (weakRoofs X Y).Hom first next) :
    moveValue move ≫ (replacementPath next).square.right = (replacementPath first).square.right :=
  (replacementPath next).square.lift_right _ _ (named move)

private theorem moveValue_endpoint {first next : WeakRoof X Y} (move : (weakRoofs X Y).Hom first next) :
    moveValue move ≫ (replacementPath next).factor.endpoint = (replacementPath first).factor.endpoint :=
  fromPrefix (contextualPath (product X Y).square.apex).target (moveValue_path move)

noncomputable def replaceMove {first next : WeakRoof X Y} (move : (weakRoofs X Y).Hom first next) :
    (functionalRoofs X Y).Hom (replaceObject first) (replaceObject next) := by
  have left : moveValue move ≫ newLeft next = newLeft first :=
    fromPrefix (product X Y).square.left (moveValue_endpoint move)
  have right : moveValue move ≫ newRight next = newRight first :=
    fromPrefix (product X Y).square.right (moveValue_endpoint move)
  exact ⟨moveValue move, left, right⟩

private theorem moveValue_id (roof : WeakRoof X Y) :
    moveValue (Cocycle.Refinement.identity (D := category) (fun {_ _} f => Weak f) roof) =
      category.id (replacementPath roof).square.apex := by
  let move := Cocycle.Refinement.identity (D := category) (fun {_ _} f => Weak f) roof
  let p := (replacementPath roof).square
  have left : moveValue move ≫ p.left = category.id p.apex ≫ p.left :=
    (moveValue_domain move).trans ((category.then_id p.left).trans (category.id_then p.left).symm)
  have right : moveValue move ≫ p.right = category.id p.apex ≫ p.right :=
    (moveValue_path move).trans (category.id_then p.right).symm
  exact pullback_ext p left right

private theorem moveValue_comp {first next last : WeakRoof X Y}
    (a : Cocycle.Refinement (D := category) (fun {_ _} f => Weak f) first next)
    (b : Cocycle.Refinement (D := category) (fun {_ _} f => Weak f) next last) :
    moveValue (Cocycle.Refinement.compose (D := category) (fun {_ _} f => Weak f) a b) =
      moveValue a ≫ moveValue b := by
  let together := Cocycle.Refinement.compose (D := category) (fun {_ _} f => Weak f) a b
  let p := (replacementPath last).square
  have left : (moveValue a ≫ moveValue b) ≫ p.left =
      (replacementPath first).square.left ≫ (a.value ≫ b.value) :=
    (through (moveValue a) (moveValue_domain b)).trans
      ((fromPrefix b.value (moveValue_domain a)).trans
        (category.assoc (replacementPath first).square.left a.value b.value))
  have right : (moveValue a ≫ moveValue b) ≫ p.right = (replacementPath first).square.right :=
    (through (moveValue a) (moveValue_path b)).trans (moveValue_path a)
  exact pullback_ext p ((moveValue_domain together).trans left.symm) ((moveValue_path together).trans right.symm)

/-- The actual functorial replacement on all weak-denominator roofs. -/
noncomputable def replace (X Y : TelescopeContext) : Functor (weakRoofs X Y) (functionalRoofs X Y) where
  obj := replaceObject
  map := replaceMove
  map_id roof := Cocycle.Refinement.ext (D := category) (fun {_ _} f => Weak f) (moveValue_id roof)
  map_comp a b := Cocycle.Refinement.ext (D := category) (fun {_ _} f => Weak f) (moveValue_comp a b)

/-- The strict graph refinement commutes with the original domain
    refinement and the lifted whole path. -/
theorem graph_natural {first next : WeakRoof X Y} (move : (weakRoofs X Y).Hom first next) :
    move.value ≫ (replacementPath next).incoming = (replacementPath first).incoming ≫ moveValue move := by
  let initial := replacementPath first
  let later := replacementPath next
  let P := contextualPath (product X Y).square.apex
  apply pullback_ext later.square
  · have left : (move.value ≫ later.incoming) ≫ later.square.left = move.value :=
      (through move.value later.incoming_source).trans (category.then_id move.value)
    have right : (initial.incoming ≫ moveValue move) ≫ later.square.left = move.value :=
      (through initial.incoming (moveValue_domain move)).trans
        ((fromPrefix move.value initial.incoming_source).trans (category.id_then move.value))
    exact left.trans right.symm
  · have left : (move.value ≫ later.incoming) ≫ later.square.right = joint first ≫ P.refl :=
      (through move.value later.incoming_path).trans (fromPrefix P.refl (joint_natural move))
    have right : (initial.incoming ≫ moveValue move) ≫ later.square.right = joint first ≫ P.refl :=
      (through initial.incoming (moveValue_path move)).trans initial.incoming_path
    exact left.trans right.symm

/-- Strict refinements from each old weak roof to its original
    functional replacement. -/
noncomputable def weakUnit (X Y : TelescopeContext) :
    Transformation (Nerve.identity (weakRoofs X Y)) ((replace X Y).comp (includeFunctional X Y)) where
  component roof := ⟨(replacementPath roof).incoming, graph_left roof, graph_right roof⟩
  natural move := Cocycle.Refinement.ext (D := category) (fun {_ _} f => Weak f) (graph_natural move)

noncomputable def functionalUnit (X Y : TelescopeContext) :
    Transformation (Nerve.identity (functionalRoofs X Y)) ((includeFunctional X Y).comp (replace X Y)) where
  component roof := ⟨(replacementPath roof.val).incoming, graph_left roof.val, graph_right roof.val⟩
  natural move := Cocycle.Refinement.ext (D := category) (fun {_ _} f => Weak f) (graph_natural move)

/-- The inclusion of functional correspondences and the selected
    replacement are inverse up to genuine all-degree nerve homotopies. -/
noncomputable def weakHomotopy (X Y : TelescopeContext) := Nerve.transformationHomotopy (weakUnit X Y)

noncomputable def functionalHomotopy (X Y : TelescopeContext) := Nerve.transformationHomotopy (functionalUnit X Y)

end SyntacticCwF.HoTTComprehension.Judgmental.WeakRoofReplacement
