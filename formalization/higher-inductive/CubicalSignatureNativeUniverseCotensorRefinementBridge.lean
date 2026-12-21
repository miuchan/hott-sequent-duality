import CubicalSignatureNativeUniverseCotensorRoofs

namespace NatCubical.Glue.Sections.SignatureNativeUniverseEnrichedRoofs

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow Marked)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor Transformation)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

universe u

noncomputable section

variable {B : Context.{u}} {rank : Nat}

/-- Postcomposition of a fixed cube cotensor sends native uniform denominators to uniform denominators. -/
abbrev MarkedCotensor (cotensor : NativeCotensor B rank) :=
  ∀ {U A : Model B} (arrow : Arrow U A), Marked arrow → Marked (cotensor.diagonal (Cube.constant arrow))

namespace RelativeCotensor

variable {cotensor : NativeCotensor B rank} (uniform : MarkedCotensor cotensor) {U A V W : Model B}

def chosen (left : Arrow U A) (covered : Marked left) :
    {P : Pullback (D := SignatureNativeUniverseRoofs.category B) (cotensor.constantArrow A)
      (cotensor.diagonal (Cube.constant left)) // Marked P.left} :=
  (SignatureNativeUniverseRoofs.hypercovers B).baseChange (cotensor.constantArrow A)
    (cotensor.diagonal (Cube.constant left)) (uniform left covered)

abbrev pullback (left : Arrow U A) (covered : Marked left) := (chosen uniform left covered).val

abbrev model (left : Arrow U A) (covered : Marked left) : Model B := (pullback uniform left covered).apex

abbrev projection (left : Arrow U A) (covered : Marked left) : Arrow (model uniform left covered) A :=
  (pullback uniform left covered).left

abbrev curve (left : Arrow U A) (covered : Marked left) : Arrow (model uniform left covered) (cotensor.model U) :=
  (pullback uniform left covered).right

def evaluate (left : Arrow U A) (covered : Marked left) : Cube (model uniform left covered) U rank :=
  cotensor.read (curve uniform left covered)

theorem evaluate_over (left : Arrow U A) (covered : Marked left) :
    (evaluate uniform left covered).thenMap (Cube.constant left) = Cube.constant (projection uniform left covered) := by
  let p := pullback uniform left covered
  exact (cotensor.read_diagonal p.right (Cube.constant left)).symm.trans
    ((congrArg cotensor.read p.square.symm).trans
      ((congrArg cotensor.read (cotensor.constant_name p.left).symm).trans (cotensor.read_name _)))

private theorem constant_square (left : Arrow U A) :
    left.thenFamily (cotensor.constantArrow A) =
      (cotensor.constantArrow U).thenFamily (cotensor.diagonal (Cube.constant left)) :=
  (cotensor.constant_name left).symm.trans
    ((congrArg cotensor.name (Cube.identity_thenMap (Cube.constant left)).symm).trans
      (cotensor.name_diagonal (Cube.identity U rank) (Cube.constant left)).symm)

def constant (left : Arrow U A) (covered : Marked left) : Arrow U (model uniform left covered) :=
  (pullback uniform left covered).lift left (cotensor.constantArrow U) (constant_square left)

theorem constant_projection (left : Arrow U A) (covered : Marked left) :
    (constant uniform left covered).thenFamily (projection uniform left covered) = left :=
  (pullback uniform left covered).lift_left left (cotensor.constantArrow U) (constant_square left)

theorem constant_curve (left : Arrow U A) (covered : Marked left) :
    (constant uniform left covered).thenFamily (curve uniform left covered) = cotensor.constantArrow U :=
  (pullback uniform left covered).lift_right left (cotensor.constantArrow U) (constant_square left)

theorem constant_evaluate (left : Arrow U A) (covered : Marked left) :
    (Cube.constant (constant uniform left covered)).thenMap (evaluate uniform left covered) = Cube.identity U rank :=
  (cotensor.read_precompose (constant uniform left covered) (curve uniform left covered)).symm.trans
    ((congrArg cotensor.read (constant_curve uniform left covered)).trans (cotensor.read_name _))

private theorem square_map {left : Arrow U A} (covered : Marked left) (next : Arrow V A)
    (value : Cube U V rank) (over : value.thenMap (Cube.constant next) = Cube.constant left) :
    (projection uniform left covered).thenFamily (cotensor.constantArrow A) =
      ((curve uniform left covered).thenFamily (cotensor.diagonal value)).thenFamily
        (cotensor.diagonal (Cube.constant next)) := by
  let root := curve uniform left covered
  have same := (cotensor.diagonal_thenMap value (Cube.constant next)).trans (congrArg cotensor.diagonal over)
  exact (pullback uniform left covered).square.trans
    ((congrArg root.thenFamily same.symm).trans (FamilyMap.equal_of_value_eq fun _ => rfl))

/-- The entire parametrized refinement acts on cotensored points by simultaneous evaluation. -/
def map {left : Arrow U A} {next : Arrow V A} (covered : Marked left) (covered' : Marked next)
    (value : Cube U V rank) (over : value.thenMap (Cube.constant next) = Cube.constant left) :
    Arrow (model uniform left covered) (model uniform next covered') :=
  (pullback uniform next covered').lift (projection uniform left covered)
    ((curve uniform left covered).thenFamily (cotensor.diagonal value)) (square_map uniform covered next value over)

theorem map_projection {left : Arrow U A} {next : Arrow V A} (covered : Marked left) (covered' : Marked next)
    (value : Cube U V rank) (over : value.thenMap (Cube.constant next) = Cube.constant left) :
    (map uniform covered covered' value over).thenFamily (projection uniform next covered') = projection uniform left covered :=
  (pullback uniform next covered').lift_left _ _ (square_map uniform covered next value over)

theorem map_curve {left : Arrow U A} {next : Arrow V A} (covered : Marked left) (covered' : Marked next)
    (value : Cube U V rank) (over : value.thenMap (Cube.constant next) = Cube.constant left) :
    (map uniform covered covered' value over).thenFamily (curve uniform next covered') =
      (curve uniform left covered).thenFamily (cotensor.diagonal value) :=
  (pullback uniform next covered').lift_right _ _ (square_map uniform covered next value over)

theorem ext {left : Arrow U A} (covered : Marked left) {X : Model B}
    {a b : Arrow X (model uniform left covered)}
    (one : a.thenFamily (projection uniform left covered) = b.thenFamily (projection uniform left covered))
    (two : a.thenFamily (curve uniform left covered) = b.thenFamily (curve uniform left covered)) : a = b := by
  let P := pullback uniform left covered
  have square : (b.thenFamily P.left).thenFamily (cotensor.constantArrow A) =
      (b.thenFamily P.right).thenFamily (cotensor.diagonal (Cube.constant left)) :=
    (congrArg b.thenFamily P.square)
  exact (P.unique _ _ square a one two).trans (P.unique _ _ square b rfl rfl).symm

theorem map_evaluate {left : Arrow U A} {next : Arrow V A} (a : Marked left) (b : Marked next)
    (value : Cube U V rank) (over : value.thenMap (Cube.constant next) = Cube.constant left) :
    (Cube.constant (map uniform a b value over)).thenMap (evaluate uniform next b) =
      (evaluate uniform left a).thenMap value :=
  (cotensor.read_precompose _ _).symm.trans
    ((congrArg cotensor.read (map_curve uniform a b value over)).trans (cotensor.read_diagonal _ _))

theorem map_identity {left : Arrow U A} (covered : Marked left) :
    map uniform covered covered (Cube.identity U rank) (Cube.identity_thenMap _) =
      FamilyMap.identityFamily (model uniform left covered).family.projection := by
  apply ext uniform covered
  · exact map_projection uniform covered covered _ _
  · exact (map_curve uniform covered covered _ _).trans
      (congrArg (curve uniform left covered).thenFamily (cotensor.diagonal_identity U))

theorem map_then {left : Arrow U A} {middle : Arrow V A} {last : Arrow W A}
    (a : Marked left) (b : Marked middle) (c : Marked last)
    (one : Cube U V rank) (two : Cube V W rank)
    (oneOver : one.thenMap (Cube.constant middle) = Cube.constant left)
    (twoOver : two.thenMap (Cube.constant last) = Cube.constant middle)
    (bothOver : (one.thenMap two).thenMap (Cube.constant last) = Cube.constant left) :
    (map uniform a b one oneOver).thenFamily (map uniform b c two twoOver) =
      map uniform a c (one.thenMap two) bothOver := by
  let first := map uniform a b one oneOver
  let next := map uniform b c two twoOver
  apply ext uniform c
  · exact ((congrArg first.thenFamily (map_projection uniform b c two twoOver)).trans
      (map_projection uniform a b one oneOver)).trans (map_projection uniform a c _ bothOver).symm
  · have firstCurve := congrArg
        (fun projected => projected.thenFamily (cotensor.diagonal two)) (map_curve uniform a b one oneOver)
    have nextCurve := congrArg first.thenFamily (map_curve uniform b c two twoOver)
    have diagonal := congrArg (curve uniform left a).thenFamily (cotensor.diagonal_thenMap one two)
    exact nextCurve.trans (firstCurve.trans (diagonal.trans (map_curve uniform a c _ bothOver).symm))

theorem map_constant {left : Arrow U A} {next : Arrow V A} (a : Marked left) (b : Marked next)
    (value : Arrow U V) (over : value.thenFamily next = left)
    (cubeOver : (Cube.constant value).thenMap (Cube.constant next) = Cube.constant left) :
    (constant uniform left a).thenFamily (map uniform a b (Cube.constant value) cubeOver) =
      value.thenFamily (constant uniform next b) := by
  apply ext uniform b
  · have before := (congrArg (constant uniform left a).thenFamily (map_projection uniform a b _ cubeOver)).trans
        (constant_projection uniform left a)
    have to := (congrArg value.thenFamily (constant_projection uniform next b)).trans over
    exact before.trans to.symm
  · have original := congrArg (constant uniform left a).thenFamily (map_curve uniform a b _ cubeOver)
    have constantCurve := congrArg (fun named => named.thenFamily (cotensor.diagonal (Cube.constant value)))
      (constant_curve uniform left a)
    have diagonal := (cotensor.name_diagonal (Cube.identity U rank) (Cube.constant value)).trans
      ((congrArg cotensor.name (Cube.identity_thenMap (Cube.constant value))).trans (cotensor.constant_name value))
    exact original.trans (constantCurve.trans (diagonal.trans
      (congrArg value.thenFamily (constant_curve uniform next b)).symm))

end RelativeCotensor

namespace RankedRoof

variable {cotensor : NativeCotensor B rank} (uniform : MarkedCotensor cotensor) {source target : Model B}

def relativeRoof (roof : RankedRoof source target rank) : RankedRoof source target rank :=
  ⟨RelativeCotensor.model uniform roof.left roof.cover, RelativeCotensor.projection uniform roof.left roof.cover,
    (RelativeCotensor.chosen uniform roof.left roof.cover).property,
    (RelativeCotensor.evaluate uniform roof.left roof.cover).thenMap roof.right⟩

def ordinaryRefinement {a b : RankedRoof source target rank} (refinement : Refinement a b) :
    ConstantRefinement (relativeRoof uniform a) (relativeRoof uniform b) :=
  ⟨RelativeCotensor.map uniform a.cover b.cover refinement.value refinement.left,
    RelativeCotensor.map_projection uniform a.cover b.cover refinement.value refinement.left,
    (Cube.thenMap_assoc _ _ _).symm.trans
      ((congrArg (fun value => Cube.thenMap value b.right)
        (RelativeCotensor.map_evaluate uniform a.cover b.cover refinement.value refinement.left)).trans
        ((Cube.thenMap_assoc _ _ _).trans (congrArg (RelativeCotensor.evaluate uniform a.left a.cover).thenMap refinement.right)))⟩

/-- Replace a parametrized refinement by an ordinary refinement of its relative cotensor roof. -/
def ordinaryReplacement (source target : Model B) :
    Functor (category source target rank) (constantCategory source target rank) where
  obj := relativeRoof uniform
  map := ordinaryRefinement uniform
  map_id roof := ConstantRefinement.ext (RelativeCotensor.map_identity uniform roof.cover)
  map_comp {a b c} one two := ConstantRefinement.ext
    (RelativeCotensor.map_then uniform a.cover b.cover c.cover one.value two.value one.left two.left (one.thenMap two).left).symm

/-- Evaluation of relative cotensors is a natural parametrized refinement to the original roofs. -/
def evaluationTransformation (source target : Model B) :
    Transformation ((ordinaryReplacement uniform source target).comp (includeConstant source target rank))
      (Nerve.identity (category source target rank)) where
  component roof := by
    change Refinement (relativeRoof uniform roof) roof
    exact ⟨RelativeCotensor.evaluate uniform roof.left roof.cover,
      RelativeCotensor.evaluate_over uniform roof.left roof.cover, rfl⟩
  natural {a b} arrow := by
    apply Refinement.ext
    exact RelativeCotensor.map_evaluate uniform a.cover b.cover arrow.value arrow.left

/-- Constant naming is already an ordinary refinement and is natural for all constant refinements. -/
def constantTransformation (source target : Model B) :
    Transformation (Nerve.identity (constantCategory source target rank))
      ((includeConstant source target rank).comp (ordinaryReplacement uniform source target)) where
  component roof := by
    change ConstantRefinement roof (relativeRoof uniform roof)
    exact ⟨RelativeCotensor.constant uniform roof.left roof.cover,
      RelativeCotensor.constant_projection uniform roof.left roof.cover,
      (Cube.thenMap_assoc _ _ _).symm.trans
        ((congrArg (fun value => Cube.thenMap value roof.right) (RelativeCotensor.constant_evaluate uniform roof.left roof.cover)).trans
          (Cube.identity_thenMap roof.right))⟩
  natural {a b} arrow := by
    apply ConstantRefinement.ext
    exact (RelativeCotensor.map_constant uniform a.cover b.cover arrow.value arrow.left arrow.asParametric.left).symm

end RankedRoof

end
end NatCubical.Glue.Sections.SignatureNativeUniverseEnrichedRoofs
