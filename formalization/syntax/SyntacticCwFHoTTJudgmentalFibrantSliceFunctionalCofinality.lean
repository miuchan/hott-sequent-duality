import SyntacticCwFHoTTJudgmentalFibrantSliceFunctionalPullbacks
import SyntacticCwFHoTTJudgmentalFibrantSliceFixedTargetPaths
import CubicalSignatureCocycleNerveInitiality
import CubicalSignatureMarkedComma

namespace SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice.FunctionalReplacement

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Transformation)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection
open NatCubical.Glue.Sections.SignatureCocycleNerveInitiality (Contraction constant)

variable {B : TelescopeContext} {X Y : Object B}
local infixr:70 " ≫ " => Arrow.thenMap

private theorem through {A C D E : Object B} (a : Arrow A C) {b : Arrow C D} {c : Arrow D E}
    {d : Arrow C E} (reads : b ≫ c = d) : (a ≫ b) ≫ c = a ≫ d :=
  ((category B).assoc _ _ _).trans (congrArg (a ≫ ·) reads)

private theorem fromPrefix {A C D E : Object B} {a : Arrow A C} {b : Arrow C D} (c : Arrow D E)
    {d : Arrow A D} (reads : a ≫ b = d) : a ≫ b ≫ c = d ≫ c :=
  ((category B).assoc _ _ _).symm.trans (congrArg (· ≫ c) reads)

noncomputable def newLeft (roof : WeakRoof X Y) : Arrow (factor (joint roof)).middle X :=
  (factor (joint roof)).endpoint ≫ Product.fst X Y

noncomputable def newRight (roof : WeakRoof X Y) : Arrow (factor (joint roof)).middle Y :=
  (factor (joint roof)).endpoint ≫ Product.snd X Y

theorem graph_left (roof : WeakRoof X Y) : (factor (joint roof)).incoming ≫ newLeft roof = roof.left :=
  (fromPrefix (Product.fst X Y) (factor (joint roof)).factors).trans (joint_left roof)

theorem graph_right (roof : WeakRoof X Y) : (factor (joint roof)).incoming ≫ newRight roof = roof.right :=
  (fromPrefix (Product.snd X Y) (factor (joint roof)).factors).trans (joint_right roof)

private theorem newLeftWeak (roof : WeakRoof X Y) : Weak (newLeft roof) := by
  have total : Weak ((factor (joint roof)).incoming ≫ newLeft roof) := by
    rw [graph_left]
    exact roof.cover
  exact (weak_two_of_three _ _).2.1 (factor (joint roof)).weak total

private noncomputable def newRoof (roof : WeakRoof X Y) : WeakRoof X Y :=
  ⟨(factor (joint roof)).middle, newLeft roof, newRight roof, newLeftWeak roof⟩

theorem newJoint (roof : WeakRoof X Y) : joint (newRoof roof) = (factor (joint roof)).endpoint :=
  Product.hom_ext (joint_left (newRoof roof)) (joint_right (newRoof roof))

/-- The actual slice graph factorization of the joint substitution
    gives a functional roof preserving both original endpoint legs. -/
noncomputable def replaceObject (roof : WeakRoof X Y) : FunctionalRoof X Y :=
  ⟨newRoof roof, by rw [newJoint]; exact (factor (joint roof)).display⟩

/-- A refinement preserves the held joint target and lifts by the
    exact original source-oriented path factorization. -/
noncomputable def replaceMove {first next : WeakRoof X Y} (move : (weakRoofs X Y).Hom first next) :
    (functionalRoofs X Y).Hom (replaceObject first) (replaceObject next) :=
  ⟨FixedTargetPaths.map move.value (joint_natural move),
    fromPrefix (Product.fst X Y) (FixedTargetPaths.map_endpoint move.value (joint_natural move)),
    fromPrefix (Product.snd X Y) (FixedTargetPaths.map_endpoint move.value (joint_natural move))⟩

variable (X Y)

/-- The original whole path in the held product supplies strict
    functoriality of the selected replacement. -/
noncomputable def replace : Functor (weakRoofs X Y) (functionalRoofs X Y) where
  obj := replaceObject
  map := replaceMove
  map_id roof := Cocycle.Refinement.ext (D := category B) (fun {_ _} f => Weak f)
    (FixedTargetPaths.map_id (joint roof))
  map_comp first next := Cocycle.Refinement.ext (D := category B) (fun {_ _} f => Weak f)
    (FixedTargetPaths.map_comp first.value next.value (joint_natural first) (joint_natural next))

noncomputable def weakUnit :
    Transformation (Nerve.identity (weakRoofs X Y)) ((replace X Y).comp (includeFunctional X Y)) where
  component roof := ⟨(factor (joint roof)).incoming, graph_left roof, graph_right roof⟩
  natural move := Cocycle.Refinement.ext (D := category B) (fun {_ _} f => Weak f)
    (FixedTargetPaths.incoming_natural move.value (joint_natural move))

noncomputable def functionalUnit :
    Transformation (Nerve.identity (functionalRoofs X Y)) ((includeFunctional X Y).comp (replace X Y)) where
  component roof := (weakUnit X Y).component roof.val
  natural move := (weakUnit X Y).natural move

namespace FunctionalComma

variable {X Y} (seed : WeakRoof X Y)

noncomputable abbrev comma := MarkedComma.category (includeFunctional X Y) seed

private noncomputable def overComparison (X Y : Object B) :
    Transformation (includeFunctional X Y) (((includeFunctional X Y).comp (replace X Y)).comp (includeFunctional X Y)) where
  component roof := (weakUnit X Y).component roof.val
  natural move := (weakUnit X Y).natural move

noncomputable def middle : Functor (comma seed) (comma seed) :=
  MarkedComma.replace (includeFunctional X Y) seed ((includeFunctional X Y).comp (replace X Y)) (overComparison X Y)

noncomputable def centre : (comma seed).Obj :=
  ⟨(replace X Y).obj seed, (weakUnit X Y).component seed⟩

noncomputable def fromOriginal : Transformation (Nerve.identity (comma seed)) (middle seed) where
  component point := ⟨(functionalUnit X Y).component point.model, rfl⟩
  natural move := Subtype.ext ((functionalUnit X Y).natural move.val)

noncomputable def fromCentre :
    Transformation (constant (comma seed) (comma seed) (centre seed)) (middle seed) where
  component point := ⟨(replace X Y).map point.route, ((weakUnit X Y).natural point.route).symm⟩
  natural {first next} move := by
    apply Subtype.ext
    have unitRead : (functionalRoofs X Y).thenDo ((functionalRoofs X Y).id (centre seed).model)
        ((replace X Y).map next.route) = (replace X Y).map next.route :=
      (functionalRoofs X Y).id_then _
    exact unitRead.trans ((congrArg (replace X Y).map move.property.symm).trans
      ((replace X Y).map_comp first.route move.val))

/-- The actual strict under-comma of any weak roof has an all-degree
    nerve contraction, with centre the chosen original joint replacement. -/
noncomputable def contraction : Contraction (comma seed) :=
  ⟨centre seed, .trans (.step (Nerve.transformationHomotopy (fromOriginal seed)))
    (.reverse (.step (Nerve.transformationHomotopy (fromCentre seed))))⟩

end FunctionalComma
end SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice.FunctionalReplacement
