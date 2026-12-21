import CubicalSignatureNativeUniverseConstantRefinements

namespace NatCubical.Glue.Sections.SignatureNativeUniverseEnrichedRoofs

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow Marked)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Cocycle)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor Inverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

universe u

noncomputable section

variable {B : Context.{u}}

/-- Only the fixed-base currying data are needed to identify the intermediate roof category.
    The model is a native small fibrant family, and the parameter cube is unchanged by currying. -/
structure NativeCotensor (B : Context.{u}) (rank : Nat) where
  model : Model B → Model B
  read : ∀ {A C}, Arrow A (model C) → Cube A C rank
  name : ∀ {A C}, Cube A C rank → Arrow A (model C)
  read_name : ∀ {A C} (cube : Cube A C rank), read (name cube) = cube
  name_read : ∀ {A C} (arrow : Arrow A (model C)), name (read arrow) = arrow
  read_precompose : ∀ {A C D} (before : Arrow A C) (after : Arrow C (model D)),
    read (before.thenFamily after) = (Cube.constant before).thenMap (read after)

namespace NativeCotensor

variable {rank : Nat} (cotensor : NativeCotensor B rank) {A C D E : Model B}

theorem read_injective : Function.Injective (cotensor.read (A := A) (C := C)) := by
  intro a b same
  exact (cotensor.name_read a).symm.trans ((congrArg cotensor.name same).trans (cotensor.name_read b))

theorem name_precompose (before : Arrow A C) (after : Cube C D rank) :
    cotensor.name ((Cube.constant before).thenMap after) = before.thenFamily (cotensor.name after) := by
  apply cotensor.read_injective
  exact (cotensor.read_name _).trans ((congrArg (Cube.thenMap (Cube.constant before)) (cotensor.read_name after).symm).trans
    (cotensor.read_precompose before (cotensor.name after)).symm)

def constantArrow (C : Model B) : Arrow C (cotensor.model C) :=
  cotensor.name (Cube.identity C rank)

theorem constant_name (value : Arrow A C) :
    cotensor.name (Cube.constant value) = value.thenFamily (cotensor.constantArrow C) :=
  (congrArg cotensor.name (Cube.thenMap_identity (Cube.constant value)).symm).trans
    (cotensor.name_precompose value (Cube.identity C rank))

def evaluation (C : Model B) : Cube (cotensor.model C) C rank :=
  cotensor.read (FamilyMap.identityFamily (cotensor.model C).family.projection)

theorem read_evaluation (value : Arrow A (cotensor.model C)) :
    cotensor.read value = (Cube.constant value).thenMap (cotensor.evaluation C) :=
  (cotensor.read_precompose value (FamilyMap.identityFamily (cotensor.model C).family.projection))

/-- Apply a parametrized arrow to a function at the same parameter in every exterior position.
    This gives an ordinary arrow of the actual cotensors. -/
def diagonal (value : Cube A C rank) : Arrow (cotensor.model A) (cotensor.model C) :=
  cotensor.name ((cotensor.evaluation A).thenMap value)

theorem read_diagonal (name : Arrow E (cotensor.model A)) (value : Cube A C rank) :
    cotensor.read (name.thenFamily (cotensor.diagonal value)) = (cotensor.read name).thenMap value :=
  (cotensor.read_precompose name (cotensor.diagonal value)).trans
    ((congrArg (Cube.thenMap (Cube.constant name)) (cotensor.read_name _)).trans
      ((Cube.thenMap_assoc _ _ _).symm.trans
        (congrArg (fun before => Cube.thenMap before value) (cotensor.read_evaluation name).symm)))

theorem name_diagonal (a : Cube E A rank) (b : Cube A C rank) :
    (cotensor.name a).thenFamily (cotensor.diagonal b) = cotensor.name (a.thenMap b) := by
  apply cotensor.read_injective
  exact (cotensor.read_diagonal (cotensor.name a) b).trans
    ((congrArg (fun cube => Cube.thenMap cube b) (cotensor.read_name a)).trans (cotensor.read_name _).symm)

theorem diagonal_identity (C : Model B) :
    cotensor.diagonal (Cube.identity C rank) = FamilyMap.identityFamily (cotensor.model C).family.projection :=
  (congrArg cotensor.name (Cube.thenMap_identity (cotensor.evaluation C))).trans (cotensor.name_read _)

theorem diagonal_thenMap (a : Cube A C rank) (b : Cube C D rank) :
    (cotensor.diagonal a).thenFamily (cotensor.diagonal b) = cotensor.diagonal (a.thenMap b) :=
  (cotensor.name_diagonal _ b).trans (congrArg cotensor.name (Cube.thenMap_assoc _ _ _))

section Restriction

variable {degree : Nat} (smaller : NativeCotensor B degree)

def restrictArrow (C : Model B) (sub : CubeSub rank degree) : Arrow (cotensor.model C) (smaller.model C) :=
  smaller.name ((cotensor.evaluation C).restrict sub)

theorem read_restrictArrow (value : Arrow A (cotensor.model C)) (sub : CubeSub rank degree) :
    smaller.read (value.thenFamily (cotensor.restrictArrow smaller C sub)) =
      (cotensor.read value).restrict sub :=
  (smaller.read_precompose value _).trans
    ((congrArg (Cube.thenMap (Cube.constant value)) (smaller.read_name _)).trans
      ((Cube.thenMap_restrict (Cube.constant value) (cotensor.evaluation C) sub).symm.trans
        (congrArg (fun cube => Cube.restrict cube sub) (cotensor.read_evaluation value).symm)))

/-- Named diagonals carry the whole composition and commute strictly with every exterior substitution. -/
theorem diagonal_restrictArrow (value : Cube A C rank) (sub : CubeSub rank degree) :
    (cotensor.diagonal value).thenFamily (cotensor.restrictArrow smaller C sub) =
      (cotensor.restrictArrow smaller A sub).thenFamily (smaller.diagonal (value.restrict sub)) := by
  apply smaller.read_injective
  have left := (cotensor.read_restrictArrow smaller (cotensor.diagonal value) sub).trans
    ((congrArg (fun cube => Cube.restrict cube sub) (cotensor.read_name _)).trans
      (Cube.thenMap_restrict (cotensor.evaluation A) value sub))
  exact left.trans ((smaller.read_diagonal (cotensor.restrictArrow smaller A sub) (value.restrict sub)).trans
    (congrArg (fun cube => Cube.thenMap cube (value.restrict sub)) (smaller.read_name _))).symm

end Restriction

def nameRoof (value : RankedRoof A C rank) :
    Cocycle (D := SignatureNativeUniverseRoofs.category B) Marked A (cotensor.model C) :=
  ⟨value.apex, value.left, cotensor.name value.right, value.cover⟩

def readRoof (value : Cocycle (D := SignatureNativeUniverseRoofs.category B) Marked A (cotensor.model C)) :
    RankedRoof A C rank :=
  ⟨value.apex, value.left, value.cover, cotensor.read value.right⟩

theorem name_readRoof (value : Cocycle (D := SignatureNativeUniverseRoofs.category B) Marked A (cotensor.model C)) :
    cotensor.nameRoof (cotensor.readRoof value) = value := by
  cases value with
  | mk apex left right cover =>
    exact congrArg (fun mapped => Cocycle.mk apex left mapped cover) (cotensor.name_read right)

theorem read_nameRoof (value : RankedRoof A C rank) :
    cotensor.readRoof (cotensor.nameRoof value) = value := by
  cases value with
  | mk apex left cover right =>
    exact congrArg (RankedRoof.mk apex left cover) (cotensor.read_name right)

def nameRefinement {first next : RankedRoof A C rank} (arrow : RankedRoof.ConstantRefinement first next) :
    Cocycle.Refinement (D := SignatureNativeUniverseRoofs.category B) Marked (cotensor.nameRoof first) (cotensor.nameRoof next) :=
  ⟨arrow.value, arrow.left,
    (cotensor.name_precompose arrow.value next.right).symm.trans (congrArg cotensor.name arrow.right)⟩

def readRefinement {first next : Cocycle (D := SignatureNativeUniverseRoofs.category B) Marked A (cotensor.model C)}
    (arrow : Cocycle.Refinement (D := SignatureNativeUniverseRoofs.category B) Marked first next) :
    RankedRoof.ConstantRefinement (cotensor.readRoof first) (cotensor.readRoof next) :=
  ⟨arrow.value, arrow.left,
    (cotensor.read_precompose arrow.value next.right).symm.trans (congrArg cotensor.read arrow.right)⟩

def nameFunctor (A C : Model B) :
    Functor (RankedRoof.constantCategory A C rank) (SignatureNativeUniverseRoofs.roofs A (cotensor.model C)) where
  obj := cotensor.nameRoof
  map := cotensor.nameRefinement
  map_id _ := Cocycle.Refinement.ext (D := SignatureNativeUniverseRoofs.category B) (W := Marked) rfl
  map_comp _ _ := Cocycle.Refinement.ext (D := SignatureNativeUniverseRoofs.category B) (W := Marked) rfl

def readFunctor (A C : Model B) :
    Functor (SignatureNativeUniverseRoofs.roofs A (cotensor.model C)) (RankedRoof.constantCategory A C rank) where
  obj := cotensor.readRoof
  map := cotensor.readRefinement
  map_id _ := RankedRoof.ConstantRefinement.ext rfl
  map_comp _ _ := RankedRoof.ConstantRefinement.ext rfl

/-- Currying retains the original strict refinement maps in either round trip. -/
theorem read_nameRefinement {first next : RankedRoof A C rank} (arrow : RankedRoof.ConstantRefinement first next) :
    (cotensor.readRefinement (cotensor.nameRefinement arrow)).value = arrow.value := rfl

theorem name_readRefinement {first next : Cocycle (D := SignatureNativeUniverseRoofs.category B) Marked A (cotensor.model C)}
    (arrow : Cocycle.Refinement (D := SignatureNativeUniverseRoofs.category B) Marked first next) :
    (cotensor.nameRefinement (cotensor.readRefinement arrow)).value = arrow.value := rfl

end NativeCotensor

section RightComposition

variable {A C D : Model B}

def postcomposeRoofs (arrow : Arrow C D) :
    Functor (SignatureNativeUniverseRoofs.roofs A C) (SignatureNativeUniverseRoofs.roofs A D) where
  obj roof := ⟨roof.apex, roof.left, roof.right.thenFamily arrow, roof.cover⟩
  map {a b} refinement := ⟨refinement.value, refinement.left, by
    change refinement.value.thenFamily (b.right.thenFamily arrow) = a.right.thenFamily arrow
    exact (FamilyMap.equal_of_value_eq fun _ => rfl :
      refinement.value.thenFamily (b.right.thenFamily arrow) = (refinement.value.thenFamily b.right).thenFamily arrow).trans
        (congrArg (fun right => right.thenFamily arrow) refinement.right)⟩
  map_id _ := Cocycle.Refinement.ext (D := SignatureNativeUniverseRoofs.category B) (W := Marked) rfl
  map_comp _ _ := Cocycle.Refinement.ext (D := SignatureNativeUniverseRoofs.category B) (W := Marked) rfl

variable {rank : Nat} (cotensor : NativeCotensor B rank)

/-- Under exact currying, constant parametrization is right composition by the actual constant-map arrow. -/
theorem namedConstant (roof : Cocycle (D := SignatureNativeUniverseRoofs.category B) Marked A C) :
    ((RankedRoof.constantOfOrdinary A C rank).comp (cotensor.nameFunctor A C)).obj roof =
      (postcomposeRoofs (A := A) (cotensor.constantArrow C)).obj roof := by
  cases roof with
  | mk apex left right cover =>
    let rebuild (mapped : Arrow apex (cotensor.model C)) :
        Cocycle (D := SignatureNativeUniverseRoofs.category B) Marked A (cotensor.model C) :=
      ⟨apex,left,mapped,cover⟩
    exact congrArg rebuild (cotensor.constant_name right)

theorem namedConstant_arrow {first next : Cocycle (D := SignatureNativeUniverseRoofs.category B) Marked A C}
    (arrow : Cocycle.Refinement (D := SignatureNativeUniverseRoofs.category B) Marked first next) :
    (((RankedRoof.constantOfOrdinary A C rank).comp (cotensor.nameFunctor A C)).map arrow).value =
      ((postcomposeRoofs (A := A) (cotensor.constantArrow C)).map arrow).value := rfl

end RightComposition

section ClockEquivalence

variable {rank : Nat} (cotensor : NativeCotensor B rank) (target : Model B)
  (origin : Arrow (cotensor.model target) target)
  (split : (cotensor.constantArrow target).thenFamily origin = FamilyMap.identityFamily target.family.projection)
  (line : RelativeMapHomotopy (cotensor.model target).family.projection (cotensor.model target).family.projection)
  (lower : line.atEnd false = origin.thenFamily (cotensor.constantArrow target))
  (upper : line.atEnd true = FamilyMap.identityFamily (cotensor.model target).family.projection)

/-- The two actual clock contractions make the constant arrow an equivalence in the
    homotopy category of the native localization, without requiring it to be a marked leg. -/
def constantLocalizedInverse :
    Inverse (E := SignatureNativeUniverseRoofs.components B)
      ((SignatureNativeUniverseRoofs.includeGraphs B).map (cotensor.constantArrow target)) where
  inv := (SignatureNativeUniverseRoofs.includeGraphs B).map origin
  forward_inv :=
    ((SignatureNativeUniverseRoofs.includeGraphs B).map_comp _ _).symm.trans
      ((congrArg (SignatureNativeUniverseRoofs.includeGraphs B).map split).trans
        ((SignatureNativeUniverseRoofs.includeGraphs B).map_id target))
  inv_forward :=
    ((SignatureNativeUniverseRoofs.includeGraphs B).map_comp _ _).symm.trans
      ((congrArg (SignatureNativeUniverseRoofs.includeGraphs B).map lower.symm).trans
        ((SignatureNativeUniverseRoofs.graph_path line).trans
          ((congrArg (SignatureNativeUniverseRoofs.includeGraphs B).map upper).trans
            ((SignatureNativeUniverseRoofs.includeGraphs B).map_id (cotensor.model target)))))

end ClockEquivalence

end
end NatCubical.Glue.Sections.SignatureNativeUniverseEnrichedRoofs
