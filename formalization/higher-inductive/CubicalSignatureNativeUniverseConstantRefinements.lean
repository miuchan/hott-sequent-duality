import CubicalSignatureNativeUniverseRoofNerveComparison

namespace NatCubical.Glue.Sections.SignatureNativeUniverseEnrichedRoofs

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow Marked)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Cocycle)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

universe u

noncomputable section

variable {B : Context.{u}} {source target : Model B} {rank : Nat}

namespace RankedRoof

/-- The intermediate roof category has the same whole right-map cubes as the parametrized category,
    with ordinary refinements that preserve all exterior values simultaneously. -/
structure ConstantRefinement (first next : RankedRoof source target rank) where
  value : Arrow first.apex next.apex
  left : value.thenFamily next.left = first.left
  right : (Cube.constant value).thenMap next.right = first.right

namespace ConstantRefinement

variable {first next last : RankedRoof source target rank}

theorem ext {a b : ConstantRefinement first next} (same : a.value = b.value) : a = b := by
  cases a
  cases b
  cases same
  rfl

def identity (roof : RankedRoof source target rank) : ConstantRefinement roof roof :=
  ⟨FamilyMap.identityFamily roof.apex.family.projection, FamilyMap.equal_of_value_eq fun _ => rfl,
    Cube.identity_thenMap roof.right⟩

def thenMap (one : ConstantRefinement first next) (two : ConstantRefinement next last) : ConstantRefinement first last :=
  ⟨one.value.thenFamily two.value,
    (FamilyMap.equal_of_value_eq fun _ => rfl : (one.value.thenFamily two.value).thenFamily last.left =
      one.value.thenFamily (two.value.thenFamily last.left)).trans
        ((congrArg one.value.thenFamily two.left).trans one.left),
    (congrArg (fun cube => Cube.thenMap cube last.right) (Cube.constant_thenMap one.value two.value).symm).trans
      ((Cube.thenMap_assoc _ _ _).trans ((congrArg (Cube.thenMap (Cube.constant one.value)) two.right).trans one.right))⟩

def restrict (arrow : ConstantRefinement first next) {degree : Nat} (sub : CubeSub rank degree) :
    ConstantRefinement (first.restrict sub) (next.restrict sub) :=
  ⟨arrow.value, arrow.left,
    (Cube.thenMap_restrict _ _ sub).symm.trans (congrArg (fun name => Cube.restrict name sub) arrow.right)⟩

def asParametric (arrow : ConstantRefinement first next) : Refinement first next :=
  ⟨Cube.constant arrow.value,
    (Cube.constant_thenMap _ _).trans (congrArg Cube.constant arrow.left), arrow.right⟩

end ConstantRefinement

def constantCategory (source target : Model B) (rank : Nat) : SortCategory where
  Obj := RankedRoof source target rank
  Hom := ConstantRefinement
  id := ConstantRefinement.identity
  thenDo := ConstantRefinement.thenMap
  id_then _ := ConstantRefinement.ext (FamilyMap.equal_of_value_eq fun _ => rfl)
  then_id _ := ConstantRefinement.ext (FamilyMap.equal_of_value_eq fun _ => rfl)
  assoc _ _ _ := ConstantRefinement.ext (FamilyMap.equal_of_value_eq fun _ => rfl)

def restrictConstant (source target : Model B) {degree : Nat} (sub : CubeSub rank degree) :
    Functor (constantCategory source target rank) (constantCategory source target degree) where
  obj roof := roof.restrict sub
  map arrow := arrow.restrict sub
  map_id _ := ConstantRefinement.ext rfl
  map_comp _ _ := ConstantRefinement.ext rfl

def includeConstant (source target : Model B) (rank : Nat) :
    Functor (constantCategory source target rank) (category source target rank) where
  obj roof := roof
  map arrow := arrow.asParametric
  map_id _ := Refinement.ext rfl
  map_comp one two := Refinement.ext (Cube.constant_thenMap one.value two.value).symm

def constantOfOrdinary (source target : Model B) (rank : Nat) :
    Functor (SignatureNativeUniverseRoofs.roofs source target) (constantCategory source target rank) where
  obj roof := ⟨roof.apex, roof.left, roof.cover, Cube.constant roof.right⟩
  map arrow := ⟨arrow.value, arrow.left, (Cube.constant_thenMap _ _).trans (congrArg Cube.constant arrow.right)⟩
  map_id _ := ConstantRefinement.ext rfl
  map_comp _ _ := ConstantRefinement.ext rfl

theorem constantSimplex_ext {m : Nat} {a b : Nerve.Simplex (constantCategory source target rank) m}
    (objects : a.obj = b.obj)
    (arrows : ∀ {first next} (edge : (Nerve.ordinal m).Hom first next), HEq (a.map edge).value (b.map edge).value) :
    a = b := by
  cases a with
  | mk firstObj firstMap firstId firstComp =>
    cases b with
    | mk nextObj nextMap nextId nextComp =>
      cases objects
      have maps : @firstMap = @nextMap := by
        funext first next edge
        exact ConstantRefinement.ext (eq_of_heq (arrows edge))
      cases maps
      rfl

end RankedRoof

def constantRefinementNerve (source target : Model B) (m : Nat) : Presheaf.{u+1} where
  At rank := Nerve.Simplex (RankedRoof.constantCategory source target rank) m
  restrict value sub := Nerve.map (RankedRoof.restrictConstant source target sub) value
  identity value := by
    apply RankedRoof.constantSimplex_ext
    · funext position
      exact (value.obj position).restrict_id
    · intros
      rfl
  compose value one two := by
    apply RankedRoof.constantSimplex_ext
    · funext position
      exact (value.obj position).restrict_compose one two
    · intros
      rfl
  congruent := by
    intro d e value one two same
    apply RankedRoof.constantSimplex_ext
    · funext position
      exact (value.obj position).restrict_congruent same
    · intros
      rfl

def ordinaryNerveConstant (source target : Model B) (m : Nat) : Presheaf.{u+1} where
  At _ := Nerve.Simplex (SignatureNativeUniverseRoofs.roofs source target) m
  restrict value _ := value
  identity _ := rfl
  compose _ _ _ := rfl
  congruent _ _ _ _ := rfl

def ordinaryToConstantNerve (source target : Model B) (m : Nat) :
    Map (ordinaryNerveConstant source target m) (constantRefinementNerve source target m) where
  apply {rank} value := Nerve.map (RankedRoof.constantOfOrdinary source target rank) value
  natural _ _ := rfl

def includeConstantNerve (source target : Model B) (m : Nat) :
    Map (constantRefinementNerve source target m) (rankedNerve source target m) where
  apply {rank} value := Nerve.map (RankedRoof.includeConstant source target rank) value
  natural _ _ := rfl

theorem ordinaryToConstant_ordinal {a b : Nat} (value : (ordinaryNerveConstant source target b).At rank)
    (shape : Nerve.OrdinalMap a b) :
    (ordinaryToConstantNerve source target a).apply (Nerve.restrict value shape) =
      Nerve.restrict ((ordinaryToConstantNerve source target b).apply value) shape := rfl

theorem includeConstant_ordinal {a b : Nat} (value : (constantRefinementNerve source target b).At rank)
    (shape : Nerve.OrdinalMap a b) :
    (includeConstantNerve source target a).apply (Nerve.restrict value shape) =
      Nerve.restrict ((includeConstantNerve source target b).apply value) shape := rfl

end
end NatCubical.Glue.Sections.SignatureNativeUniverseEnrichedRoofs
