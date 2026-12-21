import CubicalSignatureNativePointedRelativeCotensor

namespace NatCubical.Glue.Sections.SignatureNativePointedRankedRoofs

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePointedRoofs (Model Arrow Marked Roof roofs)
open SignatureNativePointedCotensors (StrictCube read name)
open SignatureNativeUniverseEnrichedRoofs (Cube)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Transformation)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

universe u

noncomputable section

variable {B : Context.{u}} {A C D E : Model B} {rank : Nat}

namespace StrictCube

theorem identity_thenMap (cube : StrictCube A C rank) :
    (StrictCube.constant (Arrow.id A) rank).thenMap cube = cube :=
  StrictCube.ext (Cube.identity_thenMap cube.value)

theorem thenMap_identity (cube : StrictCube A C rank) :
    cube.thenMap (StrictCube.constant (Arrow.id C) rank) = cube :=
  StrictCube.ext (Cube.thenMap_identity cube.value)

theorem thenMap_assoc (one : StrictCube A C rank) (two : StrictCube C D rank) (three : StrictCube D E rank) :
    (one.thenMap two).thenMap three = one.thenMap (two.thenMap three) :=
  StrictCube.ext (Cube.thenMap_assoc one.value two.value three.value)

theorem thenMap_restrict (one : StrictCube A C rank) (two : StrictCube C D rank)
    {degree : Nat} (sub : CubeSub rank degree) :
    (one.thenMap two).restrict sub = (one.restrict sub).thenMap (two.restrict sub) :=
  StrictCube.ext (Cube.thenMap_restrict one.value two.value sub)

theorem constant_restrict (arrow : Arrow A C) {degree : Nat} (sub : CubeSub rank degree) :
    (StrictCube.constant arrow rank).restrict sub = StrictCube.constant arrow degree :=
  StrictCube.ext (Cube.constant_restrict arrow.value sub)

theorem constant_thenMap (one : Arrow A C) (two : Arrow C D) :
    (StrictCube.constant one rank).thenMap (StrictCube.constant two rank) =
      StrictCube.constant (one.thenMap two) rank :=
  StrictCube.ext (Cube.constant_thenMap one.value two.value)

end StrictCube

/-- The left leg is fixed and the right leg is a whole strictly pointed cube. -/
structure RankedRoof (source target : Model B) (rank : Nat) where
  apex : Model B
  left : Arrow apex source
  cover : Marked left
  right : StrictCube apex target rank

namespace RankedRoof

variable {source target : Model B}

def restrict (roof : RankedRoof source target rank) {degree : Nat} (sub : CubeSub rank degree) :
    RankedRoof source target degree :=
  ⟨roof.apex, roof.left, roof.cover, roof.right.restrict sub⟩

structure Refinement (first next : RankedRoof source target rank) where
  value : StrictCube first.apex next.apex rank
  left : value.thenMap (StrictCube.constant next.left rank) = StrictCube.constant first.left rank
  right : value.thenMap next.right = first.right

theorem Refinement.ext {first next : RankedRoof source target rank} {a b : Refinement first next}
    (same : a.value = b.value) : a = b := by
  cases a
  cases b
  cases same
  rfl

def Refinement.thenMap {first middle last : RankedRoof source target rank}
    (one : Refinement first middle) (two : Refinement middle last) : Refinement first last :=
  ⟨one.value.thenMap two.value,
    (StrictCube.thenMap_assoc _ _ _).trans ((congrArg one.value.thenMap two.left).trans one.left),
    (StrictCube.thenMap_assoc _ _ _).trans ((congrArg one.value.thenMap two.right).trans one.right)⟩

def category (source target : Model B) (rank : Nat) : SortCategory.{u+1,u+1} where
  Obj := RankedRoof source target rank
  Hom := Refinement
  id := fun roof => Refinement.mk (StrictCube.constant (Arrow.id roof.apex) rank)
    (StrictCube.identity_thenMap _) (StrictCube.identity_thenMap _)
  thenDo := Refinement.thenMap
  id_then := fun _ => Refinement.ext (StrictCube.identity_thenMap _)
  then_id := fun _ => Refinement.ext (StrictCube.thenMap_identity _)
  assoc := fun _ _ _ => Refinement.ext (StrictCube.thenMap_assoc _ _ _)

def restrictFunctor (source target : Model B) {degree : Nat} (sub : CubeSub rank degree) :
    Functor (category source target rank) (category source target degree) where
  obj roof := roof.restrict sub
  map {first next} move := ⟨move.value.restrict sub,
    (congrArg (move.value.restrict sub).thenMap (StrictCube.constant_restrict next.left sub).symm).trans
      ((StrictCube.thenMap_restrict _ _ sub).symm.trans
        ((congrArg (fun cube => cube.restrict sub) move.left).trans (StrictCube.constant_restrict first.left sub))),
    (StrictCube.thenMap_restrict _ _ sub).symm.trans (congrArg (fun cube => cube.restrict sub) move.right)⟩
  map_id _ := Refinement.ext (StrictCube.constant_restrict _ sub)
  map_comp _ _ := Refinement.ext (StrictCube.thenMap_restrict _ _ sub)

structure ConstantRefinement (first next : RankedRoof source target rank) where
  value : Arrow first.apex next.apex
  left : value.thenMap next.left = first.left
  right : (StrictCube.constant value rank).thenMap next.right = first.right

theorem ConstantRefinement.ext {first next : RankedRoof source target rank} {a b : ConstantRefinement first next}
    (same : a.value = b.value) : a = b := by
  cases a
  cases b
  cases same
  rfl

def ConstantRefinement.parametric {first next : RankedRoof source target rank}
    (move : ConstantRefinement first next) : Refinement first next :=
  ⟨StrictCube.constant move.value rank,
    StrictCube.constant_thenMap move.value next.left |>.trans
      (congrArg (fun value => StrictCube.constant value rank) move.left),
    move.right⟩

def ConstantRefinement.thenMap {first middle last : RankedRoof source target rank}
    (one : ConstantRefinement first middle) (two : ConstantRefinement middle last) :
    ConstantRefinement first last :=
  ⟨one.value.thenMap two.value,
    (SignatureNativePointedRoofs.category B).assoc _ _ _ |>.trans
      ((congrArg one.value.thenMap two.left).trans one.left),
    (congrArg (fun cube => cube.thenMap last.right) (StrictCube.constant_thenMap one.value two.value).symm).trans
      ((StrictCube.thenMap_assoc _ _ _).trans ((congrArg (StrictCube.constant one.value rank).thenMap two.right).trans one.right))⟩

def constantCategory (source target : Model B) (rank : Nat) : SortCategory.{u+1,u+1} where
  Obj := RankedRoof source target rank
  Hom := ConstantRefinement
  id := fun roof => ConstantRefinement.mk (Arrow.id roof.apex)
    ((SignatureNativePointedRoofs.category B).id_then _) (StrictCube.identity_thenMap _)
  thenDo := ConstantRefinement.thenMap
  id_then := fun _ => ConstantRefinement.ext ((SignatureNativePointedRoofs.category B).id_then _)
  then_id := fun _ => ConstantRefinement.ext ((SignatureNativePointedRoofs.category B).then_id _)
  assoc := fun _ _ _ => ConstantRefinement.ext ((SignatureNativePointedRoofs.category B).assoc _ _ _)

def includeConstant (source target : Model B) (rank : Nat) :
    Functor (constantCategory source target rank) (category source target rank) where
  obj roof := roof
  map move := move.parametric
  map_id _ := rfl
  map_comp one two := Refinement.ext (StrictCube.constant_thenMap one.value two.value).symm

def constantOfOrdinary (source target : Model B) (rank : Nat) :
    Functor (roofs source target) (constantCategory source target rank) where
  obj roof := ⟨roof.apex, roof.left, roof.cover, StrictCube.constant roof.right rank⟩
  map move := ⟨move.value, move.left,
    (StrictCube.constant_thenMap _ _).trans (congrArg (fun arrow => StrictCube.constant arrow rank) move.right)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

section Naming

open SignatureNativePointedCotensors (model constantArrow read_name_strict name_read_strict)
open SignatureNativeUniverseRelativeCotensor (literalCotensor)

private theorem precompose_read (one : Arrow A C) (two : Arrow C (model D rank)) :
    read (one.thenMap two) = (StrictCube.constant one rank).thenMap (read two) :=
  StrictCube.ext ((literalCotensor B rank).read_precompose one.value two.value)

private theorem precompose_name (one : Arrow A C) (two : StrictCube C D rank) :
    name ((StrictCube.constant one rank).thenMap two) = one.thenMap (name two) := by
  rw [← name_read_strict (one.thenMap (name two)), precompose_read, read_name_strict]

/-- The strict pointed right cube becomes a strict map into the pointed cotensor. -/
def nameFunctor (source target : Model B) (rank : Nat) :
    Functor (constantCategory source target rank) (roofs source (model target rank)) where
  obj roof := ⟨roof.apex, roof.left, name roof.right, roof.cover⟩
  map move := ⟨move.value, move.left,
    (precompose_name move.value _).symm.trans (congrArg name move.right)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def readFunctor (source target : Model B) (rank : Nat) :
    Functor (roofs source (model target rank)) (constantCategory source target rank) where
  obj roof := ⟨roof.apex, roof.left, roof.cover, read roof.right⟩
  map move := ⟨move.value, move.left,
    (precompose_read move.value _).symm.trans (congrArg read move.right)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem namedRead (roof : Roof source (model target rank)) :
    (nameFunctor source target rank).obj ((readFunctor source target rank).obj roof) = roof := by
  cases roof with
  | mk apex left right cover =>
    exact congrArg (fun named => Cocycle.mk apex left named cover) (name_read_strict right)

theorem readNamed (roof : RankedRoof source target rank) :
    (readFunctor source target rank).obj ((nameFunctor source target rank).obj roof) = roof := by
  cases roof with
  | mk apex left cover right =>
    exact congrArg (fun cube => RankedRoof.mk apex left cover cube) (read_name_strict right)

theorem namedConstant (roof : Roof source target) :
    ((constantOfOrdinary source target rank).comp (nameFunctor source target rank)).obj roof =
      ⟨roof.apex, roof.left, roof.right.thenMap (constantArrow target rank), roof.cover⟩ := by
  apply congrArg (fun right => Cocycle.mk roof.apex roof.left right roof.cover)
  exact Arrow.ext ((literalCotensor B rank).constant_name roof.right.value)

end Naming

section Replacement

open SignatureNativePointedRelativeCotensor

def replacement (roof : RankedRoof source target rank) : RankedRoof source target rank :=
  ⟨model (rank := rank) roof.left roof.cover, projection _ _, projection_marked _ _,
    (evaluate roof.left roof.cover).thenMap roof.right⟩

def replaceRefinement {first next : RankedRoof source target rank} (move : Refinement first next) :
    ConstantRefinement first.replacement next.replacement :=
  ⟨map first.cover next.cover move.value move.left, map_projection first.cover next.cover move.value move.left,
    (StrictCube.thenMap_assoc _ _ _).symm.trans
      ((congrArg (fun cube => cube.thenMap next.right) (map_evaluate first.cover next.cover move.value move.left)).trans
        ((StrictCube.thenMap_assoc _ _ _).trans (congrArg (evaluate first.left first.cover).thenMap move.right)))⟩

def ordinaryReplacement (source target : Model B) (rank : Nat) :
    Functor (category source target rank) (constantCategory source target rank) where
  obj := replacement
  map := replaceRefinement
  map_id roof := ConstantRefinement.ext (map_identity roof.cover (StrictCube.identity_thenMap _))
  map_comp {a b c} one two := ConstantRefinement.ext
    (map_then a.cover b.cover c.cover one.value two.value one.left two.left (one.thenMap two).left).symm

def evaluationTransformation (source target : Model B) (rank : Nat) :
    Transformation ((ordinaryReplacement source target rank).comp (includeConstant source target rank))
      (Nerve.identity (category source target rank)) where
  component roof := by
    change Refinement roof.replacement roof
    exact ⟨evaluate roof.left roof.cover, evaluate_over roof.left roof.cover, rfl⟩
  natural {a b} move := by
    apply Refinement.ext
    exact map_evaluate a.cover b.cover move.value move.left

def constantTransformation (source target : Model B) (rank : Nat) :
    Transformation (Nerve.identity (constantCategory source target rank))
      ((includeConstant source target rank).comp (ordinaryReplacement source target rank)) where
  component roof := by
    change ConstantRefinement roof roof.replacement
    exact ⟨constant roof.left roof.cover, constant_projection roof.left roof.cover,
      (StrictCube.thenMap_assoc _ _ _).symm.trans
        ((congrArg (fun cube => cube.thenMap roof.right) (constant_evaluate roof.left roof.cover)).trans
          (StrictCube.identity_thenMap roof.right))⟩
  natural {a b} move := by
    apply ConstantRefinement.ext
    exact (map_constant a.cover b.cover move.value move.left move.parametric.left).symm

end Replacement
end RankedRoof
end
end NatCubical.Glue.Sections.SignatureNativePointedRankedRoofs
