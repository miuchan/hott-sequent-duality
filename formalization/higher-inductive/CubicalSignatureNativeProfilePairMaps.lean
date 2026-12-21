import CubicalSignatureNativeFixedSpanMappingPaths
import CubicalSignatureNativeMarkedSpanReindexing

namespace NatCubical.Glue.Sections.SignatureNativeProfilePairMaps

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Arrow)
open SignatureNativeUniverseMappingPaths (paired leftPoint rightPoint)
open SignatureNativeFixedSpanMappingPaths (joined joined_left joined_right pair_ext)
open SignatureNativeRelativeMappingPathContraction (Path QuasiInverse)
open SignatureNativeMarkedSpanReindexing (endpointProjectionKan)

universe u
noncomputable section

variable {K : Context.{u}} {R A B C D E F : Fibrant.{u+1,u} K}

def first (A B : Fibrant.{u+1,u} K) : Arrow (paired A B) A :=
  ⟨leftPoint, fun _ => rfl⟩

def second (A B : Fibrant.{u+1,u} K) : Arrow (paired A B) B :=
  ⟨rightPoint, fun _ => rfl⟩

/-- Pair maps whose points have the same entire relative profile. -/
def pair (left : Arrow R A) (right : Arrow R B) : Arrow R (paired A B) where
  value := joined left right
  over point := (congrArg (fun map => (map.apply point).1) (joined_left left right)).trans (left.over point)

theorem pair_first (left : Arrow R A) (right : Arrow R B) :
    (pair left right).thenFamily (first A B) = left :=
  FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) (joined_left left right)

theorem pair_second (left : Arrow R A) (right : Arrow R B) :
    (pair left right).thenFamily (second A B) = right :=
  FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) (joined_right left right)

theorem hom_ext {left right : Arrow R (paired A B)}
    (lower : left.thenFamily (first A B) = right.thenFamily (first A B))
    (upper : left.thenFamily (second A B) = right.thenFamily (second A B)) : left = right :=
  FamilyMap.equal_of_value_eq fun point => pair_ext
    (congrArg (fun map => map.value.apply point) lower) (congrArg (fun map => map.value.apply point) upper)

theorem into_pair (name : Arrow R (paired A B)) :
    pair (name.thenFamily (first A B)) (name.thenFamily (second A B)) = name :=
  hom_ext (pair_first _ _) (pair_second _ _)

theorem pair_pre (move : Arrow R A) (left : Arrow A B) (right : Arrow A C) :
    move.thenFamily (pair left right) = pair (move.thenFamily left) (move.thenFamily right) :=
  hom_ext
    (((congrArg move.thenFamily (pair_first left right))).trans (pair_first _ _).symm)
    (((congrArg move.thenFamily (pair_second left right))).trans (pair_second _ _).symm)

def map (left : Arrow A C) (right : Arrow B D) : Arrow (paired A B) (paired C D) :=
  pair ((first A B).thenFamily left) ((second A B).thenFamily right)

theorem map_first (left : Arrow A C) (right : Arrow B D) :
    (map left right).thenFamily (first C D) = (first A B).thenFamily left :=
  pair_first _ _

theorem map_second (left : Arrow A C) (right : Arrow B D) :
    (map left right).thenFamily (second C D) = (second A B).thenFamily right :=
  pair_second _ _

theorem map_id (A B : Fibrant.{u+1,u} K) :
    map (FamilyMap.identityFamily A.family.projection) (FamilyMap.identityFamily B.family.projection) =
      FamilyMap.identityFamily (paired A B).family.projection :=
  into_pair (FamilyMap.identityFamily (paired A B).family.projection)

theorem map_comp (left₁ : Arrow A C) (right₁ : Arrow B D) (left₂ : Arrow C E) (right₂ : Arrow D F) :
    (map left₁ right₁).thenFamily (map left₂ right₂) = map (left₁.thenFamily left₂) (right₁.thenFamily right₂) :=
  hom_ext
    ((congrArg (map left₁ right₁).thenFamily (map_first left₂ right₂)).trans
      ((congrArg (fun move => move.thenFamily left₂) (map_first left₁ right₁)).trans
        (map_first (left₁.thenFamily left₂) (right₁.thenFamily right₂)).symm))
    ((congrArg (map left₁ right₁).thenFamily (map_second left₂ right₂)).trans
      ((congrArg (fun move => move.thenFamily right₂) (map_second left₁ right₁)).trans
        (map_second (left₁.thenFamily left₂) (right₁.thenFamily right₂)).symm))

def firstKan (A B : Fibrant.{u+1,u} K) : Kan Cofibrations.original (first A B).value :=
  endpointProjectionKan (fun | false => A | true => B) false

def secondKan (A B : Fibrant.{u+1,u} K) : Kan Cofibrations.original (second A B).value :=
  endpointProjectionKan (fun | false => A | true => B) true

private def cube {d : Nat} (a : A.family.total.At d) (b : B.family.total.At d) (atSame : b.1 = a.1) :
    (paired A B).family.total.At d :=
  let nested := (B.family.reindexLift A.family.projection).lift a b atSame
  ⟨nested.1.1, ⟨nested.1.2, nested.2⟩⟩

private theorem cube_first {d : Nat} (a : A.family.total.At d) (b : B.family.total.At d) (atSame : b.1 = a.1) :
    leftPoint.apply (cube a b atSame) = a := rfl

private theorem cube_second {d : Nat} (a : A.family.total.At d) (b : B.family.total.At d) (atSame : b.1 = a.1) :
    rightPoint.apply (cube a b atSame) = b :=
  (B.family.reindexLift A.family.projection).lift_value a b atSame

variable (left : RelativeMapHomotopy R.family.projection A.family.projection)
  (right : RelativeMapHomotopy R.family.projection B.family.projection)

private abbrev common {d : Nat} (point : R.family.total.At d) :=
  (right.lineAt point).trans (left.lineAt point).symm

private abbrev pairedCube {d : Nat} (point : R.family.total.At d) :=
  cube (left.line point) (right.line point) (common left right point)

private theorem motion_first {d : Nat} (point : R.family.total.At d) :
    leftPoint.apply (pairedCube left right point) = left.line point :=
  cube_first _ _ _

private theorem motion_second {d : Nat} (point : R.family.total.At d) :
    rightPoint.apply (pairedCube left right point) = right.line point :=
  cube_second _ _ _

/-- Pair both complete tracks at the same clock and profile. -/
def pairedMotion : RelativeMapHomotopy R.family.projection (paired A B).family.projection where
  line := pairedCube left right
  lineAt := left.lineAt
  natural point sub := pair_ext
    ((leftPoint.natural (pairedCube left right point) sub.lift).trans
      ((congrArg (fun old => A.family.total.restrict old sub.lift) (motion_first left right point)).trans
        ((left.natural point sub).trans (motion_first left right _).symm)))
    ((rightPoint.natural (pairedCube left right point) sub.lift).trans
      ((congrArg (fun old => B.family.total.restrict old sub.lift) (motion_second left right point)).trans
        ((right.natural point sub).trans (motion_second left right _).symm)))

theorem motion_end (side : Bool) :
    (pairedMotion left right).atEnd side = pair (left.atEnd side) (right.atEnd side) :=
  hom_ext
    ((FamilyMap.equal_of_value_eq fun point =>
      (leftPoint.natural (pairedCube left right point) (CubeSub.close side)).trans
        (congrArg (fun old => A.family.total.restrict old (CubeSub.close side)) (motion_first left right point))).trans
      (pair_first _ _).symm)
    ((FamilyMap.equal_of_value_eq fun point =>
      (rightPoint.natural (pairedCube left right point) (CubeSub.close side)).trans
        (congrArg (fun old => B.family.total.restrict old (CubeSub.close side)) (motion_second left right point))).trans
      (pair_second _ _).symm)

private theorem pair_congr {l l' : Arrow R A} {r r' : Arrow R B} (first : l = l') (second : r = r') :
    pair l r = pair l' r' := by
  cases first
  cases second
  rfl

def pairedPath {l₀ l₁ : Arrow R A} {r₀ r₁ : Arrow R B}
    (l : Path R.family.projection A.family.projection l₀.value l₁.value)
    (r : Path R.family.projection B.family.projection r₀.value r₁.value) :
    Path R.family.projection (paired A B).family.projection (pair l₀ r₀).value (pair l₁ r₁).value where
  whole := pairedMotion l.whole r.whole
  starts := congrArg FamilyMap.value ((motion_end l.whole r.whole false).trans
    (pair_congr
      (FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) l.starts)
      (FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) r.starts)))
  ends := congrArg FamilyMap.value ((motion_end l.whole r.whole true).trans
    (pair_congr
      (FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) l.ends)
      (FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) r.ends)))

private def mapPath {l₀ l₁ : Arrow A C} {r₀ r₁ : Arrow B D}
    (l : Path A.family.projection C.family.projection l₀.value l₁.value)
    (r : Path B.family.projection D.family.projection r₀.value r₁.value) :
    Path (paired A B).family.projection (paired C D).family.projection (map l₀ r₀).value (map l₁ r₁).value :=
  pairedPath (l.pre (first A B)) (r.pre (second A B))

/-- The paired endpoint map of two relative homotopy equivalences
    has a relative homotopy inverse on the actual paired family. -/
def mapInverse {left : Arrow A C} {right : Arrow B D} (l : QuasiInverse left) (r : QuasiInverse right) :
    QuasiInverse (map left right) :=
  let unit := mapPath l.unit r.unit
  let counit := mapPath l.counit r.counit
  ⟨map l.inverse r.inverse,
    ⟨unit.whole, unit.starts.trans (congrArg FamilyMap.value (map_comp left right l.inverse r.inverse)).symm,
      unit.ends.trans (congrArg FamilyMap.value (map_id A B))⟩,
    ⟨counit.whole, counit.starts.trans (congrArg FamilyMap.value (map_comp l.inverse r.inverse left right)).symm,
      counit.ends.trans (congrArg FamilyMap.value (map_id C D))⟩⟩

end
end NatCubical.Glue.Sections.SignatureNativeProfilePairMaps
