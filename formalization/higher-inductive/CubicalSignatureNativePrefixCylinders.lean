import CubicalSignatureNativePrefixShapePullbacks
import CubicalSignatureNativeCodeLineGeometry
import CubicalSignatureRepresentableSeedCubes

namespace NatCubical.Glue.Sections.SignatureNativePrefixCylinders

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativeCodeLineGeometry (cylinderMap cylinder_endpoint cylinder_id cylinder_comp)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativePrefixShapePullbacks (AtPullback)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint applyPaths)
open OperationalHypercovers (Pullback)
open RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}

private abbrev RawClock := representable 1

abbrev Clock : Context.{u} := PrincipalMatching.DecodedConstructors.RepresentableSeedCubes.cubeParameters.{u+1} 1
variable (S : Shape P)

private def cylinderMotion {X Y : C.Obj} (f : C.Hom X Y) :
    Map (Cylinder (S.space (P f).apex)) (paths (Cylinder (S.space Y))) where
  apply point := ((S.motion f).apply point.1, RawClock.restrict point.2 CubeSub.weaken)
  natural point sub := Prod.ext ((S.motion f).natural point.1 sub)
    (restrict_weaken_lift RawClock point.2 sub)

/-- The native whole arity motion keeps the independent external clock
    fixed, with the literal code-line cylinder at every old model. -/
def cylinder : Shape P where
  space X := Cylinder (S.space X)
  change f := cylinderMap (S.change f)
  change_id X := (congrArg cylinderMap (S.change_id X)).trans (cylinder_id (S.space X))
  change_comp f g := (congrArg cylinderMap (S.change_comp f g)).trans (cylinder_comp (S.change f) (S.change g))
  motion := cylinderMotion S
  motion_lower f := Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply point.1) (S.motion_lower f))
    (restrict_weaken_close RawClock point.2 false)
  motion_upper f := Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply point.1) (S.motion_upper f))
    (restrict_weaken_close RawClock point.2 true)
  motion_graph f := Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply point.1) (S.motion_graph f)) rfl

def forget : Morphism (cylinder S) S where
  map X := SignatureAlgebraMapCubes.forget (S.space X) 1
  natural _ := Map.equal_of_apply_eq fun _ => rfl
  preserves _ := Map.equal_of_apply_eq fun _ => rfl

def clock : Morphism (cylinder S) (external P Clock) where
  map _ := ⟨fun point => ⟨point.2⟩, fun _ _ => rfl⟩
  natural _ := Map.equal_of_apply_eq fun _ => rfl
  preserves _ := Map.equal_of_apply_eq fun _ => rfl

/-- Either signed face is a whole-motion section of the old arity. -/
def signed (side : Bool) : Morphism S (cylinder S) where
  map X := endpointMap (S.space X) side
  natural f := cylinder_endpoint (S.change f) side
  preserves f := Map.equal_of_apply_eq fun point => Prod.ext rfl (by cases side <;> rfl)

theorem signed_forget (side : Bool) : (signed S side).thenMap (forget S) = Morphism.id S :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)

section Pullback

variable {U V W D : Context.{u}} {a : Map V D} {b : Map W D} {l : Map U V} {r : Map U W}
  (original : TotalPullback a b l r)

private abbrev Matching := (cylinderMap b).pullback (cylinderMap a)

private def readOld : Map (Matching (a := a) (b := b)) (b.pullback a) where
  apply point := ⟨(point.val.1.1, point.val.2.1), congrArg Prod.fst point.property⟩
  natural _ _ := rfl

private def rebuild : Map (Matching (a := a) (b := b)) (Cylinder U) where
  apply point := (original.unpack.apply (readOld.apply point), point.val.1.2)
  natural point sub := Prod.ext (original.unpack.natural (readOld.apply point) sub) rfl

/-- Pair the original arity probes and retain their one common clock in
    the actual presheaf pullback, with no new choice of arity. -/
def pullbackCylinder : TotalPullback (cylinderMap a) (cylinderMap b) (cylinderMap l) (cylinderMap r) where
  square := Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply point.1) original.square) rfl
  unpack := rebuild original
  unpack_left := Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply (readOld.apply point)) original.unpack_left) rfl
  unpack_right := Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply (readOld.apply point)) original.unpack_right)
    (congrArg Prod.snd point.property).symm
  unpack_pair point := Prod.ext (original.unpack_pair point.1) rfl

theorem pullback_clock_left {d : Nat} (point : (Matching (a := a) (b := b)).At d) :
    ((pullbackCylinder original).unpack.apply point).2 = point.val.1.2 := rfl

theorem pullback_clock_right {d : Nat} (point : (Matching (a := a) (b := b)).At d) :
    ((pullbackCylinder original).unpack.apply point).2 = point.val.2.2 :=
  (congrArg Prod.snd point.property).symm

end Pullback

/-- The evaluated cylinder inherits the actual chosen pullback comparison
    of its input shape, at arbitrary earlier prefixes. -/
def cylinder_pullback {X Y Z : C.Obj} {a : C.Hom X Z} {b : C.Hom Y Z}
    (cone : Pullback a b) (original : AtPullback S cone) : AtPullback (cylinder S) cone :=
  pullbackCylinder original

end
end NatCubical.Glue.Sections.SignatureNativePrefixCylinders
