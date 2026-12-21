import CubicalFibreExtensionPatching
import CubicalSignatureNativePointedEndpointFilling

namespace NatCubical.Glue.Sections.SignatureNativeGuardedCellFilling

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u u' v

section ParameterFace

variable {cof : Cofibrations} {S : Presheaf.{u}} (face : CofibrantParameterFace cof S)

/-- The actual truth locus, with its native generalized cubes. -/
def support : Face S := ⟨@face.Holds, face.stable⟩

abbrev faceContext : Presheaf.{u} := (support face).context

def inclusion : Map (faceContext face) S := ⟨Subtype.val, fun _ _ => rfl⟩

variable {U : Presheaf.{v}} (boundary : Map (faceContext face) U)

/-- The boundary on the representable cube named by one actual parameter. -/
def partialAt {d : Nat} (point : S.At d) : Partial U (face.extent point) where
  value sub active := boundary.apply ⟨S.restrict point sub, (face.restriction_holds point sub).mpr active⟩
  natural sub next active _after :=
    (boundary.natural ⟨S.restrict point sub, (face.restriction_holds point sub).mpr active⟩ next).trans
      (congrArg boundary.apply (Subtype.ext (S.compose point sub next)))
  congruent same _ _ := congrArg boundary.apply (Subtype.ext (S.congruent point same))

theorem partialAt_pull {d e : Nat} (point : S.At d) (sub : CubeSub d e) :
    HEq ((partialAt face boundary point).pull sub) (partialAt face boundary (S.restrict point sub)) :=
  Partial.values_heq (face.pull point sub) fun next _ _ =>
    congrArg boundary.apply (Subtype.ext (S.compose point sub next).symm)

variable {D : Presheaf.{v}} {f : Map U D} (r : Map S D)
  (agrees : boundary.thenMap f = (inclusion face).thenMap r)

include agrees in
theorem partialAt_over {d : Nat} (point : S.At d) :
    CubeLifting.OnCube f (r.apply point) (partialAt face boundary point) := by
  intro e sub active
  exact (congrArg (fun name : Map (faceContext face) D => name.apply (d := e) ⟨S.restrict point sub, (face.restriction_holds point sub).mpr active⟩)
    agrees).trans (r.natural point sub).symm

end ParameterFace

section Filling

variable {cof : Cofibrations} {S : Presheaf.{u}} {U D : Presheaf.{v}} {f : Map U D}
  (face : CofibrantParameterFace cof S) (uniform : UniformFillers (over := f) cof)
  (r : Map S D) (boundary : Map (faceContext face) U)
  (agrees : boundary.thenMap f = (inclusion face).thenMap r)

def fillAt {d : Nat} (point : S.At d) :
    CubeLifting.Fill f (r.apply point) (partialAt face boundary point) :=
  uniform.lifts (face.extent point) (face.allows point) (r.apply point) (partialAt face boundary point)
    (partialAt_over face boundary r agrees point)

private theorem lift_eq {d : Nat} {a b : D.At d} {first next : Extent d}
    {one : Partial U first} {two : Partial U next}
    (named : a = b) (faces : first = next) (data : HEq one two)
    (firstAllowed : cof.allows first) (nextAllowed : cof.allows next)
    (firstOver : CubeLifting.OnCube f a one) (nextOver : CubeLifting.OnCube f b two) :
    (uniform.lifts first firstAllowed a one firstOver).value =
      (uniform.lifts next nextAllowed b two nextOver).value := by
  cases named
  cases faces
  cases data
  rfl

include agrees in
private theorem pulled_over {d e : Nat} (point : S.At d) (sub : CubeSub d e) :
    CubeLifting.OnCube f (D.restrict (r.apply point) sub) ((partialAt face boundary point).pull sub) :=
  fun next active => (partialAt_over face boundary r agrees point (sub.thenDo next) active).trans
    (D.compose (r.apply point) sub next).symm

theorem fillAt_natural {d e : Nat} (point : S.At d) (sub : CubeSub d e) :
    U.restrict (fillAt face uniform r boundary agrees point).value sub =
      (fillAt face uniform r boundary agrees (S.restrict point sub)).value :=
  (uniform.natural (face.allows point) (r.apply point) (partialAt face boundary point)
    (partialAt_over face boundary r agrees point) sub (pulled_over face r boundary agrees point sub)).trans
      (lift_eq uniform (r.natural point sub) (face.pull point sub) (partialAt_pull face boundary point sub)
        (cof.pull (face.allows point) sub) (face.allows (S.restrict point sub))
        (pulled_over face r boundary agrees point sub) (partialAt_over face boundary r agrees (S.restrict point sub)))

/-- Use the original uniform lift to extend the actual natural boundary. -/
def extend : Map S U :=
  ⟨fun point => (fillAt face uniform r boundary agrees point).value, fillAt_natural face uniform r boundary agrees⟩

theorem extend_over : (extend face uniform r boundary agrees).thenMap f = r :=
  Map.equal_of_apply_eq fun point => (fillAt face uniform r boundary agrees point).over

/-- Agreement holds at every actual boundary probe, including mixed substitutions. -/
theorem extend_probe {d e : Nat} (point : S.At d) (sub : CubeSub d e) (active : (face.extent point).holds sub) :
    U.restrict ((extend face uniform r boundary agrees).apply point) sub =
      boundary.apply ⟨S.restrict point sub, (face.restriction_holds point sub).mpr active⟩ :=
  (fillAt face uniform r boundary agrees point).agrees sub active

theorem extend_on_face : (inclusion face).thenMap (extend face uniform r boundary agrees) = boundary := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (U.identity ((extend face uniform r boundary agrees).apply point.val)).symm.trans
    ((extend_probe face uniform r boundary agrees point.val CubeSub.identity point.property).trans
      (congrArg boundary.apply (Subtype.ext (S.identity point.val))))

end Filling

section Precomposition

variable {cof : Cofibrations} {S : Presheaf.{u}} {P : Presheaf.{u'}} (face : CofibrantParameterFace cof S)
  (change : Map P S)

def pullFace : CofibrantParameterFace cof P where
  extent point := face.extent (change.apply point)
  pull point sub := (face.pull (change.apply point) sub).trans (congrArg face.extent (change.natural point sub))
  allows point := face.allows (change.apply point)
  test point sub := face.test (change.apply point) sub

def pullInclusion : Map (faceContext (pullFace face change)) (faceContext face) :=
  (support face).contextMap change

theorem pullInclusion_commutes :
    (pullInclusion face change).thenMap (inclusion face) = (inclusion (pullFace face change)).thenMap change :=
  Map.equal_of_apply_eq fun _ => rfl

variable {U D : Presheaf.{v}} {f : Map U D} (r : Map S D)
  (boundary : Map (faceContext face) U)
  (agrees : boundary.thenMap f = (inclusion face).thenMap r)

def pullBoundary : Map (faceContext (pullFace face change)) U :=
  (pullInclusion face change).thenMap boundary

include agrees in
theorem pull_agrees : (pullBoundary face change boundary).thenMap f =
    (inclusion (pullFace face change)).thenMap (change.thenMap r) :=
  congrArg (pullInclusion face change).thenMap agrees

theorem partialAt_pullFace {d : Nat} (point : P.At d) :
    partialAt (pullFace face change) (pullBoundary face change boundary) point =
      partialAt face boundary (change.apply point) :=
  eq_of_heq (Partial.values_heq rfl fun sub _ _ =>
    congrArg boundary.apply (Subtype.ext (change.natural point sub).symm))

/-- The actual selected extensions agree strictly after precomposition. -/
theorem extend_pull (uniform : UniformFillers (over := f) cof) :
    change.thenMap (extend face uniform r boundary agrees) =
      extend (pullFace face change) uniform (change.thenMap r) (pullBoundary face change boundary)
        (pull_agrees face change r boundary agrees) :=
  Map.equal_of_apply_eq fun point =>
    lift_eq uniform rfl rfl (heq_of_eq (partialAt_pullFace face change boundary point).symm)
      (face.allows (change.apply point)) ((pullFace face change).allows point)
      (partialAt_over face boundary r agrees (change.apply point))
      (partialAt_over (pullFace face change) (pullBoundary face change boundary) (change.thenMap r)
        (pull_agrees face change r boundary agrees) point)

end Precomposition

section RelativePaths

open BrownMappingPaths (paths)
open BrownMappingPathFibration (RelativeEnds relativeEnds relativeEndsMap)
open SignatureNativePointedEndpointFilling (relativeEndsUniform)

variable {S : Presheaf.{u}} {U D : Presheaf.{v}} (f : Map U D)
  (line : NamedLine S D) (ends : Bool → Map S U)
  (fits : ∀ side, (ends side).thenMap f = line.endpoint side)

/-- A whole base line with both original chosen endpoint values. -/
def pathRequest : Map S (relativeEnds f) where
  apply point := ⟨line.value point, fun side => (ends side).apply point, fun side =>
    (congrArg (fun name => name.apply point) (fits side)).trans (line.end_at point side).symm⟩
  natural point sub := RelativeEnds.ext f (line.natural point sub) (funext fun side => (ends side).natural point sub)

variable (face : CofibrantParameterFace Cofibrations.original S) (uniform : UniformFillers (over := f) Cofibrations.original)
  (boundary : Map (faceContext face) (paths U))
  (agrees : boundary.thenMap (relativeEndsMap f) = (inclusion face).thenMap (pathRequest f line ends fits))

/-- Extend complete relative path values on the face while fixing both selected endpoints. -/
def extendPath : Map S (paths U) :=
  extend face (relativeEndsUniform f uniform) (pathRequest f line ends fits) boundary agrees

theorem extendPath_over : (extendPath f line ends fits face uniform boundary agrees).thenMap (relativeEndsMap f) =
    pathRequest f line ends fits :=
  extend_over face (relativeEndsUniform f uniform) (pathRequest f line ends fits) boundary agrees

theorem extendPath_on_face : (inclusion face).thenMap (extendPath f line ends fits face uniform boundary agrees) = boundary :=
  extend_on_face face (relativeEndsUniform f uniform) (pathRequest f line ends fits) boundary agrees

def extendLine : NamedLine S U where
  value := (extendPath f line ends fits face uniform boundary agrees).apply
  natural := (extendPath f line ends fits face uniform boundary agrees).natural
  endpoint := ends
  end_at {_d} point side := congrArg (fun name : Map S (relativeEnds f) => (name.apply point).point side)
    (extendPath_over f line ends fits face uniform boundary agrees)

theorem extendLine_path {d : Nat} (point : S.At d) :
    f.apply ((extendLine f line ends fits face uniform boundary agrees).value point) = line.value point :=
  congrArg (fun name : Map S (relativeEnds f) => (name.apply point).named)
    (extendPath_over f line ends fits face uniform boundary agrees)

private theorem line_ext {one two : NamedLine S D}
    (whole : @one.value = @two.value) (endpoints : one.endpoint = two.endpoint) : one = two := by
  cases one
  cases two
  cases whole
  cases endpoints
  rfl

theorem extendLine_projects : (extendLine f line ends fits face uniform boundary agrees).map f = line :=
  line_ext (funext fun _ => funext (extendLine_path f line ends fits face uniform boundary agrees)) (funext fits)

theorem extendLine_end (side : Bool) :
    (extendLine f line ends fits face uniform boundary agrees).endpoint side = ends side := rfl

theorem extendLine_probe {d e : Nat} (point : S.At d) (sub : CubeSub d e) (active : (face.extent point).holds sub) :
    U.restrict ((extendLine f line ends fits face uniform boundary agrees).value point) sub.lift =
      boundary.apply ⟨S.restrict point sub, (face.restriction_holds point sub).mpr active⟩ :=
  extend_probe face (relativeEndsUniform f uniform) (pathRequest f line ends fits) boundary agrees point sub active

end RelativePaths

end NatCubical.Glue.Sections.SignatureNativeGuardedCellFilling
