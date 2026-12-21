import CubicalSignatureNativePrefixEndpointTotals
import CubicalSignatureNativePrefixSigmaEndpoints

namespace NatCubical.Glue.Sections.SignatureNativePrefixEndpointPathNames

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointPaths (ExactPaths interpretedArrow readSame)
open SignatureNativePrefixUniversePaths (apex left trajectory apex_ext line lifted sourceFamily readSource
  lowerCap lowerCap_over lowerCap_reads)
open SignatureNativePrefixEndpointTotals (Motions ofExact)
open SignatureNativePrefixSigmaEndpoints (pack)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureNativeMovingLowerPaths (nameMap_trajectory)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (paths applyPaths endpoint)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {D : Shape P} (entry : Endpoint D) {X Y : C.Obj} (f : C.Hom X Y)

/-- An actual map into the path data of the result family. The entire
    target cube, its source cap and original parameter are specified. -/
structure Request (A : Context.{u}) where
  base : Map A (D.space (P f).apex)
  cap : Map A (entry.family X).family.total
  full : Map A (paths (entry.family Y).family.total)
  cap_over : cap.thenMap (entry.family X).family.projection = base.thenMap (D.change (P f).left)
  full_over : full.thenMap (applyPaths (entry.family Y).family.projection) = base.thenMap (D.motion f)
  starts : full.thenMap (endpoint _ false) = cap.thenMap (entry.change f).value

/-- An output endpoint supports construction from complete path
    requests. Forward motions supply observations, and this packet
    expresses the independent converse and uniqueness. -/
structure Naming (motion : Motions entry) where
  value : ∀ {X Y} (f : C.Hom X Y) {A : Context.{u}}, Request entry f A →
    Map A (entry.family (P f).apex).family.total
  atBase : ∀ {X Y} (f : C.Hom X Y) {A : Context.{u}} (request : Request entry f A),
    (value f request).thenMap (entry.family (P f).apex).family.projection = request.base
  atCap : ∀ {X Y} (f : C.Hom X Y) {A : Context.{u}} (request : Request entry f A),
    (value f request).thenMap (entry.change (P f).left).value = request.cap
  atFull : ∀ {X Y} (f : C.Hom X Y) {A : Context.{u}} (request : Request entry f A),
    (value f request).thenMap (motion.value f) = request.full
  ext : ∀ {X Y} (f : C.Hom X Y) {d : Nat} {first next : (entry.family (P f).apex).family.total.At d},
    (entry.family (P f).apex).family.projection.apply first = (entry.family (P f).apex).family.projection.apply next →
    (entry.change (P f).left).value.apply first = (entry.change (P f).left).value.apply next →
    (motion.value f).apply first = (motion.value f).apply next → first = next

private theorem read_over {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (equal : F = G) :
    (readSame equal).thenMap F.family.projection = G.family.projection := by
  cases equal
  rfl

private theorem read_inverse {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (equal : F = G) :
    (readSame equal.symm).thenMap (readSame equal) = Map.identityMap _ := by
  cases equal
  rfl

section Exact

variable (exactPaths : ExactPaths entry) {A : Context.{u}} (request : Request entry f A)

private abbrev native := interpretedArrow entry f
private abbrev chosen := (entry.family X).family.reindexLift (D.change (P f).left)

private def stage : Map A (sourceFamily (native entry f)).family.total :=
  liftMap (chosen entry f) request.base request.cap
    (fun point => congrArg (fun map => map.apply point) request.cap_over)

private theorem stage_base {d : Nat} (point : A.At d) :
    (sourceFamily (native entry f)).family.projection.apply ((stage entry f request).apply point) = request.base.apply point :=
  (chosen entry f).lift_parameter _ _ (congrArg (fun map => map.apply point) request.cap_over)

private theorem stage_cap {d : Nat} (point : A.At d) :
    (readSource (native entry f)).apply ((stage entry f request).apply point) = request.cap.apply point :=
  (chosen entry f).lift_value _ _ (congrArg (fun map => map.apply point) request.cap_over)

private theorem line_over {d : Nat} (point : A.At d) :
    (request.full.apply point).1 = (line (native entry f)).line ((stage entry f request).apply point) :=
  (congrArg (fun map => map.apply point) request.full_over).trans
    (congrArg (D.motion f).apply (stage_base entry f request point)).symm

private theorem line_lower {d : Nat} (point : A.At d) :
    (endpoint (entry.family Y).family.total false).apply (request.full.apply point) =
      ((line (native entry f)).endInclude (entry.family Y) false).value.apply
        ((lowerCap (native entry f)).apply ((stage entry f request).apply point)) :=
  (congrArg (fun map => map.apply point) request.starts).trans
    ((congrArg (entry.change f).value.apply (stage_cap entry f request point)).symm.trans
      (lowerCap_reads (native entry f) ((stage entry f request).apply point)).symm)

private abbrev nameLine := SignatureNativeMovingLowerPaths.nameMap (line (native entry f)) (entry.family Y) (lowerCap (native entry f))
  (lowerCap_over (native entry f)) (stage entry f request) request.full (line_over entry f request) (line_lower entry f request)

private def actual : Map A (apex (native entry f)).total :=
  (nameLine entry f request).value.thenMap (pack (sourceFamily (native entry f)) (lifted (native entry f)))

private def choose : Map A (entry.family (P f).apex).family.total :=
  (actual entry f request).thenMap (readSame (exactPaths.family f).symm)

private theorem choose_base :
    (choose entry f exactPaths request).thenMap (entry.family (P f).apex).family.projection = request.base :=
  (congrArg (actual entry f request).thenMap (read_over (exactPaths.family f).symm)).trans
    (Map.equal_of_apply_eq (stage_base entry f request))

private theorem choose_cap :
    (choose entry f exactPaths request).thenMap (entry.change (P f).left).value = request.cap :=
  (congrArg (choose entry f exactPaths request).thenMap (exactPaths.lower f).symm).trans
    ((congrArg (fun map => ((actual entry f request).thenMap map).thenMap (left (native entry f)).value.value)
      (read_inverse (exactPaths.family f))).trans
      (Map.equal_of_apply_eq (stage_cap entry f request)))

private theorem choose_full :
    (choose entry f exactPaths request).thenMap ((ofExact entry exactPaths).value f) = request.full := by
  have stored : (actual entry f request).thenMap (trajectory (native entry f)) = request.full :=
    Map.equal_of_apply_eq fun point =>
      nameMap_trajectory (line (native entry f)) (entry.family Y) (lowerCap (native entry f))
        (lowerCap_over (native entry f)) (stage entry f request) request.full
        (line_over entry f request) (line_lower entry f request) point
  exact (congrArg (fun map => ((actual entry f request).thenMap map).thenMap (trajectory (native entry f)))
    (read_inverse (exactPaths.family f))).trans stored

end Exact

/-- The chosen actual native mapping path provides a whole naming and
    uniqueness principle for the endpoint's exact path data. -/
def ofExactPaths (exactPaths : ExactPaths entry) : Naming entry (ofExact entry exactPaths) where
  value {_X _Y} f {_A} request := choose entry f exactPaths request
  atBase {_X _Y} f {_A} request := choose_base entry f exactPaths request
  atCap {_X _Y} f {_A} request := choose_cap entry f exactPaths request
  atFull {_X _Y} f {_A} request := choose_full entry f exactPaths request
  ext {_X _Y} f {_d} {first next} atBase atCap atFull := by
    let read := readSame (exactPaths.family f)
    have same : read.apply first = read.apply next := by
      apply apex_ext (native entry f)
      · have observe := read_over (exactPaths.family f)
        exact (congrArg (fun map => map.apply first) observe).trans
          (atBase.trans (congrArg (fun map => map.apply next) observe).symm)
      · exact (congrArg (fun map => map.apply first) (exactPaths.lower f)).trans
          (atCap.trans (congrArg (fun map => map.apply next) (exactPaths.lower f)).symm)
      · exact atFull
    let restore := readSame (exactPaths.family f).symm
    have undo := read_inverse (exactPaths.family f).symm
    exact (congrArg (fun map => map.apply first) undo).symm.trans
      ((congrArg restore.apply same).trans (congrArg (fun map => map.apply next) undo))

end
end NatCubical.Glue.Sections.SignatureNativePrefixEndpointPathNames
