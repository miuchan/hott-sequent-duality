import CubicalSignatureNativePrefixEndpointPathNames
import CubicalSignatureNativePrefixEndpointMotionSubstitution

namespace NatCubical.Glue.Sections.SignatureNativePrefixEndpointNamingSubstitution

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Request Naming)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex includeFamily change_reads)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions reindexMotions_reads)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (applyPaths endpoint)
open BoundSides (CubeSub)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {A D : Shape P} (old : Endpoint D) (sub : Morphism A D) (motion : Motions old)
  (named : Naming old motion)

private abbrev pulled := reindex old sub
private abbrev read (X : C.Obj) := (includeFamily old sub X).value
private abbrev liftAt (X : C.Obj) := (old.family X).family.reindexLift (sub.map X)

private theorem reads_line {X Y : C.Obj} (f : C.Hom X Y) {d : Nat}
    (point : ((pulled old sub).family (P f).apex).family.total.At d) :
    (read old sub Y).apply ((reindexMotions old sub motion).value f |>.apply point) =
      (motion.value f).apply ((read old sub (P f).apex).apply point) :=
  congrArg (fun map => map.apply point) (reindexMotions_reads old sub motion f)

variable {X Y : C.Obj} (f : C.Hom X Y) {V : Context.{u}} (request : Request (pulled old sub) f V)

private def requestUp : Request old f V where
  base := request.base.thenMap (sub.map (P f).apex)
  cap := request.cap.thenMap (read old sub X)
  full := request.full.thenMap (applyPaths (read old sub Y))
  cap_over := by
    apply Map.equal_of_apply_eq
    intro d point
    exact ((includeFamily old sub X).over (request.cap.apply point)).trans
      ((congrArg (sub.map X).apply (congrArg (fun map => map.apply point) request.cap_over)).trans
        (congrArg (fun map => map.apply (request.base.apply point)) (sub.natural (P f).left).symm))
  full_over := by
    apply Map.equal_of_apply_eq
    intro d point
    exact ((includeFamily old sub Y).over (request.full.apply point)).trans
      ((congrArg (sub.map Y).apply (congrArg (fun map => map.apply point) request.full_over)).trans
        (congrArg (fun map => map.apply (request.base.apply point)) (sub.preserves f).symm))
  starts := by
    apply Map.equal_of_apply_eq
    intro d point
    exact ((read old sub Y).natural (request.full.apply point) (CubeSub.close false)).trans
      ((congrArg (read old sub Y).apply (congrArg (fun map => map.apply point) request.starts)).trans
        (congrArg (fun map => map.apply (request.cap.apply point)) (change_reads old sub f)))

private abbrev upperValue := named.value f (requestUp old sub f request)

private theorem fits {d : Nat} (point : V.At d) :
    (old.family (P f).apex).family.projection.apply ((upperValue old sub motion named f request).apply point) =
      (sub.map (P f).apex).apply (request.base.apply point) :=
  congrArg (fun map => map.apply point) (named.atBase f (requestUp old sub f request))

private def value : Map V ((pulled old sub).family (P f).apex).family.total :=
  liftMap (liftAt old sub (P f).apex) request.base (upperValue old sub motion named f request)
    (fits old sub motion named f request)

private theorem value_base {d : Nat} (point : V.At d) :
    (value old sub motion named f request |>.apply point).1 = request.base.apply point :=
  (liftAt old sub (P f).apex).lift_parameter _ _ (fits old sub motion named f request point)

private theorem value_read {d : Nat} (point : V.At d) :
    (read old sub (P f).apex).apply ((value old sub motion named f request).apply point) =
      (upperValue old sub motion named f request).apply point :=
  (liftAt old sub (P f).apex).lift_value _ _ (fits old sub motion named f request point)

private theorem value_cap :
    (value old sub motion named f request).thenMap ((pulled old sub).change (P f).left).value = request.cap := by
  apply Map.equal_of_apply_eq
  intro d point
  let apex := (value old sub motion named f request).apply point
  apply (liftAt old sub X).ext
  · exact (((pulled old sub).change (P f).left).over apex).trans
      ((congrArg (A.change (P f).left).apply (value_base old sub motion named f request point)).trans
        (congrArg (fun map => map.apply point) request.cap_over).symm)
  · exact (congrArg (fun map => map.apply apex) (change_reads old sub (P f).left)).trans
      ((congrArg (old.change (P f).left).value.apply (value_read old sub motion named f request point)).trans
        (congrArg (fun map => map.apply point) (named.atCap f (requestUp old sub f request))))

private theorem value_full :
    (value old sub motion named f request).thenMap ((reindexMotions old sub motion).value f) = request.full := by
  apply Map.equal_of_apply_eq
  intro d point
  let apex := (value old sub motion named f request).apply point
  apply (liftAt old sub Y).ext
  · exact (congrArg (fun map => map.apply apex) ((reindexMotions old sub motion).projects f)).trans
      ((congrArg (A.motion f).apply (value_base old sub motion named f request point)).trans
        (congrArg (fun map => map.apply point) request.full_over).symm)
  · exact (reads_line old sub motion f apex).trans
      ((congrArg (motion.value f).apply (value_read old sub motion named f request point)).trans
        (congrArg (fun map => map.apply point) (named.atFull f (requestUp old sub f request))))

/-- A compatible cap and full line over the new arity has a unique name.
    Pull back the name of its old observations along the actual substitution. -/
def naming : Naming (pulled old sub) (reindexMotions old sub motion) where
  value {_ _} f {_} request := value old sub motion named f request
  atBase {_ _} f {_} request := Map.equal_of_apply_eq (value_base old sub motion named f request)
  atCap {_ _} f {_} request := value_cap old sub motion named f request
  atFull {_ _} f {_} request := value_full old sub motion named f request
  ext {_ _} f {_ first next} bases caps lines := by
    apply (liftAt old sub (P f).apex).ext bases
    apply named.ext f
    · exact ((includeFamily old sub (P f).apex).over first).trans
        ((congrArg (sub.map (P f).apex).apply bases).trans ((includeFamily old sub (P f).apex).over next).symm)
    · exact (congrArg (fun map => map.apply first) (change_reads old sub (P f).left)).symm.trans
        ((congrArg (read old sub _).apply caps).trans
          (congrArg (fun map => map.apply next) (change_reads old sub (P f).left)))
    · exact (reads_line old sub motion f first).symm.trans
        ((congrArg (read old sub _).apply lines).trans (reads_line old sub motion f next))

/-- Reading the new name in the old evaluated display gives the
    input's original complete named request. -/
theorem naming_reads :
    ((naming old sub motion named).value f request).thenMap (read old sub (P f).apex) =
      upperValue old sub motion named f request :=
  Map.equal_of_apply_eq (value_read old sub motion named f request)

end
end NatCubical.Glue.Sections.SignatureNativePrefixEndpointNamingSubstitution
