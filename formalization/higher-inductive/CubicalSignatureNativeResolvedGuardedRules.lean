import CubicalSignatureNativePrescribedResolutionPullbacks
import CubicalSignatureNativeMixedPrefixes

namespace NatCubical.Glue.Sections.SignatureNativeResolvedGuardedRules

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external indices totals projection)
open SignatureNativePrefixRuleCompilation (guardShape guardInclusion compile pathEvaluation)
open SignatureNativePrefixSharedResolutions (Resolution combine)
open SignatureNativePrescribedResolutions (Prescribed)
open SignatureNativeGuardedCellModels (Rule Model Arrow category)
open SignatureNativeGuardedPrefixPaths (extendPaths)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixResolutionDescent (Guard Cover LocalAssignment GlobalAssignment FaceShape enter)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)

universe u x y z

noncomputable section

variable {B K : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} {resolution : Resolution S} {parameter : Morphism S (external P K)}
  {face : Guard K} (chosen : Prescribed resolution parameter face)

abbrev parameterOn := chosen.refine.toArgument.thenMap parameter

abbrev resolvedGuard := guardShape chosen.arity (parameterOn chosen) face

/-- Forget the selected filler in the guard, keeping the original parameter. -/
def originalGuard : Morphism (resolvedGuard chosen) (guardShape S parameter face) where
  map X := ⟨fun point => ⟨(chosen.refine.toArgument.map X).apply point.val, point.property⟩,
    fun point sub => Subtype.ext ((chosen.refine.toArgument.map X).natural point.val sub)⟩
  natural f := Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun map => map.apply point.val) (chosen.refine.toArgument.natural f))
  preserves f := Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun map => map.apply point.val) (chosen.refine.toArgument.preserves f))

theorem guard_over : (originalGuard chosen).thenMap (guardInclusion S parameter face) =
    (guardInclusion chosen.arity (parameterOn chosen) face).thenMap chosen.refine.toArgument :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)

/-- The only read possible on a prescribed point is the original guarded value. -/
theorem guard_value : (guardInclusion chosen.arity (parameterOn chosen) face).thenMap chosen.inclusion =
    (originalGuard chosen).thenMap chosen.value :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun point => chosen.reads point.val point.property)

/-- The original guard is identified strictly with the refined guard.
Its lift uses the written guarded assignment. -/
def pinnedGuard : Morphism (guardShape S parameter face) (resolvedGuard chosen) where
  map X := ⟨fun point => ⟨(chosen.pinned.map X).apply point, by
    have reads := congrArg (fun (map : Morphism (guardShape S parameter face) S) => (map.map X).apply point) chosen.pinned_over
    exact (congrArg (fun cube => face.Holds ((parameter.map X).apply cube)) reads).mpr point.property⟩,
    fun point sub => Subtype.ext ((chosen.pinned.map X).natural point sub)⟩
  natural f := Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun map => map.apply point) (chosen.pinned.natural f))
  preserves f := Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun map => map.apply point) (chosen.pinned.preserves f))

theorem pinnedGuard_original : (pinnedGuard chosen).thenMap (originalGuard chosen) = Morphism.id _ :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun map => (map.map X).apply point) chosen.pinned_over))

theorem original_pinnedGuard : (originalGuard chosen).thenMap (pinnedGuard chosen) = Morphism.id _ :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun point => Subtype.ext (Subtype.ext
    (chosen.reads point.val point.property).symm))

section Compile

variable (index : Morphism S (indices P)) (read : Morphism resolution.arity (totals P))
  (typed : read.thenMap (projection P) = resolution.toArgument.thenMap index)

abbrev indexOn := chosen.refine.toArgument.thenMap index

abbrev boundary := ((originalGuard chosen).thenMap chosen.value).thenMap read

theorem boundary_reads : (guardInclusion chosen.arity (parameterOn chosen) face).thenMap (chosen.inclusion.thenMap read) =
    boundary chosen read :=
  congrArg (fun map => map.thenMap read) (guard_value chosen)

theorem boundary_original : (pinnedGuard chosen).thenMap (boundary chosen read) = chosen.value.thenMap read :=
  congrArg (fun map => (map.thenMap chosen.value).thenMap read) (pinnedGuard_original chosen)

include typed in
theorem boundary_over : (boundary chosen read).thenMap (projection P) =
    (guardInclusion chosen.arity (parameterOn chosen) face).thenMap (indexOn chosen index) :=
  (congrArg ((originalGuard chosen).thenMap chosen.value).thenMap typed).trans
    ((congrArg (fun map => ((originalGuard chosen).thenMap map).thenMap index) chosen.over).trans
      (congrArg (fun map => map.thenMap index) (guard_over chosen)))

/-- Install a native guarded rule on all resolutions respecting the
written face data. The result index is the original computed index. -/
def rule : Rule carrier :=
  compile chosen.arity (parameterOn chosen) face (indexOn chosen index) (boundary chosen read)
    (fun X => congrArg (fun map => map.map X) (boundary_over chosen index read typed))

def motion {X Y : C.Obj} (f : C.Hom X Y) : SignatureNativeGuardedPrefixPaths.Evaluation (rule chosen index read typed) (P f) :=
  pathEvaluation chosen.arity (parameterOn chosen) face f (indexOn chosen index) (boundary chosen read)
    (fun X => congrArg (fun map => map.map X) (boundary_over chosen index read typed))

def model (X : C.Obj) : Model (rule chosen index read typed) where
  old := X
  value := ((chosen.inclusion.thenMap read).map X)
  over := congrArg (fun map => (chosen.inclusion.thenMap map).map X) typed
  onBoundary := congrArg (fun map => map.map X) (boundary_reads chosen read)

def realization : Functor C (category (rule chosen index read typed)) where
  obj := model chosen index read typed
  map f := ⟨f, (chosen.inclusion.thenMap read).natural f⟩
  map_id _ := Arrow.ext rfl
  map_comp _ _ := Arrow.ext rfl

/-- Adjoining the witnessed rule retains literally the old model and all of its maps. -/
theorem realization_forget :
    (realization chosen index read typed).comp (SignatureNativeGuardedCellModels.forget (rule chosen index read typed)) =
    RoofNerves.Nerve.identity C :=
  Functor.ext rfl (heq_of_eq rfl)

end Compile

section Install

variable (old : Prefix B) {L : Shape old.paths} {resolved : Resolution L}
  {coordinates : Morphism L (external old.paths K)} {guard : Guard K}
  (original : Prescribed resolved coordinates guard) (index : Morphism L (indices old.paths))
  (value : Morphism resolved.arity (totals old.paths))
  (typed : value.thenMap (projection old.paths) = resolved.toArgument.thenMap index)

/-- The next actual prefix has the inherited marked pullbacks and
mapping paths supplied by the guarded-prefix construction. -/
def install : Prefix B := old.guard (rule original index value typed) (motion original index value typed)

end Install

section Cover

open SignatureNativePrefixSharedResolutions (projection)

variable {I : Type z} {full : Guard K} {faces : I → Guard K} (cover : Cover full faces)
  (inputs : List (Resolution S)) (assignments : ∀ i, LocalAssignment parameter inputs (faces := faces) i)
  (assembled : GlobalAssignment parameter cover inputs assignments)

/-- A single constraint incorporates all compatible original face-local
reads, including repeated uses of retained fillers. -/
def prescribeCover : Prescribed (combine inputs) parameter full := ⟨assembled.value, assembled.original⟩

theorem cover_reads (i : I) (position : Fin inputs.length) :
    (((enter parameter cover i).thenMap (prescribeCover cover inputs assignments assembled).pinned).thenMap
      (prescribeCover cover inputs assignments assembled).inclusion).thenMap (projection inputs position) =
      (assignments i).component position :=
  (congrArg (fun map => ((enter parameter cover i).thenMap map).thenMap (projection inputs position))
    (prescribeCover cover inputs assignments assembled).pinned_reads).trans (assembled.reads i position)

end Cover

end
end NatCubical.Glue.Sections.SignatureNativeResolvedGuardedRules
