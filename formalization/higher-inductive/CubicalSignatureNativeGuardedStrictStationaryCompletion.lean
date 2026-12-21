import CubicalSignatureNativeGuardedChoiceProjection

namespace NatCubical.Glue.Sections.SignatureNativeGuardedStrictStationaryCompletion

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixGuardedEndpoints (Rule Model Arrow GuardedRoof forgetRoof roofFunctor diagram hypercovers)
open SignatureNativeGuardedChoiceProjection (Strict stationaryFunctor compareStationary total ordinal)
open SignatureNativeGuardedChoiceNerve (name read read_name)
open SignatureNativeGuardedFixedTargetCompletion (stationary)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor Transformation)
open RoofNerves

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} (source target : Model rule)
  (base : old.Supported D) (support : EndpointSupport old entry) (names : Naming entry motion)

private abbrev mark {X Y : Model rule} (f : Arrow X Y) := old.Marked f.old
private abbrev guardedPath := diagram names (Arrow.id target)
private abbrev covered := old.leftMarked (old.models.id target.old)

/-- Complete the right leg of an actual strict guarded roof using its
    guarded target's path and the original guarded marked pullback. Its
    transported field is retained, even if many fields lie over its old
    apex. No deterministic choice on the older roof is made. -/
def complete : Functor (Strict source target) (Strict source target) :=
  SignatureMarkedRoofPathCompletion.complete mark (hypercovers base support)
    (guardedPath target names).left (guardedPath target names).right (covered target) source

def unit : Transformation (Nerve.identity (Strict source target)) (complete source target base support names) :=
  SignatureMarkedRoofPathCompletion.unit mark (hypercovers base support)
    (guardedPath target names).left (guardedPath target names).right (covered target) source
    (guardedPath target names).graph (guardedPath target names).graph_left (guardedPath target names).graph_right

/-- On forgetting the actual guarded field, completion becomes exactly
    the original stationary functor on old roofs and old refinements. -/
theorem overStationary : (complete source target base support names).comp (roofFunctor source target) =
    (roofFunctor source target).comp (stationaryFunctor source target) :=
  Functor.ext_pointwise (fun _ => rfl) (fun _ => HEq.rfl)

/-- The strict graph also reads back to the original stationary graph
    literally, retaining both original triangles. -/
theorem graph_earlier (roof : GuardedRoof source target) :
    (roofFunctor source target).map ((unit source target base support names).component roof) =
      (compareStationary source target).component (forgetRoof source target roof) :=
  Cocycle.Refinement.ext old.Marked rfl

/-- The old graph is split by the actual first pullback projection. -/
theorem graph_split (roof : GuardedRoof source target) :
    ∃ back : old.models.Hom ((complete source target base support names).obj roof).apex.old roof.apex.old,
    old.models.thenDo ((unit source target base support names).component roof).value.old back = old.models.id roof.apex.old := by
  let path := old.paths (old.models.id target.old)
  let pullback := SignatureMarkedRoofTargetChange.pullback old.Marked old.hypercovers path.left
    (covered target) (forgetRoof source target roof)
  refine ⟨pullback.left, ?_⟩
  exact SignatureMarkedRoofPathCompletion.graph_left old.Marked old.hypercovers path.left (covered target)
    source.old path.graph path.graph_left (forgetRoof source target roof)

private abbrev Completed := total (stationaryFunctor source target)

/-- Every simplex of actual strict guarded roofs lifts into the
    synchronized stationary comparison at exterior rank zero, by
    completing its original fields and refinements. -/
def liftStrict {length : Nat} (simplex : Nerve.Simplex (Strict source target) length) :
    (Completed source target length).At 0 :=
  ⟨Nerve.map (roofFunctor source target) simplex,
    ⟨Nerve.map (name (source := source) (target := target)) (Nerve.map (complete source target base support names) simplex),
      congrArg (fun map => Nerve.map map simplex) (overStationary source target base support names)⟩⟩

def readStrict {length : Nat} (lifted : (Completed source target length).At 0) :
    Nerve.Simplex (Strict source target) length := Nerve.map read lifted.2.val

theorem liftStrict_ordinal {m n : Nat} (shape : Nerve.OrdinalMap n m)
    (simplex : Nerve.Simplex (Strict source target) m) :
    liftStrict source target base support names (Nerve.restrict simplex shape) =
      (ordinal (stationaryFunctor source target) shape).apply (liftStrict source target base support names simplex) := rfl

theorem readStrict_ordinal {m n : Nat} (shape : Nerve.OrdinalMap n m)
    (lifted : (Completed source target m).At 0) :
    readStrict source target ((ordinal (stationaryFunctor source target) shape).apply lifted) =
      Nerve.restrict (readStrict source target lifted) shape := rfl

/-- The rank-zero composite is the actual strict stationary completion.
    The natural transformation `unit` supplies its simplicial homotopy
    from the original strict nerve. -/
theorem readStrict_liftStrict {length : Nat} (simplex : Nerve.Simplex (Strict source target) length) :
    readStrict source target (liftStrict source target base support names simplex) =
      Nerve.map (complete source target base support names) simplex :=
  congrArg (fun map => Nerve.map map (Nerve.map (complete source target base support names) simplex)) read_name

end
end NatCubical.Glue.Sections.SignatureNativeGuardedStrictStationaryCompletion
