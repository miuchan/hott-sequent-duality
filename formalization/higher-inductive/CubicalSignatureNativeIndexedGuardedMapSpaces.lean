import CubicalSignatureNativeIndexedAlgebraMapSpaces
import CubicalSignatureNativeGuardRelativeAlgebraMaps

namespace NatCubical.Glue.Sections.SignatureNativeIndexedGuardedMapSpaces

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Signature Algebra)
open SignatureNativeIndexedGuardedOperations (signature guardName)
open SignatureNativeIndexedAlgebraMapSpaces (joinedAction component IndexedWitnesses readOperation coherentIso)
open SignatureNativeRecursiveAlgebraMapSpaces (CarrierMaps OperationMaps CoherentMaps)
open SignatureNativeGuardRelativeAlgebraMaps
  (GuardedAction GuardMaps pre guardRestriction boundaryEvaluation coherent_guard forgetGuard)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (constant)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPathFibration (RelativeEnds)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {I : Type (u+1)} {A : Context.{u}} (operations : I → Signature A)
  (actions : ∀ i, GuardedAction (operations i))

/-- The shared clock and actual guard equations survive joining the
    original operations by their constructor labels. -/
def joinedGuardedAction : GuardedAction (signature operations) where
  input := joinedAction (fun i => (operations i).input) (fun i => (actions i).input)
  guard := joinedAction (fun i => (operations i).guard) (fun i => (actions i).guard)
  include_natural {_ Y _} cube := Subtype.ext (Map.equal_of_apply_eq fun {d} point =>
    congrArg (Sigma.mk (β := fun i => ((operations i).input.obj Y).total.At d) point.1.1)
      (congrArg (fun f => f.val.apply (point.1.2, point.2)) ((actions point.1.1).include_natural cube)))
  boundary_natural cube := Subtype.ext (Map.equal_of_apply_eq fun point =>
    congrArg (fun f => f.val.apply (point.1.2, point.2)) ((actions point.1.1).boundary_natural cube))

variable (source target : Algebra (signature operations))

private abbrev perLabel := IndexedWitnesses operations (fun i => (actions i).input) source target

private abbrev splitIso := coherentIso operations (fun i => (actions i).input) source target

private abbrev inputAction := (joinedGuardedAction operations actions).input

private def readGuard (i : I) : Map (GuardMaps source target) (GuardMaps (component operations source i) (component operations target i)) :=
  pre (guardName operations source.carrier i)

private theorem guard_ext {d : Nat} {first next : (GuardMaps source target).At d}
    (every : ∀ i, (readGuard operations source target i).apply first = (readGuard operations source target i).apply next) :
    first = next :=
  Subtype.ext (Map.equal_of_apply_eq fun point => congrArg (fun cube => cube.val.apply (point.1.2, point.2)) (every point.1.1))

private def Stationary {d : Nat} (data : (perLabel operations actions source target).At d) : Prop :=
  ∀ i, (guardRestriction (component operations source i) (component operations target i)).apply (data.witness i) =
      (constant (GuardMaps (component operations source i) (component operations target i))).apply
        ((boundaryEvaluation (component operations source i) (component operations target i)).apply data.carrier)

private theorem guard_iff {d : Nat} (full : (CoherentMaps (inputAction operations actions) source target).At d) :
    (guardRestriction source target).apply full.val.2 =
      (constant (GuardMaps source target)).apply ((boundaryEvaluation source target).apply full.val.1) ↔
        Stationary operations actions source target ((splitIso operations actions source target).forward.apply full) := by
  constructor
  · intro same i
    exact congrArg (readGuard operations source target i).apply same
  · intro all
    exact guard_ext operations source target all

/-- Each label has a full operation path with its own fixed guard.
    All those paths use the same original carrier map. -/
def Witnesses : Context.{u} where
  At d := {data : (perLabel operations actions source target).At d // Stationary operations actions source target data}
  restrict data sub := ⟨(perLabel operations actions source target).restrict data.val sub, by
    intro i
    let guard := GuardMaps (component operations source i) (component operations target i)
    let compare := guardRestriction (component operations source i) (component operations target i)
    let boundary := boundaryEvaluation (component operations source i) (component operations target i)
    exact (compare.natural (data.val.witness i) sub.lift).symm.trans
      ((congrArg (fun cube => guard.restrict cube sub.lift) (data.property i)).trans
        (((constant guard).natural (boundary.apply data.val.carrier) sub).trans
          (congrArg (constant guard).apply (boundary.natural data.val.carrier sub))))⟩
  identity point := Subtype.ext ((perLabel operations actions source target).identity point.val)
  compose point first next := Subtype.ext ((perLabel operations actions source target).compose point.val first next)
  congruent {_ _} point {_ _} same := Subtype.ext ((perLabel operations actions source target).congruent point.val same)

private def split : Map
    (SignatureNativeGuardRelativeAlgebraMaps.CoherentMaps (joinedGuardedAction operations actions) source target)
    (Witnesses operations actions source target) where
  apply full :=
    let raw := (forgetGuard (joinedGuardedAction operations actions) source target).apply full
    ⟨(splitIso operations actions source target).forward.apply raw,
      (guard_iff operations actions source target raw).mp (coherent_guard (joinedGuardedAction operations actions) source target full)⟩
  natural point sub := Subtype.ext (((forgetGuard (joinedGuardedAction operations actions) source target).thenMap
    (splitIso operations actions source target).forward).natural point sub)

private def assemble : Map (Witnesses operations actions source target)
    (SignatureNativeGuardRelativeAlgebraMaps.CoherentMaps (joinedGuardedAction operations actions) source target) where
  apply data :=
    let iso := splitIso operations actions source target
    let raw := iso.backward.apply data.val
    have reads : Stationary operations actions source target (iso.forward.apply raw) :=
      (iso.forward_backward data.val).symm ▸ data.property
    ⟨raw.val, RelativeEnds.ext _ ((guard_iff operations actions source target raw).mpr reads) raw.property⟩
  natural point sub := Subtype.ext
    (congrArg (fun (raw : (CoherentMaps (inputAction operations actions) source target).At _) => raw.val)
      ((splitIso operations actions source target).backward.natural point.val sub))

/-- Exact comparison of full coherent algebra-map spaces over the
    common carrier. Every component retains its original written guard. -/
def coherentIso : Iso
    (SignatureNativeGuardRelativeAlgebraMaps.CoherentMaps (joinedGuardedAction operations actions) source target)
    (Witnesses operations actions source target) where
  forward := split operations actions source target
  backward := assemble operations actions source target
  backward_forward point := Subtype.ext
    (congrArg (fun (raw : (CoherentMaps (inputAction operations actions) source target).At _) => raw.val)
      ((splitIso operations actions source target).backward_forward
        ((forgetGuard (joinedGuardedAction operations actions) source target).apply point)))
  forward_backward point := Subtype.ext ((splitIso operations actions source target).forward_backward point.val)

section Mixed

variable {K : Context.{u}} (face : CofibrantParameterFace Cofibrations.original K) (chooseBinary : I → Bool)

/-- Actual full guarded actions on arbitrarily many labelled binary
    external-table and vertical-path operations in the same slice. -/
def mixedComponent (label : I) : GuardedAction (SignatureNativeMixedRawFreeOperations.operations face chooseBinary label) := by
  unfold SignatureNativeMixedRawFreeOperations.operations
  cases chooseBinary label
  · exact SignatureNativeGuardRelativeAlgebraMaps.pathInputGuardedAction SignatureNativeGuardedCellCorners.onePoint
  · exact SignatureNativeGuardRelativeAlgebraMaps.binaryTableGuardedAction face

abbrev mixed := joinedGuardedAction (SignatureNativeMixedRawFreeOperations.operations face chooseBinary) (mixedComponent face chooseBinary)

end Mixed
end
end NatCubical.Glue.Sections.SignatureNativeIndexedGuardedMapSpaces
