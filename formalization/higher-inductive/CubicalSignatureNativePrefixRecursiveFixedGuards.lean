import CubicalSignatureNativePrefixArityMonomorphisms
import CubicalSignatureNativePrefixRecursiveCellTower
import CubicalSignatureNativePrefixSignedClockSystems

namespace NatCubical.Glue.Sections.SignatureNativePrefixRecursiveFixedGuards

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor Signature)
open SignatureNativePrefixArityMonomorphisms
open SignatureNativeGuardedCellFilling (support pullFace)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureNativePrefixRecursiveCellStep (exact_of_pullback)
open SignatureNativePrefixLoopPairLifting (Mono)

universe u

noncomputable section

variable {A K : Context.{u}}

def PreservesMonos (input : Endofunctor A) : Prop :=
  ∀ {X Y : Object A} (move : Move X Y), Mono move.val → Mono (input.map move).val

/-- A fixed external profile is natural under all raw slice maps, before
    any chosen fillers or recursively assigned values are installed. -/
structure Parameter (input : Endofunctor A) (K : Context.{u}) where
  map : ∀ X, Map (input.obj X).total K
  natural : ∀ {X Y : Object A} (f : Move X Y), (input.map f).val.thenMap (map Y) = map X

variable (input : Endofunctor A) (parameter : Parameter input K) (face : CofibrantParameterFace Cofibrations.original K)

abbrev originalFace (X : Object A) := support (pullFace face (parameter.map X))
private abbrev originalInclusion (X : Object A) := FaceChange.forget (originalFace input parameter face X)

private theorem guard_reflect {X Y : Object A} (f : Move X Y) {d : Nat} (point : (input.obj X).total.At d) :
    (originalFace input parameter face X).holds point ↔
      (originalFace input parameter face Y).holds ((input.map f).val.apply point) :=
  Iff.of_eq (congrArg (fun (value : Map (input.obj X).total K) => face.Holds (value.apply point))
    (parameter.natural f).symm)

private abbrev restricted {X Y : Object A} (f : Move X Y) :=
  FaceChange.restrict (originalFace input parameter face X) (originalFace input parameter face Y) (input.map f).val
    (fun point => (guard_reflect input parameter face f point).mp)

private def guardObject (X : Object A) : Object A :=
  ⟨(originalFace input parameter face X).context, (originalInclusion input parameter face X).thenMap (input.obj X).project⟩

/-- Evaluate the original written guard as a raw slice endofunctor. -/
def guard : Endofunctor A where
  obj := guardObject input parameter face
  map f := ⟨restricted input parameter face f, congrArg (originalInclusion input parameter face _).thenMap (input.map f).property⟩
  map_id X := Subtype.ext (Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun move : Move (input.obj X) (input.obj X) => move.val.apply point.val) (input.map_id X)))
  map_comp {X _Y Z} f g := Subtype.ext (Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun move : Move (input.obj X) (input.obj Z) => move.val.apply point.val) (input.map_comp f g)))

def includeGuard (X : Object A) : Move ((guard input parameter face).obj X) (input.obj X) :=
  ⟨originalInclusion input parameter face X, rfl⟩

theorem includeGuard_mono (X : Object A) : Mono (includeGuard input parameter face X).val :=
  FaceChange.forget_mono (originalFace input parameter face X)

/-- The actual attaching overlap is the literal pullback of the guard
    against the incoming arity change, even on a nonmonic comparison. -/
def overlapPullback {X Y : Object A} (f : Move X Y) :
    TotalPullback (includeGuard input parameter face Y).val (input.map f).val
      ((guard input parameter face).map f).val (includeGuard input parameter face X).val :=
  FaceChange.cartesian (originalFace input parameter face X) (originalFace input parameter face Y) (input.map f).val
    (fun point => (guard_reflect input parameter face f point).mp) (fun point => (guard_reflect input parameter face f point).mpr)

variable (boundary : ∀ X, Move ((guard input parameter face).obj X) X)
  (natural : ∀ {X Y : Object A} (f : Move X Y),
    ((guard input parameter face).map f).val.thenMap (boundary Y).val = (boundary X).val.thenMap f.val)

/-- Use the actual guard subpresheaf in the existing recursive cell
    signature. Its monomorphism and exact overlap are consequences of
    the fixed parameter, rather than extra inputs. -/
def signature (preserves : PreservesMonos input) : Signature A where
  input := input
  guard := guard input parameter face
  includeGuard := includeGuard input parameter face
  boundary := boundary
  guard_natural f := (overlapPullback input parameter face f).square
  boundary_natural := natural
  guard_mono := includeGuard_mono input parameter face
  input_mono := preserves
  overlap f _ := exact_of_pullback _ _ _ _ (overlapPullback input parameter face f)

section Moving

open SignatureNativePathInputRule (Clock clockGuard)
open SignatureNativeClockEndpoints (clockGuard_iff readSign readSign_end)
open SignatureNativePrefixSignedClockSystems (single single_holds)
open RelativeMapHomotopy (endPosition)

private abbrev bothFaces := support clockGuard.{u}

private theorem moveGuard {d : Nat} (tick : Clock.{u}.At d) :
    (support (single false)).holds tick → bothFaces.{u}.holds tick :=
  fun only => (clockGuard_iff.{u} tick.down).mpr ⟨false, (single_holds false tick).mp only⟩

/-- Changing the specified lower face to both signed faces violates
    overlap, even with literally the identity map on the entire arity. -/
theorem moving_guard_not_cartesian :
    ¬ Nonempty (TotalPullback (FaceChange.forget bothFaces.{u}) (Map.identityMap Clock.{u})
      (FaceChange.restrict (support (single false)) bothFaces.{u} (Map.identityMap Clock.{u}) moveGuard)
      (FaceChange.forget (support (single false)))) := by
  intro pull
  have reflect : ∀ {d : Nat} (tick : Clock.{u}.At d),
      bothFaces.{u}.holds tick → (support (single false)).holds tick :=
    (FaceChange.cartesian_iff (support (single false)) bothFaces.{u} (Map.identityMap Clock.{u}) moveGuard).mp pull
  let upper : Clock.{u}.At 0 := ⟨endPosition true⟩
  have active : bothFaces.{u}.holds upper := (clockGuard_iff.{u} upper.down).mpr ⟨true, rfl⟩
  have names : upper.down = endPosition false := (single_holds false upper).mp (reflect upper active)
  have impossible : true = false := (readSign_end true).symm.trans ((congrArg readSign names).trans (readSign_end false))
  cases impossible

end Moving
end
end NatCubical.Glue.Sections.SignatureNativePrefixRecursiveFixedGuards
