import CubicalSignatureNativeIndexedAlgebraExtension
import CubicalSignatureNativeIndexedAlgebraMapSpaces
import CubicalSignatureNativeGuardedAlgebraCotensor

namespace NatCubical.Glue.Sections.SignatureNativeIndexedCotensor

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move Signature Algebra)
open SignatureNativeIndexedGuardedOperations (signature FamilyAlgebra inputName)
open SignatureNativeIndexedAlgebraMapSpaces (joinedAction)
open SignatureNativeIndexedAlgebraExtension (labels joint olderPart)
open SignatureNativeGuardRelativeAlgebraMaps (GuardedAction pre)
open SignatureNativeGuardedAlgebraCotensor (algebra evaluation_strict)
open SignatureNativeRecursiveAlgebraMapSpaces (post)
open SignatureNativeRawCotensor (power evaluation read_then read_injective)

universe u

noncomputable section

variable {I J : Type (u+1)} {A : Context.{u}}

section Joined

variable (operations : I → Signature A) (actions : ∀ i, GuardedAction (operations i))

/-- The sum arity and sum guard act at each original label. The guard
    squares are checked on the whole original tagged evaluation cube. -/
def joinedGuardedAction : GuardedAction (signature operations) where
  input := joinedAction (fun i => (operations i).input) (fun i => (actions i).input)
  guard := joinedAction (fun i => (operations i).guard) (fun i => (actions i).guard)
  include_natural {_X Y _d} cube :=
    Subtype.ext (Map.equal_of_apply_eq fun {e} point =>
      congrArg (Sigma.mk (β := fun i => ((operations i).input.obj Y).total.At e) point.1.1)
        (congrArg (fun entry => entry.val.apply (point.1.2, point.2)) ((actions point.1.1).include_natural cube)))
  boundary_natural cube :=
    Subtype.ext (Map.equal_of_apply_eq fun point =>
      congrArg (fun entry => entry.val.apply (point.1.2, point.2)) ((actions point.1.1).boundary_natural cube))

variable (target : Algebra (signature operations)) (rank : Nat)

theorem read_component (i : I) :
    SignatureNativeRawCotensor.read rank target.carrier
      ((SignatureNativeIndexedGuardedOperations.read operations
        (algebra (joinedGuardedAction operations actions) target rank)).operation i) =
      (post ((SignatureNativeIndexedGuardedOperations.read operations target).operation i)).apply
        ((actions i).input.apply.apply (evaluation rank target.carrier)) := by
  let action := joinedGuardedAction operations actions
  let powered := algebra action target rank
  let inclusion := inputName operations powered.carrier i
  have combined : SignatureNativeRawCotensor.read rank target.carrier powered.operation =
      (post target.operation).apply (action.input.apply.apply (evaluation rank target.carrier)) :=
    evaluation_strict action target rank
  exact (read_then rank target.carrier inclusion powered.operation).trans
    ((congrArg (pre inclusion).apply combined).trans (Subtype.ext (Map.equal_of_apply_eq fun _ => rfl)))

end Joined

variable (older : I → Signature A) (newer : J → Signature A)
variable (olderActions : ∀ i, GuardedAction (older i)) (newerActions : ∀ j, GuardedAction (newer j))

abbrev olderAction := joinedGuardedAction older olderActions

def combinedAction : GuardedAction (joint older newer) :=
  joinedGuardedAction (labels older newer) fun label =>
    match label with
    | .inl i => olderActions i
    | .inr j => newerActions j

variable (target : Algebra (joint older newer)) (rank : Nat)

theorem older_operation (i : I) :
    (olderPart older newer (algebra (combinedAction older newer olderActions newerActions) target rank)).operation i =
      (SignatureNativeIndexedGuardedOperations.read older
        (algebra (olderAction older olderActions) ((olderPart older newer target).name older) rank)).operation i :=
  read_injective rank target.carrier
    ((read_component (labels older newer) _ target rank (.inl i)).trans
      (read_component older olderActions ((olderPart older newer target).name older) rank i).symm)

private theorem named_eq {X : Object A} {first next : ∀ i, Move ((older i).input.obj X) X}
    {firstGuard : ∀ i, ((older i).includeGuard X).val.thenMap (first i).val = ((older i).boundary X).val}
    {nextGuard : ∀ i, ((older i).includeGuard X).val.thenMap (next i).val = ((older i).boundary X).val}
    (operations : first = next) :
    (⟨X, first, firstGuard⟩ : FamilyAlgebra older) = ⟨X, next, nextGuard⟩ := by
  cases operations
  rfl

theorem older_read_cotensor :
    olderPart older newer (algebra (combinedAction older newer olderActions newerActions) target rank) =
      SignatureNativeIndexedGuardedOperations.read older
        (algebra (olderAction older olderActions) ((olderPart older newer target).name older) rank) :=
  named_eq older (funext (older_operation older newer olderActions newerActions target rank))

/-- The literal joint cotensor restricted to the old operations agrees
    with cotensoring their actual old algebra. -/
theorem older_cotensor :
    (olderPart older newer (algebra (combinedAction older newer olderActions newerActions) target rank)).name older =
      algebra (olderAction older olderActions) ((olderPart older newer target).name older) rank :=
  (congrArg (FamilyAlgebra.name older) (older_read_cotensor older newer olderActions newerActions target rank)).trans
    (SignatureNativeIndexedGuardedOperations.name_read older _)

end
end NatCubical.Glue.Sections.SignatureNativeIndexedCotensor
