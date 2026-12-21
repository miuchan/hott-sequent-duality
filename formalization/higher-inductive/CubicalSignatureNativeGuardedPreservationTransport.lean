import CubicalSignatureNativeGuardedWitnessTransport
import CubicalSignatureNativeGuardedCellModelLifts

namespace NatCubical.Glue.Sections.SignatureNativeGuardedPreservationTransport

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context)
open PrincipalMatching (SortCategory)
open SignatureNativeGuardedCellModels (Rule Model)
open SignatureNativeGuardedCellModelLifts (PreservationLine pulledValue stationary)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativeGuardedWitnessTransport (BoundarySquare upperPath upper_index upper_side upper_guard)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint applyPaths constant)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {rule : Rule carrier}
  {old cap target : Model rule} {oldRight : C.Hom old.old target.old}

set_option hygiene false in
local notation "S" => rule.arity.space cap.old
set_option hygiene false in
local notation "U" => (carrier.obj target.old).total.family.total
set_option hygiene false in
local notation "D" => (carrier.obj target.old).index.family.total
set_option hygiene false in
local notation "projection" => (carrier.obj target.old).projection.value
set_option hygiene false in
local notation "face" => rule.arity.face cap.old

abbrev oldIndex (p : C.Hom cap.old old.old) : Map (S) (D) :=
  (rule.arity.change p).thenMap ((rule.arity.change oldRight).thenMap (rule.index target.old))

abbrev oldGuard (p : C.Hom cap.old old.old) : Map (faceContext (face)) (U) :=
  (rule.arity.guardMap p).thenMap ((rule.arity.guardMap oldRight).thenMap (rule.boundary target.old))

abbrev newEnds (newRight : C.Hom cap.old target.old) (side : Bool) : Map (S) (U) :=
  if side then pulledValue rule target newRight else cap.value.thenMap (carrier.map newRight).total.value

/-- All moving data are supplied on the actual new arity. The lower
ends refer to the original pulled witness and the upper ends are native values. -/
structure Motion (prior : PreservationLine old target oldRight)
    (p : C.Hom cap.old old.old) (newRight : C.Hom cap.old target.old) where
  index : NamedLine (S) (D)
  sides : Bool → NamedLine (S) (U)
  guard : NamedLine (faceContext (face)) (U)
  index_lower : index.endpoint false = oldIndex (oldRight := oldRight) p
  index_upper : index.endpoint true = (rule.arity.change newRight).thenMap (rule.index target.old)
  sides_over : ∀ side, (sides side).map (projection) = index
  sides_guard : ∀ side, (sides side).substitute (inclusion (face)) = guard
  sides_lower : ∀ side, (sides side).endpoint false = (rule.arity.change p).thenMap (prior.line.endpoint side)
  sides_upper : ∀ side, (sides side).endpoint true = newEnds newRight side

variable {prior : PreservationLine old target oldRight}
  {p : C.Hom cap.old old.old} {newRight : C.Hom cap.old target.old}
  (input : Motion prior p newRight)

/-- Pull back the original complete witness along the actual arity substitution. -/
def lowerNames (prior : PreservationLine old target oldRight) (p : C.Hom cap.old old.old) : Map (S) (paths (U)) :=
  (rule.arity.change p).thenMap ⟨prior.line.value, prior.line.natural⟩

private theorem lower_over :
    (lowerNames prior p).thenMap (applyPaths (projection)) =
      (input.index.endpoint false).thenMap (constant (D)) := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (fun line => line.value ((rule.arity.change p).apply point)) prior.atIndex).trans
    (congrArg (fun name => (D).restrict (name.apply point) CubeSub.weaken) input.index_lower.symm)

theorem lowerNames_endpoint (prior : PreservationLine old target oldRight) (p : C.Hom cap.old old.old) (side : Bool) :
    (lowerNames prior p).thenMap (endpoint (U) side) = (rule.arity.change p).thenMap (prior.line.endpoint side) :=
  Map.equal_of_apply_eq fun point => prior.line.end_at ((rule.arity.change p).apply point) side

private theorem lower_sides (side : Bool) :
    (lowerNames prior p).thenMap (endpoint (U) side) = (input.sides side).endpoint false :=
  (lowerNames_endpoint prior p side).trans (input.sides_lower side).symm

private theorem guard_over : input.guard.map (projection) = input.index.substitute (inclusion (face)) :=
  (congrArg (fun line => line.map (projection)) (input.sides_guard false).symm).trans
    (congrArg (fun line => line.substitute (inclusion (face))) (input.sides_over false))

/-- The original lower guard name is forced by the two side values and the pulled source witness. -/
theorem guard_lower : input.guard.endpoint false = oldGuard (oldRight := oldRight) p :=
  (congrArg (fun line => line.endpoint false) (input.sides_guard true)).symm.trans
    ((congrArg (inclusion (face)).thenMap (input.sides_lower true)).trans
      ((congrArg (fun chart => chart.thenMap (prior.line.endpoint true)) (rule.arity.guardMap_inclusion p).symm).trans
        (congrArg (fun line => (rule.arity.guardMap p).thenMap (line.endpoint true)) prior.atBoundary)))

/-- The moved upper guard name is the actual guard read of the new right leg. -/
theorem guard_upper :
    input.guard.endpoint true = (rule.arity.guardMap newRight).thenMap (rule.boundary target.old) :=
  (congrArg (fun line => line.endpoint true) (input.sides_guard true)).symm.trans
    ((congrArg (inclusion (face)).thenMap (input.sides_upper true)).trans
      ((congrArg (fun chart => chart.thenMap target.value) (rule.arity.guardMap_inclusion newRight).symm).trans
        (congrArg (rule.arity.guardMap newRight).thenMap target.onBoundary)))

private theorem lower_guard :
    (inclusion (face)).thenMap (lowerNames prior p) = (input.guard.endpoint false).thenMap (constant (U)) := by
  apply Map.equal_of_apply_eq
  intro d point
  let older := (rule.arity.guardMap p).apply point
  have same := congrArg (fun chart => chart.apply point) (rule.arity.guardMap_inclusion p).symm
  exact (congrArg prior.line.value same).trans
    ((congrArg (fun line => line.value older) prior.atBoundary).trans
      (congrArg (fun name => (U).restrict (name.apply point) CubeSub.weaken) (guard_lower input).symm))

/-- The actual moving model data give a compatible square request. -/
def boundarySquare : BoundarySquare (projection) (face) input.index where
  lower := lowerNames prior p
  sides := input.sides
  lower_over := lower_over input
  sides_over := input.sides_over
  lower_sides := lower_sides input
  guard := input.guard
  guard_over := guard_over input
  sides_guard := input.sides_guard
  lower_guard := lower_guard input

private theorem line_ext {P V : Presheaf.{u+1}} {one two : NamedLine P V}
    (whole : ∀ {d} (point : P.At d), one.value point = two.value point) : one = two := by
  have values : @one.value = @two.value := funext fun _ => funext whole
  have ends : one.endpoint = two.endpoint := funext fun side => Map.equal_of_apply_eq fun point =>
    (one.end_at point side).symm.trans
      ((congrArg (fun value => V.restrict value (CubeSub.close side)) (whole point)).trans (two.end_at point side))
  cases one
  cases two
  cases values
  cases ends
  rfl

variable (chosen : Kan Cofibrations.original (projection))

/-- The actual native square from the pulled witness to the new witness. -/
def transportSquare : NamedLine (S) (paths (U)) :=
  SignatureNativeGuardedWitnessTransport.square (boundarySquare input) chosen

theorem transportSquare_lower : (transportSquare input chosen).endpoint false = lowerNames prior p :=
  SignatureNativeGuardedWitnessTransport.square_lower (boundarySquare input) chosen

def transportLine : NamedLine (S) (U) where
  value := (upperPath (boundarySquare input) chosen).apply
  natural := (upperPath (boundarySquare input) chosen).natural
  endpoint := newEnds newRight
  end_at point side :=
    congrArg (fun name : Map (S) (U) => name.apply point)
      ((upper_side (boundarySquare input) chosen side).trans (input.sides_upper side))

theorem transportSquare_upper :
    (transportSquare input chosen).endpoint true =
      (⟨(transportLine input chosen).value, (transportLine input chosen).natural⟩ : Map (S) (paths (U))) :=
  rfl

/-- Transport the original complete witness to the actual new prefix map,
with the native computed upper index and the native prescribed guard. -/
def transport : PreservationLine cap target newRight where
  line := transportLine input chosen
  lower := rfl
  upper := rfl
  atIndex := line_ext fun point =>
    (congrArg (fun name : Map (S) (paths (D)) => name.apply point) (upper_index (boundarySquare input) chosen)).trans
      (congrArg (fun name : Map (S) (D) => (D).restrict (name.apply point) CubeSub.weaken) input.index_upper)
  atBoundary := line_ext fun point =>
    (congrArg (fun name : Map (faceContext (face)) (paths (U)) => name.apply point)
      (upper_guard (boundarySquare input) chosen)).trans
        (congrArg (fun name : Map (faceContext (face)) (U) => (U).restrict (name.apply point) CubeSub.weaken) (guard_upper input))

theorem transport_reads {d : Nat} (point : (S).At d) :
    (transport input chosen).line.value point = (upperPath (boundarySquare input) chosen).apply point :=
  rfl

end
end NatCubical.Glue.Sections.SignatureNativeGuardedPreservationTransport
