import CubicalSignatureNativeDependentCellLifts
import CubicalSignatureBrownMappingPathFibration

namespace NatCubical.Glue.Sections.SignatureNativeGuardedWitnessTransport

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativeDependentCellLifts (fillLine fillLine_cap fillLine_endpoint fillLine_boundary)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint applyPaths constant)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPathFibration
  (relativeEnds relativeEndsMap relativeEndsKan RelativeEnds)

universe u v

noncomputable section

variable {S : Presheaf.{v}} {U D : Presheaf.{u}} (f : Map U D)
  (face : CofibrantParameterFace Cofibrations.original S) (along : NamedLine S D)

/-- The supplied preservation path is at the original index. The two sides move
    on the same new index line and agree with the entire moving guard. -/
structure BoundarySquare where
  lower : Map S (paths U)
  sides : Bool → NamedLine S U
  lower_over : lower.thenMap (applyPaths f) = (along.endpoint false).thenMap (constant D)
  sides_over : ∀ side, (sides side).map f = along
  lower_sides : ∀ side, lower.thenMap (endpoint U side) = (sides side).endpoint false
  guard : NamedLine (faceContext face) U
  guard_over : guard.map f = along.substitute (inclusion face)
  sides_guard : ∀ side, (sides side).substitute (inclusion face) = guard
  lower_guard : (inclusion face).thenMap lower = (guard.endpoint false).thenMap (constant U)

variable {f face along} (input : BoundarySquare f face along)

private theorem sameIndex {d : Nat} (side : Bool) (point : S.At d) :
    f.apply ((input.sides side).value point) = along.value point :=
  congrArg (fun line => line.value point) (input.sides_over side)

private theorem sameEnd {d : Nat} (outer side : Bool) (point : S.At d) :
    f.apply (((input.sides side).endpoint outer).apply point) = (along.endpoint outer).apply point :=
  congrArg (fun line => (line.endpoint outer).apply point) (input.sides_over side)

private def endRequest (outer : Bool) : Map S (relativeEnds f) where
  apply point := ⟨D.restrict ((along.endpoint outer).apply point) CubeSub.weaken,
    fun side => ((input.sides side).endpoint outer).apply point, fun side =>
      (sameEnd input outer side point).trans (restrict_weaken_close D ((along.endpoint outer).apply point) side).symm⟩
  natural point sub := RelativeEnds.ext f
    ((restrict_weaken_lift D ((along.endpoint outer).apply point) sub).trans
      (congrArg (fun value => D.restrict value CubeSub.weaken) ((along.endpoint outer).natural point sub)))
    (funext fun side => ((input.sides side).endpoint outer).natural point sub)

/-- Insert a constant horizontal index and keep the two moving endpoint values. -/
def movingRequest : NamedLine S (relativeEnds f) where
  value point := ⟨D.restrict (along.value point) CubeSub.weaken, fun side => (input.sides side).value point,
    fun side => (sameIndex input side point).trans (restrict_weaken_close D (along.value point) side).symm⟩
  natural point sub := RelativeEnds.ext f
    ((restrict_weaken_lift D (along.value point) sub.lift).trans
      (congrArg (fun value => D.restrict value CubeSub.weaken) (along.natural point sub)))
    (funext fun side => (input.sides side).natural point sub)
  endpoint := endRequest input
  end_at point outer := RelativeEnds.ext f
    ((restrict_weaken_lift D (along.value point) (CubeSub.close outer)).trans
      (congrArg (fun value => D.restrict value CubeSub.weaken) (along.end_at point outer)))
    (funext fun side => (input.sides side).end_at point outer)

private theorem lower_reads :
    input.lower.thenMap (relativeEndsMap f) = (movingRequest input).endpoint false :=
  Map.equal_of_apply_eq fun point => RelativeEnds.ext f
    (congrArg (fun map => map.apply point) input.lower_over)
    (funext fun side => congrArg (fun map => map.apply point) (input.lower_sides side))

private def wall : Map (faceContext face) (paths (paths U)) where
  apply point := U.restrict (input.guard.value point) CubeSub.weaken
  natural point sub := (restrict_weaken_lift U (input.guard.value point) sub.lift).trans
    (congrArg (fun value => U.restrict value CubeSub.weaken) (input.guard.natural point sub))

private theorem wall_reads {d : Nat} (point : (faceContext face).At d) :
    (relativeEndsMap f).apply ((wall input).apply point) = (movingRequest input).value point.val := by
  apply RelativeEnds.ext f
  · exact (f.natural (input.guard.value point) CubeSub.weaken).symm.trans
      (congrArg (fun value => D.restrict value CubeSub.weaken)
        (congrArg (fun line => line.value point) input.guard_over))
  · funext side
    exact (restrict_weaken_close U (input.guard.value point) side).trans
      (congrArg (fun line => line.value point) (input.sides_guard side)).symm

private theorem wall_cap :
    (wall input).thenMap (endpoint (paths U) false) = (inclusion face).thenMap input.lower := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (restrict_weaken_lift U (input.guard.value point) (CubeSub.close false)).trans
    ((congrArg (fun value => U.restrict value CubeSub.weaken) (input.guard.end_at point false)).trans
      (congrArg (fun map => map.apply point) input.lower_guard).symm)

variable (chosen : Kan Cofibrations.original f)

/-- Lift the whole path of endpoint requests through the relative endpoint fibration. -/
def square : NamedLine S (paths U) :=
  fillLine face (movingRequest input) input.lower (wall input) (lower_reads input)
    (wall_reads input) (wall_cap input) (relativeEndsKan f chosen)

theorem square_lower : (square input chosen).endpoint false = input.lower :=
  fillLine_cap face (movingRequest input) input.lower (wall input) (lower_reads input)
    (wall_reads input) (wall_cap input) (relativeEndsKan f chosen)

def upperPath : Map S (paths U) := (square input chosen).endpoint true

private theorem upper_reads :
    (upperPath input chosen).thenMap (relativeEndsMap f) = (movingRequest input).endpoint true :=
  fillLine_endpoint face (movingRequest input) input.lower (wall input) (lower_reads input)
    (wall_reads input) (wall_cap input) (relativeEndsKan f chosen) true

theorem upper_index :
    (upperPath input chosen).thenMap (applyPaths f) = (along.endpoint true).thenMap (constant D) :=
  Map.equal_of_apply_eq fun point => congrArg (fun map => (map.apply point).named) (upper_reads input chosen)

theorem upper_side (side : Bool) :
    (upperPath input chosen).thenMap (endpoint U side) = (input.sides side).endpoint true :=
  Map.equal_of_apply_eq fun point => congrArg (fun map => (map.apply point).point side) (upper_reads input chosen)

theorem upper_guard :
    (inclusion face).thenMap (upperPath input chosen) = (input.guard.endpoint true).thenMap (constant U) := by
  apply Map.equal_of_apply_eq
  intro d point
  let sub : CubeSub d d := CubeSub.identity
  let selected := (square input chosen).value point.val
  have active : (face.extent point.val).holds sub := point.property
  have boundary := fillLine_boundary face (movingRequest input) input.lower (wall input)
    (lower_reads input) (wall_reads input) (wall_cap input) (relativeEndsKan f chosen) point.val sub active
  have identity : (paths U).restrict selected sub.lift = selected :=
    (congrArg ((paths U).restrict selected) (cube_lift_identity d)).trans ((paths U).identity selected)
  have same : (⟨S.restrict point.val sub, (face.restriction_holds point.val sub).mpr active⟩ :
      (faceContext face).At d) = point := Subtype.ext (S.identity point.val)
  have guardSquare := (identity.symm.trans boundary).trans (congrArg (wall input).apply same)
  exact (congrArg (endpoint (paths U) true).apply guardSquare).trans
    ((restrict_weaken_lift U (input.guard.value point) (CubeSub.close true)).trans
      (congrArg (fun value => U.restrict value CubeSub.weaken) (input.guard.end_at point true)))

end
end NatCubical.Glue.Sections.SignatureNativeGuardedWitnessTransport
