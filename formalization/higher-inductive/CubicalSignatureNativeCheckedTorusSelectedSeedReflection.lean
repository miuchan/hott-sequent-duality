import CubicalSignatureNativeCheckedTorusSelectedSeedDescent

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusSelectedSeedReflection

open SignatureNativeCheckedTorusFifthStrict (CheckedBoundary)
open SignatureNativeCheckedTorusHornReplacement (Q atQ Original hornEnd_over)
open SignatureNativeCheckedTorusRecordedArrows (PreservesHorns)
open SignatureNativeCheckedTorusRecordedGuard (Recorded horns seedIn)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeTorusHornAttachment (FilledWedge)
open SignatureNativePrefixRelativeMapSpaces (tensor)

universe u

variable {source target : CheckedBoundary.{u}} (name : Original source) (chosen : Recorded target)
  (base : Map (Q source) (Q target)) (move : Map source.E target.E)

/-- Reading the whole name and preserving the two selected horns gives
    equality of the two source seeds after the projection. -/
theorem seed_projection
    (reads : name.map.value.thenMap move =
      (tensor (Map.identityMap Globular.{u}) base).thenMap chosen.map.value)
    (keeps : PreservesHorns source target base move) :
    ((atQ source seedIn).thenMap name.map.value).thenMap move = (horns source).thenMap move :=
  (congrArg ((atQ source seedIn).thenMap) reads).trans
    ((congrArg ((tensor (Map.identityMap FilledWedge.{u}) base).thenMap) chosen.selected_seed).trans keeps.symm)

/-- Comparing both projected seeds suffices when the two maps jointly
    distinguish points inside each fibre of the exterior arity. -/
theorem selected_seed_of_projected_horns {L R : SignatureIdentityCompiler.Context.{u}} (name : Original source)
    (leftMove : Map source.E L) (rightMove : Map source.E R)
    (left : ((atQ source seedIn).thenMap name.map.value).thenMap leftMove = (horns source).thenMap leftMove)
    (right : ((atQ source seedIn).thenMap name.map.value).thenMap rightMove = (horns source).thenMap rightMove)
    (separates : ∀ {d} {a b : source.E.At d}, source.projection.apply a = source.projection.apply b →
      leftMove.apply a = leftMove.apply b → rightMove.apply a = rightMove.apply b → a = b) :
    (atQ source seedIn).thenMap name.map.value = horns source := by
  apply Map.equal_of_apply_eq
  intro d point
  apply separates
  · exact (congrArg (fun map => map.apply point) (hornEnd_over source name false)).trans
      (congrArg (fun map => map.apply point) (hornEnd_over source name true)).symm
  · exact congrArg (fun map => map.apply point) left
  · exact congrArg (fun map => map.apply point) right

/-- A pair of selected projections detects the complete original J seed when
    the two total maps jointly distinguish points over a fixed exterior point. -/
theorem selected_seed_of_projections {left right : CheckedBoundary.{u}} (name : Original source)
    (leftName : Recorded left) (rightName : Recorded right)
    (leftBase : Map (Q source) (Q left)) (rightBase : Map (Q source) (Q right))
    (leftMove : Map source.E left.E) (rightMove : Map source.E right.E)
    (leftReads : name.map.value.thenMap leftMove =
      (tensor (Map.identityMap Globular.{u}) leftBase).thenMap leftName.map.value)
    (rightReads : name.map.value.thenMap rightMove =
      (tensor (Map.identityMap Globular.{u}) rightBase).thenMap rightName.map.value)
    (leftKeeps : PreservesHorns source left leftBase leftMove)
    (rightKeeps : PreservesHorns source right rightBase rightMove)
    (separates : ∀ {d} {a b : source.E.At d}, source.projection.apply a = source.projection.apply b →
      leftMove.apply a = leftMove.apply b → rightMove.apply a = rightMove.apply b → a = b) :
    (atQ source seedIn).thenMap name.map.value = horns source :=
  selected_seed_of_projected_horns name leftMove rightMove
    (seed_projection name leftName leftBase leftMove leftReads leftKeeps)
    (seed_projection name rightName rightBase rightMove rightReads rightKeeps) separates

/-- In a display with at most one point in each fibre, the arity alone
    detects the complete selected seed. -/
theorem selected_seed_of_injective_projection (name : Original source)
    (injective : ∀ d, Function.Injective (@source.projection.apply d)) :
    (atQ source seedIn).thenMap name.map.value = horns source := by
  apply Map.equal_of_apply_eq
  intro d point
  exact injective d ((congrArg (fun map => map.apply point) (hornEnd_over source name false)).trans
    (congrArg (fun map => map.apply point) (hornEnd_over source name true)).symm)

end NatCubical.Glue.Sections.SignatureNativeCheckedTorusSelectedSeedReflection
