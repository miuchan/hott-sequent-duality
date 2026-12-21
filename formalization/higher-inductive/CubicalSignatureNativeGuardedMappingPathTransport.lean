import CubicalSignatureNativeGuardedMappingPaths
import CubicalSignatureNativeGuardedPreservationTransport
import CubicalSignatureNativeGuardedRoofCompletion
import CubicalSignatureNativeDependentFibrations

namespace NatCubical.Glue.Sections.SignatureNativeGuardedMappingPathTransport

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context)
open SignatureNativeGuardedCellModels (Rule Model Arrow)
open SignatureNativeGuardedCellModelsPullbacks (nativeCarrier)
open SignatureNativeGuardedMappingPaths (PathEvaluation)
open SignatureNativeDependentMappingPaths (left right indexTrajectory totalTrajectory trajectory_lower trajectory_upper
  indexTrajectory_lower indexTrajectory_upper trajectory_projects left_marked jointKan)
open SignatureNativeGuardedCellModelLifts (PreservationLine liftMarkedModel liftMarkedArrow)
open SignatureNativeGuardedPreservationTransport (Motion transport)
open SignatureNativeGuardedCellRoofRectification (rectifyRoof oldRoof)
open SignatureNativeGuardedJointMatching (jointKan_afterLeft)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint applyPaths)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle)

universe u

noncomputable section

variable {B : Context.{u}} {rule : Rule (nativeCarrier B)} {cap target : Model rule}
  (f : SignatureNativeDependentSorts.Arrow cap.old target.old) (evaluation : PathEvaluation rule f)

/-- The strict guarded right projection has both chosen native matching operations. -/
def rightFibration (arrow : Arrow cap target) (evaluates : PathEvaluation rule arrow.old) :
    SignatureNativeDependentFibrations.Chosen (SignatureNativeGuardedMappingPaths.right arrow evaluates).old :=
  SignatureNativeDependentFibrations.mappingPathRight arrow.old

private def toLine {S U : Context.{u}} (whole : Map S (paths U)) : NamedLine S U where
  value := whole.apply
  natural := whole.natural
  endpoint side := whole.thenMap (endpoint U side)
  end_at _ _ := rfl

private theorem line_ext {S U : Context.{u}} {first next : NamedLine S U}
    (same : ∀ {d}, (point : S.At d) → first.value point = next.value point) : first = next := by
  have whole : @first.value = @next.value := funext fun _ => funext same
  have sides : first.endpoint = next.endpoint := funext fun side => Map.equal_of_apply_eq fun point =>
    (first.end_at point side).symm.trans
      ((congrArg (fun value => U.restrict value (CubeSub.close side)) (same point)).trans (next.end_at point side))
  cases first
  cases next
  cases whole
  cases sides
  rfl

private theorem toLine_map {S U D : Context.{u}} (whole : Map S (paths U)) (move : Map U D) :
    (toLine whole).map move = toLine (whole.thenMap (applyPaths move)) :=
  line_ext fun _ => rfl

private theorem map_endpoint {S U D : Context.{u}} (whole : Map S (paths U))
    (move : Map U D) (side : Bool) :
    (toLine (whole.thenMap (applyPaths move))).endpoint side = ((toLine whole).endpoint side).thenMap move :=
  Map.equal_of_apply_eq fun point => move.natural (whole.apply point) (CubeSub.close side)

/-- The marked first projection lifts the existing source value to the path apex. -/
def capLift : Model rule := liftMarkedModel rule cap (left f) (left_marked f)

def capProjection : Arrow (capLift f) cap :=
  liftMarkedArrow rule cap (left f) (left_marked f)

private abbrev apex := SignatureNativeDependentMappingPaths.model f

private abbrev movingIndex := toLine ((rule.index (apex f)).thenMap (indexTrajectory f))

private abbrev movingFirst := toLine ((capLift f).value.thenMap (totalTrajectory f))

private abbrev movingSecond := toLine (evaluation.arityPath.thenMap (applyPaths target.value))

private abbrev movingGuard := toLine ((rule.boundary (apex f)).thenMap (totalTrajectory f))

private theorem first_index : (movingFirst f).map target.old.projection.value = movingIndex f :=
  (toLine_map _ _).trans (congrArg toLine
    (((congrArg (capLift f).value.thenMap (trajectory_projects f))).trans
      (congrArg (fun value => value.thenMap (indexTrajectory f)) (capLift f).over)))

private theorem second_index : (movingSecond f evaluation).map target.old.projection.value = movingIndex f :=
  (toLine_map _ _).trans (congrArg toLine
    ((congrArg (fun value => evaluation.arityPath.thenMap (applyPaths value)) target.over).trans evaluation.arity_index))

private theorem first_guard :
    (movingFirst f).substitute (inclusion (rule.arity.face (apex f))) = movingGuard f := by
  apply line_ext
  intro d point
  exact congrArg (totalTrajectory f).apply (congrArg (fun value => value.apply point) (capLift f).onBoundary)

private theorem second_guard :
    (movingSecond f evaluation).substitute (inclusion (rule.arity.face (apex f))) = movingGuard f := by
  apply line_ext
  intro d point
  have reads := (congrArg (fun value => value.thenMap (applyPaths target.value)) evaluation.guard_arity.symm).trans
    ((congrArg (fun value => evaluation.guardPath.thenMap (applyPaths value)) target.onBoundary).trans
      evaluation.guard_read)
  exact congrArg (fun value => value.apply point) reads

private theorem index_lower : (movingIndex f).endpoint false =
    (rule.arity.change (left f)).thenMap ((rule.arity.change f).thenMap (rule.index target.old)) :=
  (congrArg (rule.index (apex f)).thenMap (indexTrajectory_lower f)).trans
    ((congrArg (fun value => value.thenMap f.index.value) (rule.index_natural (left f))).trans
      (congrArg (rule.arity.change (left f)).thenMap (rule.index_natural f)))

private theorem index_upper : (movingIndex f).endpoint true =
    (rule.arity.change (right f)).thenMap (rule.index target.old) :=
  (congrArg (rule.index (apex f)).thenMap (indexTrajectory_upper f)).trans (rule.index_natural (right f))

private theorem first_upper :
    (movingFirst f).endpoint true = (capLift f).value.thenMap (right f).total.value :=
  congrArg (capLift f).value.thenMap (trajectory_upper f)

private theorem second_upper :
    (movingSecond f evaluation).endpoint true = (rule.arity.change (right f)).thenMap target.value :=
  (map_endpoint evaluation.arityPath target.value true).trans
    (congrArg (fun value => value.thenMap target.value) evaluation.arity_upper)

variable (prior : PreservationLine cap target f)

private theorem first_lower :
    (movingFirst f).endpoint false = (rule.arity.change (left f)).thenMap (prior.line.endpoint false) :=
  (congrArg (capLift f).value.thenMap (trajectory_lower f)).trans
    ((congrArg (fun value => value.thenMap f.total.value) (capProjection f).preserves).trans
      (congrArg (rule.arity.change (left f)).thenMap prior.lower.symm))

private theorem second_lower :
    (movingSecond f evaluation).endpoint false = (rule.arity.change (left f)).thenMap (prior.line.endpoint true) :=
  (map_endpoint evaluation.arityPath target.value false).trans
    ((congrArg (fun value => value.thenMap target.value) evaluation.arity_lower).trans
      (congrArg (rule.arity.change (left f)).thenMap prior.upper.symm))

/-- The pointwise arity evaluation supplies every whole datum of the transport square. -/
def motion : Motion (cap := capLift f) prior (left f) (right f) where
  index := movingIndex f
  sides side := if side then movingSecond f evaluation else movingFirst f
  guard := movingGuard f
  index_lower := index_lower f
  index_upper := index_upper f
  sides_over side := by cases side; exact first_index f; exact second_index f evaluation
  sides_guard side := by cases side; exact first_guard f; exact second_guard f evaluation
  sides_lower side := by cases side; exact first_lower f prior; exact second_lower f evaluation prior
  sides_upper side := by cases side; exact first_upper f; exact second_upper f evaluation

def transported : PreservationLine (capLift f) target (right f) :=
  transport (motion f evaluation prior) target.old.kan

section Roofs

variable {source : Model rule} (leftLeg : Arrow cap source) (marked : SignatureNativeDependentSorts.Marked leftLeg.old)

/-- Every original preservation witness rectifies after the actual marked path refinement. -/
def rectified : Cocycle (D := SignatureNativeGuardedCellModels.category rule)
    (SignatureNativeGuardedCellModels.Marked rule SignatureNativeDependentSorts.Marked) source target :=
  SignatureNativeGuardedCellRoofRectification.rectifyRoof ((capProjection f).thenMap leftLeg).preserves
    (transported f evaluation prior)
    (SignatureNativeGuardedJointMatching.jointKan_afterLeft (left f) (right f) leftLeg.old (jointKan f) marked)
    (SignatureNativeDependentSorts.Marked.thenMap _ _ (left_marked f) marked)

theorem rectified_old :
    SignatureNativeGuardedCellRoofRectification.oldRoof (rectified f evaluation prior leftLeg marked) =
      SignatureNativeGuardedRoofCompletion.complete ⟨cap.old, leftLeg.old, f, marked⟩ :=
  rfl

end Roofs

end
end NatCubical.Glue.Sections.SignatureNativeGuardedMappingPathTransport
