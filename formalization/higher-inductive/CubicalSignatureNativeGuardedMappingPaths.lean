import CubicalSignatureNativeDependentPathNames
import CubicalSignatureNativeGuardedCellModelsPullbacks

namespace NatCubical.Glue.Sections.SignatureNativeGuardedMappingPaths

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeGuardedCellModels (Rule Model Arrow)
open SignatureNativeGuardedCellModelsPullbacks (nativeCarrier)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativeDependentMappingPaths (indexTrajectory totalTrajectory)
open SignatureNativeGuardedCellRoofRectification (jointMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint applyPaths constant)

universe u

noncomputable section

variable {B : Context.{u}} {X Y : SignatureNativeDependentSorts.Model B}

/-- Actual whole arity evaluations on the dependent mapping path. These
retain the computed index, the original guard and the constant graph. -/
structure PathEvaluation (rule : Rule (nativeCarrier B)) (f : SignatureNativeDependentSorts.Arrow X Y) where
  arityPath : Map (rule.arity.space (SignatureNativeDependentMappingPaths.model f)) (paths (rule.arity.space Y))
  arity_lower : arityPath.thenMap (endpoint (rule.arity.space Y) false) =
    (rule.arity.change (SignatureNativeDependentMappingPaths.left f)).thenMap (rule.arity.change f)
  arity_upper : arityPath.thenMap (endpoint (rule.arity.space Y) true) =
    rule.arity.change (SignatureNativeDependentMappingPaths.right f)
  arity_index : arityPath.thenMap (applyPaths (rule.index Y)) =
    (rule.index (SignatureNativeDependentMappingPaths.model f)).thenMap (indexTrajectory f)
  guardPath : Map (faceContext (rule.arity.face (SignatureNativeDependentMappingPaths.model f)))
    (paths (faceContext (rule.arity.face Y)))
  guard_arity : guardPath.thenMap (applyPaths (inclusion (rule.arity.face Y))) =
    (inclusion (rule.arity.face (SignatureNativeDependentMappingPaths.model f))).thenMap arityPath
  guard_read : guardPath.thenMap (applyPaths (rule.boundary Y)) =
    (rule.boundary (SignatureNativeDependentMappingPaths.model f)).thenMap (totalTrajectory f)
  arity_graph : (rule.arity.change (SignatureNativeDependentMappingPaths.graph f)).thenMap arityPath =
    (rule.arity.change f).thenMap (constant (rule.arity.space Y))

private theorem applyPaths_endpoint {U V : Context.{u}} (map : Map U V) (side : Bool) :
    (applyPaths map).thenMap (endpoint V side) = (endpoint U side).thenMap map :=
  Map.equal_of_apply_eq fun point => map.natural point (CubeSub.close side)

private theorem constant_postcompose {U V : Context.{u}} (map : Map U V) :
    (constant U).thenMap (applyPaths map) = map.thenMap (constant V) :=
  Map.equal_of_apply_eq fun point => (map.natural point CubeSub.weaken).symm

variable {rule : Rule (nativeCarrier B)} {source target : Model rule}
  (arrow : Arrow source target) (evaluation : PathEvaluation rule arrow.old)

private abbrev apex := SignatureNativeDependentMappingPaths.model arrow.old
private abbrev first := SignatureNativeDependentMappingPaths.left arrow.old
private abbrev last := SignatureNativeDependentMappingPaths.right arrow.old
private abbrev diagonal := SignatureNativeDependentMappingPaths.graph arrow.old

private abbrev lowerValue := (rule.arity.change (first arrow)).thenMap source.value
private abbrev wholePath := evaluation.arityPath.thenMap (applyPaths target.value)

private theorem lowerValue_over :
    (lowerValue arrow).thenMap source.old.projection.value =
      (rule.index (apex arrow)).thenMap (first arrow).index.value :=
  (congrArg (rule.arity.change (first arrow)).thenMap source.over).trans
    (rule.index_natural (first arrow)).symm

private theorem wholePath_projects :
    (wholePath arrow evaluation).thenMap (applyPaths target.old.projection.value) =
      (rule.index (apex arrow)).thenMap (indexTrajectory arrow.old) :=
  (congrArg (fun value => evaluation.arityPath.thenMap (applyPaths value)) target.over).trans
    evaluation.arity_index

private theorem wholePath_lower :
    (wholePath arrow evaluation).thenMap (endpoint target.old.total.family.total false) =
      (lowerValue arrow).thenMap arrow.old.total.value :=
  (congrArg evaluation.arityPath.thenMap (applyPaths_endpoint target.value false)).trans
    ((congrArg (fun arity => arity.thenMap target.value) evaluation.arity_lower).trans
      (congrArg (rule.arity.change (first arrow)).thenMap arrow.preserves.symm))

private theorem wholePath_upper :
    (wholePath arrow evaluation).thenMap (endpoint target.old.total.family.total true) =
      (rule.arity.change (last arrow)).thenMap target.value :=
  (congrArg evaluation.arityPath.thenMap (applyPaths_endpoint target.value true)).trans
    (congrArg (fun arity => arity.thenMap target.value) evaluation.arity_upper)

private theorem lowerValue_guard :
    (inclusion (rule.arity.face (apex arrow))).thenMap (lowerValue arrow) =
      (rule.boundary (apex arrow)).thenMap (first arrow).total.value :=
  (congrArg (fun includeGuard => includeGuard.thenMap source.value)
      (rule.arity.guardMap_inclusion (first arrow)).symm).trans
    ((congrArg (rule.arity.guardMap (first arrow)).thenMap source.onBoundary).trans
      (rule.boundary_natural (first arrow)).symm)

private theorem wholePath_guard :
    (inclusion (rule.arity.face (apex arrow))).thenMap (wholePath arrow evaluation) =
      (rule.boundary (apex arrow)).thenMap (totalTrajectory arrow.old) :=
  (congrArg (fun arity => arity.thenMap (applyPaths target.value)) evaluation.guard_arity.symm).trans
    ((congrArg (fun value => evaluation.guardPath.thenMap (applyPaths value)) target.onBoundary).trans
      evaluation.guard_read)

private abbrev chosenName :=
  SignatureNativeDependentPathNames.name arrow.old (rule.index (apex arrow)) (lowerValue arrow)
    (wholePath arrow evaluation) (lowerValue_over arrow) (wholePath_lower arrow evaluation)
    (wholePath_projects arrow evaluation)

private theorem chosen_index :
    (chosenName arrow evaluation).thenMap (apex arrow).projection.value = rule.index (apex arrow) :=
  SignatureNativeDependentPathNames.name_index arrow.old _ _ _ _ _ _

private theorem chosen_left :
    (chosenName arrow evaluation).thenMap (first arrow).total.value = lowerValue arrow :=
  SignatureNativeDependentPathNames.name_left arrow.old _ _ _ _ _ _

private theorem chosen_trajectory :
    (chosenName arrow evaluation).thenMap (totalTrajectory arrow.old) = wholePath arrow evaluation :=
  SignatureNativeDependentPathNames.name_trajectory arrow.old _ _ _ _ _ _

private theorem chosen_right :
    (chosenName arrow evaluation).thenMap (last arrow).total.value =
      (rule.arity.change (last arrow)).thenMap target.value :=
  (SignatureNativeDependentPathNames.name_right arrow.old _ _ _ _ _ _).trans (wholePath_upper arrow evaluation)

/-- The actual small guarded mapping-path model, with the same computed
    native index and the whole specified boundary of its arity. -/
def model : Model rule where
  old := apex arrow
  value := chosenName arrow evaluation
  over := chosen_index arrow evaluation
  onBoundary :=
    SignatureNativeDependentPathNames.ext arrow.old
      ((congrArg (inclusion (rule.arity.face (apex arrow))).thenMap (chosen_index arrow evaluation)).trans
        (rule.boundary_over (apex arrow)).symm)
      ((congrArg (inclusion (rule.arity.face (apex arrow))).thenMap (chosen_left arrow evaluation)).trans
        (lowerValue_guard arrow))
      ((congrArg (inclusion (rule.arity.face (apex arrow))).thenMap (chosen_trajectory arrow evaluation)).trans
        (wholePath_guard arrow evaluation))

def left : Arrow (model arrow evaluation) source where
  old := first arrow
  preserves := chosen_left arrow evaluation

def right : Arrow (model arrow evaluation) target where
  old := last arrow
  preserves := chosen_right arrow evaluation

theorem model_trajectory :
    (model arrow evaluation).value.thenMap (totalTrajectory arrow.old) =
      evaluation.arityPath.thenMap (applyPaths target.value) :=
  chosen_trajectory arrow evaluation

theorem left_marked :
    SignatureNativeGuardedCellModels.Marked rule
      (fun {first next : SignatureNativeDependentSorts.Model B} (f : SignatureNativeDependentSorts.Arrow first next) =>
        SignatureNativeDependentSorts.Marked f) (left arrow evaluation) :=
  SignatureNativeDependentMappingPaths.left_marked arrow.old

def jointKan : Kan Cofibrations.original (jointMap (left arrow evaluation).old (right arrow evaluation).old) :=
  SignatureNativeDependentMappingPaths.jointKan arrow.old

private theorem diagonal_left_arity :
    (rule.arity.change (diagonal arrow)).thenMap (rule.arity.change (first arrow)) =
      Map.identityMap (rule.arity.space source.old) :=
  ((rule.arity.change_comp (diagonal arrow) (first arrow)).symm.trans
    (congrArg (fun move : SignatureNativeDependentSorts.Arrow source.old source.old => rule.arity.change move)
      (SignatureNativeDependentMappingPaths.graph_left arrow.old))).trans
    (rule.arity.change_id source.old)

private theorem diagonal_trajectory :
    (rule.arity.change (diagonal arrow)).thenMap (wholePath arrow evaluation) =
      (source.value.thenMap arrow.old.total.value).thenMap (constant target.old.total.family.total) :=
  (congrArg (fun map => map.thenMap (applyPaths target.value)) evaluation.arity_graph).trans
    ((congrArg (rule.arity.change arrow.old).thenMap (constant_postcompose target.value)).trans
      (congrArg (fun map => map.thenMap (constant target.old.total.family.total)) arrow.preserves.symm))

private theorem diagonal_preserves :
    source.value.thenMap (diagonal arrow).total.value =
      (rule.arity.change (diagonal arrow)).thenMap (model arrow evaluation).value := by
  apply SignatureNativeDependentPathNames.ext arrow.old
  · have graphOver :
        (source.value.thenMap (diagonal arrow).total.value).thenMap (apex arrow).projection.value =
          (source.value.thenMap source.old.projection.value).thenMap (diagonal arrow).index.value :=
        Map.equal_of_apply_eq fun point => ((diagonal arrow).commutes_at (source.value.apply point)).symm
    exact graphOver.trans
      ((congrArg (fun map => map.thenMap (diagonal arrow).index.value) source.over).trans
        ((rule.index_natural (diagonal arrow)).trans
          (congrArg (rule.arity.change (diagonal arrow)).thenMap (chosen_index arrow evaluation)).symm))
  · have graphLower :
        (source.value.thenMap (diagonal arrow).total.value).thenMap (first arrow).total.value = source.value :=
        Map.equal_of_apply_eq fun point =>
          congrArg (fun move => move.total.value.apply (source.value.apply point))
            (SignatureNativeDependentMappingPaths.graph_left arrow.old)
    exact graphLower.trans
      ((congrArg (fun map => map.thenMap source.value) (diagonal_left_arity arrow)).symm.trans
        (congrArg (rule.arity.change (diagonal arrow)).thenMap (chosen_left arrow evaluation)).symm)
  · have graphWhole :
        (source.value.thenMap (diagonal arrow).total.value).thenMap (totalTrajectory arrow.old) =
          (source.value.thenMap arrow.old.total.value).thenMap (constant target.old.total.family.total) :=
        Map.equal_of_apply_eq fun point =>
          SignatureNativeDependentMappingPaths.trajectory_graph arrow.old (source.value.apply point)
    exact graphWhole.trans
      ((diagonal_trajectory arrow evaluation).symm.trans
        (congrArg (rule.arity.change (diagonal arrow)).thenMap (chosen_trajectory arrow evaluation)).symm)

/-- The strict graph names the original constructor over the constant
    trajectory and retains its entire guarded value. -/
def graph : Arrow source (model arrow evaluation) where
  old := diagonal arrow
  preserves := diagonal_preserves arrow evaluation

theorem graph_left : (graph arrow evaluation).thenMap (left arrow evaluation) = Arrow.id source :=
  Arrow.ext (SignatureNativeDependentMappingPaths.graph_left arrow.old)

theorem graph_right : (graph arrow evaluation).thenMap (right arrow evaluation) = arrow :=
  Arrow.ext (SignatureNativeDependentMappingPaths.graph_right arrow.old)

end
end NatCubical.Glue.Sections.SignatureNativeGuardedMappingPaths
