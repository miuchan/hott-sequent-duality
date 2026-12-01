import CubicalRussellCompositionPull
import CubicalPresheafLineContractionMap
import CubicalGlueComparisonKan

namespace NatCubical.Glue.Sections.Russell.CompositionInput

open BoundSides (CubeSub)

variable (input : CompositionInput.{u} d) (sub : CubeSub d e)

theorem faceParameter_pull {f : Nat} (base : (input.pull sub).glueData.Base.At f)
    (before : (input.pull sub).extent.asFace.holds base.1)
    (after : input.extent.asFace.holds ((input.capRestriction sub).value.apply base).1) :
    (input.extent.restrictMap sub).apply ((input.pull sub).faceParameter base before) =
      input.faceParameter ((input.capRestriction sub).value.apply base) after :=
  Subtype.ext ((input.capRestriction sub).over base).symm

theorem reversedAt_pull {f : Nat} (parameter : (input.pull sub).exterior.At f) :
    (input.extent.cylinderMap sub).apply ((input.pull sub).reversedAt parameter) =
      input.reversedAt ((input.extent.restrictMap sub).apply parameter) :=
  ((input.extent.cylinderMap sub).natural ((input.pull sub).extent.lineAt parameter) (reverseLineSub f)).symm.trans
    (congrArg (fun value => input.cylinder.restrict value (reverseLineSub f)) (input.extent.cylinder_line sub parameter))

theorem lowerMember_pull {f : Nat} (base : (input.pull sub).glueData.Base.At f)
    (before : (input.pull sub).extent.asFace.holds base.1)
    (after : input.extent.asFace.holds ((input.capRestriction sub).value.apply base).1) :
    (input.lowerRestriction sub).value.apply ((input.pull sub).lowerMember base before) =
      input.lowerMember ((input.capRestriction sub).value.apply base) after := by
  let localMember := (input.pull sub).lowerMember base before
  let beforeMap := input.lowerRestriction sub
  let movedBase := (input.capRestriction sub).value.apply base
  apply input.lowerToCapLift.ext
  · exact (beforeMap.over localMember).trans
      ((congrArg (input.extent.restrictMap sub).apply ((input.pull sub).lowerMember_over base before)).trans
        ((input.faceParameter_pull sub base before after).trans (input.lowerMember_over movedBase after).symm))
  · exact (input.lowerToCap_pull sub localMember).symm.trans
      ((congrArg (input.capRestriction sub).value.apply ((input.pull sub).lowerMember_value base before)).trans
        (input.lowerMember_value movedBase after).symm)

theorem embedLower_pull {f : Nat} (base : (input.pull sub).glueData.Base.At f)
    (before : (input.pull sub).extent.asFace.holds base.1)
    (after : input.extent.asFace.holds ((input.capRestriction sub).value.apply base).1) :
    (input.lineRestriction sub).value.apply ((input.pull sub).embedLower base before) =
      input.embedLower ((input.capRestriction sub).value.apply base) after :=
  (input.lineRestriction_lower sub ((input.pull sub).lowerMember base before)).trans
    (congrArg input.fromLower.value.apply (input.lowerMember_pull sub base before after))

theorem projectLower_pull {f : Nat} (parameter : (input.pull sub).exterior.At f)
    (value : (input.pull sub).lineType.family.total.At f)
    (before : value.1 = ((input.pull sub).extent.endMap false).apply parameter)
    (after : ((input.lineRestriction sub).value.apply value).1 =
      (input.extent.endMap false).apply ((input.extent.restrictMap sub).apply parameter)) :
    (input.capRestriction sub).value.apply ((input.pull sub).projectLower parameter value before) =
      input.projectLower ((input.extent.restrictMap sub).apply parameter) ((input.lineRestriction sub).value.apply value) after := by
  let left := (input.pull sub).lowerLift.lift parameter value before
  let newName := (input.extent.restrictMap sub).apply parameter
  let newValue := (input.lineRestriction sub).value.apply value
  let right := input.lowerLift.lift newName newValue after
  have same : (input.lowerRestriction sub).value.apply left = right := by
    apply input.lowerLift.ext
    · exact ((input.lowerRestriction sub).over left).trans
        ((congrArg (input.extent.restrictMap sub).apply ((input.pull sub).lowerLift.lift_parameter parameter value before)).trans
          (input.lowerLift.lift_parameter newName newValue after).symm)
    · exact (input.lineRestriction_lower sub left).symm.trans
        ((congrArg (input.lineRestriction sub).value.apply ((input.pull sub).lowerLift.lift_value parameter value before)).trans
          (input.lowerLift.lift_value newName newValue after).symm)
  exact (input.lowerToCap_pull sub left).trans (congrArg input.lowerToCap.value.apply same)

theorem upperLift_pull {f : Nat} (parameter : (input.pull sub).exterior.At f)
    (value : (input.pull sub).lineType.family.total.At f)
    (before : value.1 = ((input.pull sub).extent.endMap true).apply parameter)
    (after : ((input.lineRestriction sub).value.apply value).1 =
      (input.extent.endMap true).apply ((input.extent.restrictMap sub).apply parameter)) :
    (input.upperRestriction sub).value.apply ((input.pull sub).upperLift.lift parameter value before) =
      input.upperLift.lift ((input.extent.restrictMap sub).apply parameter) ((input.lineRestriction sub).value.apply value) after := by
  let left := (input.pull sub).upperLift.lift parameter value before
  let newName := (input.extent.restrictMap sub).apply parameter
  let newValue := (input.lineRestriction sub).value.apply value
  apply input.upperLift.ext
  · exact ((input.upperRestriction sub).over left).trans
      ((congrArg (input.extent.restrictMap sub).apply ((input.pull sub).upperLift.lift_parameter parameter value before)).trans
        (input.upperLift.lift_parameter newName newValue after).symm)
  · exact (input.lineRestriction_upper sub left).symm.trans
      ((congrArg (input.lineRestriction sub).value.apply ((input.pull sub).upperLift.lift_value parameter value before)).trans
        (input.upperLift.lift_value newName newValue after).symm)

section FibreExtensionPull

variable {f : Nat} (base : (input.pull sub).glueData.Base.At f)
variable (before : (input.pull sub).extent.asFace.holds base.1)
variable (after : input.extent.asFace.holds ((input.capRestriction sub).value.apply base).1)
variable {extent : Extent f} (boundary : Data.FibreBoundary (data := (input.pull sub).glueData) base extent)

private theorem fibreLine_pull :
    (input.extent.cylinderMap sub).apply ((input.pull sub).reversedAt ((input.pull sub).faceParameter base before)) =
      input.reversedAt (input.faceParameter ((input.capRestriction sub).value.apply base) after) :=
  (input.reversedAt_pull sub ((input.pull sub).faceParameter base before)).trans
    (congrArg input.reversedAt (input.faceParameter_pull sub base before after))

theorem lineBoundary_pull :
    HEq ((input.lineRestriction sub).mapLineFibreBoundary (input.lineRestriction_preserves sub)
      ((input.pull sub).toLineFibreBoundary base before boundary))
      (input.toLineFibreBoundary ((input.capRestriction sub).value.apply base) after
        ((input.rawDataComparison sub).mapFibreBoundary boundary)) := by
  apply LineFibreBoundary.heq_fields (input.fibreLine_pull sub base before after)
    (input.embedLower_pull sub base before after) rfl
  · intro n next previous moved
    exact input.lineRestriction_upper sub (boundary.piece.value next previous)
  · intro n next previous moved
    exact input.embedLower_pull sub (boundary.path.value next previous) _ _

theorem extendLine_pull (allowed : Cofibrations.original.allows extent) :
    HEq ((input.lineRestriction sub).mapLineFibrePoint (input.lineRestriction_preserves sub)
      ((input.pull sub).extendLine base before allowed boundary))
      (input.extendLine ((input.capRestriction sub).value.apply base) after allowed
        ((input.rawDataComparison sub).mapFibreBoundary boundary)) := by
  let lineMaps := input.lineRestriction sub
  let preservation : lineMaps.Preserves (input.pull sub).lineType.kan input.lineType.kan :=
    input.lineRestriction_preserves sub
  let named := (input.pull sub).embedLower_targetAt base before
  let first := (input.pull sub).toLineFibreBoundary base before boundary
  let targetName := input.embedLower_targetAt ((input.capRestriction sub).value.apply base) after
  refine (heq_of_eq (FamilyMap.Preserves.extendLineFibre lineMaps preservation named first allowed)).trans ?_
  exact LineFibreBoundary.extend_congr (input.fibreLine_pull sub base before after)
    (input.embedLower_pull sub base before after) rfl (input.lineBoundary_pull sub base before after boundary)
    (lineMaps.endpointAt named) targetName allowed allowed

private theorem projectLower_equal {n : Nat} {first next : input.exterior.At n} {left right : input.lineType.family.total.At n}
    (sites : first = next) (members : left = right)
    (leftAt : left.1 = (input.extent.endMap false).apply first)
    (rightAt : right.1 = (input.extent.endMap false).apply next) :
    input.projectLower first left leftAt = input.projectLower next right rightAt := by
  subst next right
  rfl

theorem fibreExtension_preserves :
    (input.rawDataComparison sub).PreservesFibreExtension (input.pull sub).fibreExtension input.fibreExtension := by
  intro n base extent before after allowed boundary
  let newInput := input.pull sub
  let movePart := input.partRestriction sub
  let moveBase := input.capRestriction sub
  let moveLine := input.lineRestriction sub
  let moveFace := input.extent.restrictMap sub
  let oldBase := moveBase.value.apply base
  let oldBoundary := (input.rawDataComparison sub).mapFibreBoundary boundary
  let newPoint := newInput.extendLine base before allowed boundary
  let oldPoint := input.extendLine oldBase after allowed oldBoundary
  let newSite := newInput.faceParameter base before
  let oldSite := input.faceParameter oldBase after
  have sites : moveFace.apply newSite = oldSite := input.faceParameter_pull sub base before after
  have lines := input.fibreLine_pull sub base before after
  have targets := input.embedLower_pull sub base before after
  have points := input.extendLine_pull sub base before after boundary allowed
  have sourceEq : moveLine.value.apply newPoint.source = oldPoint.source :=
    LineFibrePoint.source_heq lines targets points
  have pathEq : moveLine.value.apply newPoint.path = oldPoint.path :=
    LineFibrePoint.path_heq lines targets points
  apply Prod.ext
  · let newPiece := newInput.projectPiece base before newPoint
    let oldPiece := input.projectPiece oldBase after oldPoint
    change movePart.value.apply newPiece = oldPiece
    apply input.upperLift.ext
    · exact ((input.upperRestriction sub).over newPiece).trans
        ((congrArg moveFace.apply (newInput.projectPiece_parameter base before newPoint)).trans
          (sites.trans (input.projectPiece_parameter oldBase after oldPoint).symm))
    · exact (input.lineRestriction_upper sub newPiece).symm.trans
        ((congrArg moveLine.value.apply (newInput.projectPiece_member base before newPoint)).trans
          (sourceEq.trans (input.projectPiece_member oldBase after oldPoint).symm))
  · let newPathSite := newInput.exterior.restrict newSite CubeSub.weaken
    let oldPathSite := input.exterior.restrict oldSite CubeSub.weaken
    have atNew : newPoint.path.1 = (newInput.extent.endMap false).apply newPathSite :=
      newPoint.pathAt.trans
        ((congrArg (fun parameter => newInput.cylinder.restrict parameter CubeSub.weaken)
          (newInput.reversedAt_end newSite true)).trans ((newInput.extent.endMap false).natural newSite _))
    have atOld : oldPoint.path.1 = (input.extent.endMap false).apply oldPathSite :=
      oldPoint.pathAt.trans
        ((congrArg (fun parameter => input.cylinder.restrict parameter CubeSub.weaken)
          (input.reversedAt_end oldSite true)).trans ((input.extent.endMap false).natural oldSite _))
    have pathSite : moveFace.apply newPathSite = oldPathSite :=
      (moveFace.natural newSite CubeSub.weaken).symm.trans
        (congrArg (fun parameter => input.exterior.restrict parameter CubeSub.weaken) sites)
    have atMoved := (congrArg Sigma.fst pathEq).trans
      (atOld.trans (congrArg (input.extent.endMap false).apply pathSite.symm))
    change moveBase.value.apply (newInput.projectLower newPathSite newPoint.path atNew) =
      input.projectLower oldPathSite oldPoint.path atOld
    exact (input.projectLower_pull sub newPathSite newPoint.path atNew atMoved).trans
      (input.projectLower_equal pathSite pathEq atMoved atOld)

end FibreExtensionPull

end NatCubical.Glue.Sections.Russell.CompositionInput
