import CubicalSignatureNativePreservingRoofComparison

namespace NatCubical.Glue.Sections.SignatureNativePreservingRoofTriangles

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentHypercovers (hypercovers)
open SignatureNativeSmallAttachmentRoofConnector (Roof paired normalKan normalProject towardLeft towardRight)
open SignatureNativeSmallAttachmentRoofConnectorModels (normalRoof normalLeft normalRight)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureNativePreservingRoofComparison
  (input pairProject pairChoice sideStock sideAlternate sideStock_keeps sideAlternate_keeps stockEndpoint alternateEndpoint
   track track_start track_finish)
open SignatureNativePreservingPathFactorization (forget finish forget_marked)
open SignatureNativePreservingPathChart (physical physical_forget physical_finish)
open SignatureNativeSameCarrierNamedConnector (model toFirst toNext sourceIso read_first read_next)
open SignatureNativeSameCarrierConnector (lower upper both_match)
open SignatureNativeJointMappingPathFactorization (pairLeft pairRight)
open SignatureNativeSmallKanDisplay (encode_decode)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)} (R : Roof arity cell (X := X) (Y := Y))
  (motion : ReifiedMotion arity cell R)
  (leftKeeps : R.left.display.value.Preserves R.apex.family.kan X.family.kan)
  (rightKeeps : R.right.display.value.Preserves R.apex.family.kan Y.family.kan)

abbrev stock := normalRoof arity cell motion.physicalLine motion.small

abbrev alternate : Roof arity cell (X := X) (Y := Y) where
  apex := SignatureNativePreservingRoofComparison.alternate arity cell R rightKeeps
  left := (forget (attachment arity cell) R.right rightKeeps).thenDo R.left
  right := finish (attachment arity cell) R.right rightKeeps
  cover := (hypercovers (attachment arity cell)).composition
    (forget_marked (attachment arity cell) R.right rightKeeps) R.cover

private abbrev physicalIndex := pairProject arity cell R
private abbrev physicalPair := paired arity cell R

abbrev source := model arity cell R.apex.old (physicalPair arity cell R) (physicalIndex arity cell R) motion.small
  (sideStock arity cell R) (sideAlternate arity cell R rightKeeps) (pairChoice arity cell R)
  (sideStock_keeps arity cell R) (sideAlternate_keeps arity cell R leftKeeps rightKeeps)
  (normalKan arity cell R) (track arity cell R motion) (track_start arity cell R motion)

abbrev towardStock := toFirst arity cell R.apex.old (physicalPair arity cell R) (physicalIndex arity cell R)
  (stockEndpoint arity cell R motion) motion.small (sideStock arity cell R) (sideAlternate arity cell R rightKeeps)
  (pairChoice arity cell R) (sideStock_keeps arity cell R) (sideAlternate_keeps arity cell R leftKeeps rightKeeps)
  (normalKan arity cell R) (track arity cell R motion) (track_start arity cell R motion)

abbrev towardAlternate := toNext arity cell R.apex.old (physicalPair arity cell R) (physicalIndex arity cell R)
  (alternateEndpoint arity cell R rightKeeps) motion.small (sideStock arity cell R) (sideAlternate arity cell R rightKeeps)
  (pairChoice arity cell R) (sideStock_keeps arity cell R) (sideAlternate_keeps arity cell R leftKeeps rightKeeps)
  (normalKan arity cell R) (track arity cell R motion) (track_start arity cell R motion) (track_finish arity cell R motion)

private abbrev chart := sourceIso arity cell R.apex.old (physicalPair arity cell R) (physicalIndex arity cell R)
  motion.small (sideStock arity cell R) (sideAlternate arity cell R rightKeeps) (pairChoice arity cell R)
  (sideStock_keeps arity cell R) (sideAlternate_keeps arity cell R leftKeeps rightKeeps)
  (normalKan arity cell R) (track arity cell R motion) (track_start arity cell R motion)

private theorem stock_left :
    (stockEndpoint arity cell R motion).chart.forward.thenMap (stock arity cell R motion).left.value =
      (towardLeft arity cell R).value :=
  congrArg (fun map => map.thenMap (towardLeft arity cell R).value) (encode_decode (normalProject arity cell R) motion.small)

private theorem stock_right :
    (stockEndpoint arity cell R motion).chart.forward.thenMap (stock arity cell R motion).right.value =
      (towardRight arity cell R).value :=
  congrArg (fun map => map.thenMap (towardRight arity cell R).value) (encode_decode (normalProject arity cell R) motion.small)

private theorem alternate_left :
    (alternateEndpoint arity cell R rightKeeps).chart.forward.thenMap (alternate arity cell R rightKeeps).left.value =
      (towardLeft arity cell R).value :=
  congrArg (fun map => map.thenMap R.left.value) (physical_forget (attachment arity cell) R.right rightKeeps)

private theorem alternate_right :
    (alternateEndpoint arity cell R rightKeeps).chart.forward.thenMap (alternate arity cell R rightKeeps).right.value =
      (towardRight arity cell R).value :=
  physical_finish (attachment arity cell) R.right rightKeeps

private theorem first_chart :
    (chart arity cell R motion leftKeeps rightKeeps).backward.thenMap
      ((lower (physicalPair arity cell R) (physicalIndex arity cell R)).value.thenMap
        (stockEndpoint arity cell R motion).chart.forward) =
      (towardStock arity cell R motion leftKeeps rightKeeps).value :=
  read_first arity cell R.apex.old (physicalPair arity cell R) (physicalIndex arity cell R)
    (stockEndpoint arity cell R motion) motion.small (sideStock arity cell R) (sideAlternate arity cell R rightKeeps)
    (pairChoice arity cell R) (sideStock_keeps arity cell R) (sideAlternate_keeps arity cell R leftKeeps rightKeeps)
    (normalKan arity cell R) (track arity cell R motion) (track_start arity cell R motion)

private theorem next_chart :
    (chart arity cell R motion leftKeeps rightKeeps).backward.thenMap
      ((upper (physicalPair arity cell R) (physicalIndex arity cell R)).value.thenMap
        (alternateEndpoint arity cell R rightKeeps).chart.forward) =
      (towardAlternate arity cell R motion leftKeeps rightKeeps).value :=
  read_next arity cell R.apex.old (physicalPair arity cell R) (physicalIndex arity cell R)
    (alternateEndpoint arity cell R rightKeeps) motion.small (sideStock arity cell R) (sideAlternate arity cell R rightKeeps)
    (pairChoice arity cell R) (sideStock_keeps arity cell R) (sideAlternate_keeps arity cell R leftKeeps rightKeeps)
    (normalKan arity cell R) (track arity cell R motion) (track_start arity cell R motion) (track_finish arity cell R motion)

theorem fixed_left :
    (towardStock arity cell R motion leftKeeps rightKeeps).thenDo (stock arity cell R motion).left =
      (towardAlternate arity cell R motion leftKeeps rightKeeps).thenDo (alternate arity cell R rightKeeps).left := by
  apply Arrow.ext
  · exact congrArg (P.models.thenDo (P.models.id R.apex.old)) (P.models.id_then R.left.old).symm
  · let sourceChart := (chart arity cell R motion leftKeeps rightKeeps).backward
    let l := (lower (physicalPair arity cell R) (physicalIndex arity cell R)).value
    let r := (upper (physicalPair arity cell R) (physicalIndex arity cell R)).value
    have jointRead : l.thenMap (towardLeft arity cell R).value = r.thenMap (towardLeft arity cell R).value :=
      congrArg (fun map => map.thenMap (pairLeft (leftBase := arity.change R.left.old) (leftOver := X.project)
        (rightBase := arity.change R.right.old) (rightOver := Y.project)).value)
        (both_match (physicalPair arity cell R) (physicalIndex arity cell R))
    exact ((congrArg (fun map => map.thenMap (stock arity cell R motion).left.value)
      (first_chart arity cell R motion leftKeeps rightKeeps).symm).trans
        (congrArg (sourceChart.thenMap l).thenMap (stock_left arity cell R motion))).trans
      ((congrArg sourceChart.thenMap jointRead).trans
        ((congrArg (sourceChart.thenMap r).thenMap (alternate_left arity cell R rightKeeps).symm).trans
          (congrArg (fun map => map.thenMap (alternate arity cell R rightKeeps).left.value)
            (next_chart arity cell R motion leftKeeps rightKeeps))))

theorem fixed_right :
    (towardStock arity cell R motion leftKeeps rightKeeps).thenDo (stock arity cell R motion).right =
      (towardAlternate arity cell R motion leftKeeps rightKeeps).thenDo (alternate arity cell R rightKeeps).right := by
  apply Arrow.ext
  · exact congrArg (P.models.thenDo (P.models.id R.apex.old)) (P.models.then_id R.right.old).symm
  · let sourceChart := (chart arity cell R motion leftKeeps rightKeeps).backward
    let l := (lower (physicalPair arity cell R) (physicalIndex arity cell R)).value
    let r := (upper (physicalPair arity cell R) (physicalIndex arity cell R)).value
    have jointRead : l.thenMap (towardRight arity cell R).value = r.thenMap (towardRight arity cell R).value :=
      congrArg (fun map => map.thenMap (pairRight (leftBase := arity.change R.left.old) (leftOver := X.project)
        (rightBase := arity.change R.right.old) (rightOver := Y.project)).value)
        (both_match (physicalPair arity cell R) (physicalIndex arity cell R))
    exact ((congrArg (fun map => map.thenMap (stock arity cell R motion).right.value)
      (first_chart arity cell R motion leftKeeps rightKeeps).symm).trans
        (congrArg (sourceChart.thenMap l).thenMap (stock_right arity cell R motion))).trans
      ((congrArg sourceChart.thenMap jointRead).trans
        ((congrArg (sourceChart.thenMap r).thenMap (alternate_right arity cell R rightKeeps).symm).trans
          (congrArg (fun map => map.thenMap (alternate arity cell R rightKeeps).right.value)
            (next_chart arity cell R motion leftKeeps rightKeeps))))

end
end NatCubical.Glue.Sections.SignatureNativePreservingRoofTriangles
