import CubicalSignatureNativeCheckedTorusRoofPostMotion
import CubicalSignatureNativeSmallAttachmentStationaryCommonRoof

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofPostStationaryComparison

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentModels (Arrow Model)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallAttachmentRoofConnector
  (Roof Marks paired physical geometricName normalProject normalKan towardLeft towardRight)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureNativeCheckedTorusRoofGraphFunctor (posts postRaw)
open SignatureNativeCheckedTorusRoofPostMatching (step)
open SignatureNativeJointMappingPathFactorization (pairIndex pairKan)
open SignatureNativeSmallAttachmentStationaryCommonRoof (common endpoint)
open SignatureNativeSmallAttachmentPhysicalMotion (startTerm)
open SignatureNativeCheckedTorusShapeKanBridge (nameArrow)
open SignatureNativePrefixRelativeMapSpaces (Product tensor snd)
open SignatureNativeStationaryJointPath (action action_evaluate)
open SignatureNativeSmallKanDisplay (decode encode iso)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open BoundSides (CubeSub)

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)

private abbrev cell := Globular.{u}
private abbrev attached := attachment site.input cell

variable {X Y : Model (attached site)}

private abbrev joint (R : Roof site.input cell (X := X) (Y := Y)) := paired site.input cell R

private abbrev index (R : Roof site.input cell (X := X) (Y := Y)) :=
  pairIndex (leftBase := site.input.change R.left.old) (rightBase := site.input.change R.right.old)
    (leftOver := X.project) (rightOver := Y.project)

private abbrev whole (R : Roof site.input cell (X := X) (Y := Y)) :=
  SignatureNativeStationaryJointPath.project (joint site R) (index site R)

private abbrev size {R : Roof site.input cell (X := X) (Y := Y)} (M : ReifiedMotion site.input cell R) :=
  SignatureNativeStationaryJointPath.small (joint site R) M.small

private abbrev chosen (R : Roof site.input cell (X := X) (Y := Y)) :=
  SignatureNativeStationaryJointPath.kan (joint site R) (index site R) (normalKan site.input cell R) (pairKan X.family.kan Y.family.kan)

private abbrev read {R : Roof site.input cell (X := X) (Y := Y)} (M : ReifiedMotion site.input cell R) :=
  (decode (whole site R) (size site M)).value

private abbrev write {R : Roof site.input cell (X := X) (Y := Y)} (M : ReifiedMotion site.input cell R) :=
  (encode (whole site R) (size site M)).value

private abbrev rawName {R : Roof site.input cell (X := X) (Y := Y)} (M : ReifiedMotion site.input cell R) :=
  SignatureNativeStationaryJointPath.name (joint site R) (geometricName site.input cell R) M.physicalLine M.physicalStarts

private def term {R : Roof site.input cell (X := X) (Y := Y)} (M : ReifiedMotion site.input cell R) :
    FamilyMap (snd cell (site.input.space R.apex.old)) (whole site R) (Map.identityMap _) where
  value := rawName site M
  over point := (startTerm site.input cell R).over point

private theorem name_at {R : Roof site.input cell (X := X) (Y := Y)} (M : ReifiedMotion site.input cell R)
    {d : Nat} (point : ((attached site).total R.apex.old).At d) :
    (common site.input cell M).apex.name.value.apply point = (write site M).apply ((rawName site M).apply point.swap) := rfl

private theorem left_read {R : Roof site.input cell (X := X) (Y := Y)} (M : ReifiedMotion site.input cell R)
    {d : Nat} (point : (common site.input cell M).apex.total.At d) :
    (common site.input cell M).left.value.apply point =
      (towardLeft site.input cell R).value.apply ((read site M).apply point).val.1 :=
  (congrArg (fun map => map.apply ((endpoint site.input cell M false).value.apply point)) M.left_map).trans
    (congrArg (towardLeft site.input cell R).value.apply
      ((iso (normalProject site.input cell R) M.small).forward_backward ((read site M).apply point).val.1))

private theorem right_read {R : Roof site.input cell (X := X) (Y := Y)} (M : ReifiedMotion site.input cell R)
    {d : Nat} (point : (common site.input cell M).apex.total.At d) :
    (common site.input cell M).right.value.apply point =
      (towardRight site.input cell R).value.apply ((read site M).apply point).val.1 :=
  (congrArg (fun map => map.apply ((endpoint site.input cell M false).value.apply point)) M.right_map).trans
    (congrArg (towardRight site.input cell R).value.apply
      ((iso (normalProject site.input cell R) M.small).forward_backward ((read site M).apply point).val.1))

variable {Z : Model (attached site)} {R : Roof site.input cell (X := X) (Y := Y)}
  (along : Arrow Y Z) (M : ReifiedMotion site.input cell R)

private abbrev T := SignatureNativeCheckedTorusRoofPostMotion.target site along (R := R)

variable (targetSmall : Small.{u} (physical site.input cell (T site along (R := R))))

abbrev transported := SignatureNativeCheckedTorusRoofPostMotion.reified site along M targetSmall

attribute [local irreducible] SignatureNativeCheckedTorusRoofPostMotion.reified

private theorem name_congr {E B N : Context.{u}} {over : Map E B} {base : Map N E}
    {first next : RelativeMapHomotopy (base.thenMap over) over} (same : first = next)
    (firstStarts : (first.atEnd false).value = base) (nextStarts : (next.atEnd false).value = base) :
    SignatureNativeStationaryJointPath.name over base first firstStarts =
      SignatureNativeStationaryJointPath.name over base next nextStarts := by
  cases same
  rfl

private abbrev raw := action (step site R along)

private theorem name_reads : (rawName site M).thenMap (raw site along (R := R)) =
    rawName site (transported site along M targetSmall) :=
  (SignatureNativeCheckedTorusRoofPostMotion.stationary_name site along M).trans
    (name_congr (SignatureNativeCheckedTorusRoofPostMotion.reified_reads site along M targetSmall)
      (transported site along M targetSmall).physicalStarts (SignatureNativeCheckedTorusRoofPostMotion.starts site along M)).symm

private def family : FamilyMap (whole site R)
    (common site.input cell (transported site along M targetSmall)).apex.project
    (site.input.change (P.models.id R.apex.old)) where
  value := (raw site along (R := R)).thenMap (write site (transported site along M targetSmall))
  over point := (congrArg (fun map => map.apply ((whole site R).apply point)) (site.input.change_id R.apex.old)).symm

private def swap {A B : Context.{u}} : Map (Product A B) (Product B A) := ⟨Prod.swap, fun _ _ => rfl⟩

private theorem move_reads : (term site M).value.thenMap (family site along M targetSmall).value =
    (tensor (Map.identityMap cell) (site.input.change (P.models.id R.apex.old))).thenMap
      (swap.thenMap (common site.input cell (transported site along M targetSmall)).apex.name.value) := by
  apply Map.equal_of_apply_eq
  intro d point
  let N := transported site along M targetSmall
  calc
    _ = (write site N).apply ((rawName site N).apply point) :=
      congrArg (fun map => (write site N).apply (map.apply point)) (name_reads site along M targetSmall)
    _ = (common site.input cell N).apex.name.value.apply point.swap := (name_at site N point.swap).symm
    _ = _ := congrArg (fun value => (common site.input cell N).apex.name.value.apply (value, point.1))
      (congrArg (fun map => map.apply point.2) (site.input.change_id R.apex.old)).symm

private def move : Arrow (common site.input cell M).apex
    (common site.input cell (transported site along M targetSmall)).apex :=
  nameArrow site.input cell R.apex.old (whole site R) (size site M) (chosen site R) (term site M)
    (P.models.id R.apex.old) (family site along M targetSmall) (move_reads site along M targetSmall)

private theorem move_left :
    (move site along M targetSmall).thenDo (common site.input cell (transported site along M targetSmall)).left =
      (posts site along (common site.input cell M)).left := by
  refine Arrow.ext ?_ ?_
  · let N := transported site along M targetSmall
    change P.models.thenDo (P.models.id R.apex.old) (P.models.thenDo (P.models.id R.apex.old) N.left.start.old) =
      P.models.thenDo (P.models.id R.apex.old) M.left.start.old
    rw [P.models.id_then, N.left_old, M.left_old] <;> rfl
  · apply Map.equal_of_apply_eq
    intro d point
    let N := transported site along M targetSmall
    let value := (raw site along (R := R)).apply ((read site M).apply point)
    have cancel := congrArg (fun p => (towardLeft site.input cell (T site along (R := R))).value.apply p.val.1)
      ((iso (whole site (T site along (R := R))) (size site N)).forward_backward value)
    exact (left_read site N ((move site along M targetSmall).value.apply point)).trans
      (cancel.trans (left_read site M point).symm)

private theorem move_right :
    (move site along M targetSmall).thenDo (common site.input cell (transported site along M targetSmall)).right =
      (posts site along (common site.input cell M)).right := by
  refine Arrow.ext ?_ ?_
  · let N := transported site along M targetSmall
    change P.models.thenDo (P.models.id R.apex.old) (P.models.thenDo (P.models.id R.apex.old) N.right.start.old) =
      P.models.thenDo (P.models.thenDo (P.models.id R.apex.old) M.right.start.old) along.old
    simp only [P.models.id_then, N.right_old, M.right_old] <;> rfl
  · apply Map.equal_of_apply_eq
    intro d point
    let N := transported site along M targetSmall
    let source := (read site M).apply point
    let value := (raw site along (R := R)).apply source
    have cancel := congrArg (fun p => (towardRight site.input cell (T site along (R := R))).value.apply p.val.1)
      ((iso (whole site (T site along (R := R))) (size site N)).forward_backward value)
    exact (right_read site N ((move site along M targetSmall).value.apply point)).trans (cancel.trans
      ((along.value.natural source.val.1.val.2 (CubeSub.close true)).trans
        (congrArg along.value.apply (right_read site M point)).symm))

/-- Transport the common stationary roof itself, not just its two time
    values. The strict refinement retains both complete exterior legs. -/
def comparison : Cocycle.Refinement (@Marks K P site.input cell)
    (posts site along (common site.input cell M)) (common site.input cell (transported site along M targetSmall)) :=
  ⟨move site along M targetSmall, move_left site along M targetSmall, move_right site along M targetSmall⟩

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofPostStationaryComparison
