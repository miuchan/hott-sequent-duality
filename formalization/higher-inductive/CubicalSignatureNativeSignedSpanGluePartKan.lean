import CubicalSignatureNativeSignedSpanGlueData
import CubicalLiftedBoxes

namespace NatCubical.Glue.Sections.SignatureNativeSignedSpanGluePartKan

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model)
open SignatureNativeSignedSpanGlueData (face sign sign_restrict endpoint sign_endpoint part partProjection partChart partLift)

universe u

noncomputable section

variable {A : Context.{u}} (ends : Bool → Model A)

private theorem named {d : Nat} (point : (face A).context.At d) (side : Bool) (same : sign A point = side) :
    (endpoint A side).apply point.val.1 = point :=
  (congrArg (fun tag => (endpoint A tag).apply point.val.1) same.symm).trans
    (SignatureNativeSignedSpanGlueData.endpoint_sign A point)

private def sideBox {d : Nat} (box : Box (partProjection ends) d) (side : Bool)
    (same : sign A box.parameter = side) : Box (ends side).family.projection d :=
  (partLift ends side).liftBox box box.parameter.val.1 (named box.parameter side same)

private theorem sideBox_projects {d : Nat} (box : Box (partProjection ends) d) (side : Bool)
    (same : sign A box.parameter = side) : (partChart ends side).mapBox (sideBox ends box side same) = box :=
  (partLift ends side).liftBox_projects box box.parameter.val.1 (named box.parameter side same)

private def composeAt {d : Nat} (box : Box (partProjection ends) d) (side : Bool)
    (same : sign A box.parameter = side) (allowed : Cofibrations.original.allows box.extent) : (part ends).At d :=
  (partChart ends side).value.apply ((ends side).kan.compose (sideBox ends box side same) allowed)

private def compose {d : Nat} (box : Box (partProjection ends) d) (allowed : Cofibrations.original.allows box.extent) :
    (part ends).At d := composeAt ends box (sign A box.parameter) rfl allowed

private theorem compose_at {d : Nat} (box : Box (partProjection ends) d) (side : Bool)
    (same : sign A box.parameter = side) (allowed : Cofibrations.original.allows box.extent) :
    compose ends box allowed = composeAt ends box side same allowed := by
  cases same
  rfl

private theorem sideBox_pull {d e : Nat} (box : Box (partProjection ends) d) (side : Bool)
    (same : sign A box.parameter = side) (sub : CubeSub d e) :
    (sideBox ends box side same).pull sub =
      sideBox ends (box.pull sub) side ((sign_restrict A box.parameter sub.lift).trans same) := by
  apply (partLift ends side).boxes_equal (first := (sideBox ends box side same).pull sub)
    (next := sideBox ends (box.pull sub) side ((sign_restrict A box.parameter sub.lift).trans same)) rfl
  exact ((partChart ends side).mapBox_pull (sideBox ends box side same) sub).symm.trans
    ((congrArg (fun original => original.pull sub) (sideBox_projects ends box side same)).trans
      (sideBox_projects ends (box.pull sub) side ((sign_restrict A box.parameter sub.lift).trans same)).symm)

/-- A Kan box over the signed union has its whole parameter in exactly
    one sign. Its composition uses the chosen Kan operation of that
    endpoint, even on all exterior substitutions. -/
def partKan : Kan Cofibrations.original (partProjection ends) where
  compose := compose ends
  atUpper box allowed := by
    let side := sign A box.parameter
    let chosen := sideBox ends box side rfl
    let piece := (ends side).kan.compose chosen allowed
    refine ((partChart ends side).over piece).trans ?_
    exact (congrArg (endpoint A side).apply ((ends side).kan.atUpper chosen allowed)).trans
      (((endpoint A side).natural box.parameter.val.1 (CubeSub.close true)).symm.trans
        (congrArg (fun point => (face A).context.restrict point (CubeSub.close true)) (named box.parameter side rfl)))
  natural box allowed sub := by
    let side := sign A box.parameter
    let same := sign_restrict A box.parameter sub.lift
    let partBox := sideBox ends box side rfl
    exact ((partChart ends side).value.natural _ sub).trans
      ((congrArg (partChart ends side).value.apply (((ends side).kan.natural partBox allowed sub).trans
        ((ends side).kan.compose_equal (sideBox_pull ends box side rfl sub) _ _))).trans
          (compose_at ends (box.pull sub) side same (Cofibrations.original.pull allowed sub)).symm)
  full box allowed active := by
    let side := sign A box.parameter
    let piece := sideBox ends box side rfl
    let chart := partChart ends side
    have wall : chart.value.apply (piece.side.value CubeSub.identity active) = box.side.value CubeSub.identity active :=
      Box.side_value_eq (sideBox_projects ends box side rfl) CubeSub.identity active active
    exact (congrArg chart.value.apply ((ends side).kan.full piece allowed active)).trans
      ((chart.value.natural (piece.side.value CubeSub.identity active) (CubeSub.close true)).symm.trans
        (congrArg (fun value => (part ends).restrict value (CubeSub.close true)) wall))

theorem partChart_preserves (side : Bool) :
    (partChart ends side).Preserves (ends side).kan (partKan ends) := by
  intro d box allowed
  let image := (partChart ends side).mapBox box
  have same : sign A image.parameter = side := sign_endpoint A side box.parameter
  have original : sideBox ends image side same = box := by
    apply (partLift ends side).boxes_equal rfl
    exact sideBox_projects ends image side same
  exact ((compose_at ends image side same allowed).trans
    (congrArg (partChart ends side).value.apply ((ends side).kan.compose_equal original allowed allowed))).symm

end
end NatCubical.Glue.Sections.SignatureNativeSignedSpanGluePartKan
