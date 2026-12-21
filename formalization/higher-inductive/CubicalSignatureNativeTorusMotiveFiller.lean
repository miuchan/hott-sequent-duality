import CubicalBasedPathInduction
import CubicalSignatureAlgebraMapPathComposition

namespace NatCubical.Glue.Sections.SignatureNativeTorusMotiveFiller

open BoundSides (CubeSub)
open BasedIdentity (PointedFamily Motive)
open SquareAxes

universe u

variable {context : Presheaf.{u}} (data : PointedFamily.{u,u} context)
variable (method : RelativeMapHomotopy (Map.identityMap context) data.over)
variable (methodEnd : (method.atEnd true).value = data.point)

abbrev start := (method.atEnd false).value

private def parameter : Map data.based context := ⟨fun q => q.parameter, fun _ _ => rfl⟩

/-- The fibre at a based path is the path type from the original
    method's lower endpoint to the current upper endpoint. -/
def line : PathLine data.based data.over where
  line q := context.restrict q.parameter CubeSub.weaken
  natural q sub := restrict_weaken_lift context q.parameter sub
  endpoint
    | false => (parameter data).thenMap (start data method)
    | true => data.endpointMap
  endpoint_at side q := by
    refine Eq.trans ?_ (restrict_weaken_close context q.parameter side).symm
    cases side
    · exact (method.atEnd false).over q.parameter
    · exact q.endpoint_at

include methodEnd in
private theorem method_upper {d : Nat} (parameter : context.At d) :
    data.total.restrict (method.line parameter) (CubeSub.close true) = data.point.apply parameter :=
  congrArg (fun map => map.apply parameter) methodEnd

private def atReflexivity {d : Nat} (parameter : context.At d) :
    (line data method).Member (data.reflValue parameter) where
  value := method.line parameter
  atLine := method.lineAt parameter
  endpoint
    | false => rfl
    | true => (method_upper data method methodEnd parameter).trans
        (restrict_weaken_close data.total (data.point.apply parameter) true).symm

variable (ambient : Kan Cofibrations.original data.over)

/-- The canonical based motive uses the actual chosen path-family
    composition, and names the original whole method at reflexivity. -/
def motive : Motive data where
  total := (line data method).displayed.total
  over := (line data method).displayed.projection
  kan := (line data method).kan ambient
  method := ⟨fun parameter => ⟨data.reflValue parameter, atReflexivity data method methodEnd parameter⟩,
    fun parameter sub => Sigma.ext (data.reflexivity.natural parameter sub)
      (PathLine.Member.heq_value (data.reflexivity.natural parameter sub) (method.natural parameter sub))⟩
  atMethod _ := rfl

variable {d : Nat} (argument : data.Based d)

private theorem endpoint_contraction (side : Bool) :
    ((line data method).endpoint side).apply (data.contraction argument) =
      if side then argument.path else data.total.restrict ((start data method).apply argument.parameter) CubeSub.weaken := by
  cases side
  · exact ((start data method).natural argument.parameter CubeSub.weaken).symm
  · change data.total.restrict (data.total.restrict argument.path (Connection.diagonal d)) (CubeSub.close true) = _
    rw [data.total.compose]
    exact (data.total.congruent argument.path Connection.diagonal_upper).trans (data.total.identity argument.path)

private theorem contraction_base :
    context.restrict ((line data method).line (data.contraction argument)) (swapFresh d) =
      context.restrict argument.parameter (dropBoth d) := by
  change context.restrict (context.restrict (context.restrict argument.parameter CubeSub.weaken) CubeSub.weaken)
      (swapFresh d) = _
  rw [context.compose, context.compose]
  rfl

/-- The whole native motive filler with its time axis newest, and its
    path axis retained independently. -/
def square : data.total.At ((d+1)+1) :=
  data.total.restrict ((motive data method methodEnd ambient).filler argument).2.value (swapFresh d)

theorem square_base :
    data.over.apply (square data method methodEnd ambient argument) = context.restrict argument.parameter (dropBoth d) := by
  let chosen := (motive data method methodEnd ambient).filler argument
  have observed : chosen.1 = data.contraction argument := (motive data method methodEnd ambient).filler_at argument
  exact (data.over.natural chosen.2.value (swapFresh d)).symm.trans
    ((congrArg (fun point => context.restrict point (swapFresh d))
      (chosen.2.atLine.trans (congrArg (line data method).line observed))).trans
        (contraction_base data method argument))

theorem square_bottom :
    data.total.restrict (square data method methodEnd ambient argument) (CubeSub.close false) =
      method.line argument.parameter := by
  unfold square
  rw [data.total.compose, swap_close]
  exact congrArg (fun (value : (motive data method methodEnd ambient).total.At d) => value.2.value)
    ((motive data method methodEnd ambient).kan.cchmFilling.lower _ _)

theorem square_top :
    data.total.restrict (square data method methodEnd ambient argument) (CubeSub.close true) =
      ((motive data method methodEnd ambient).eliminate argument).2.value := by
  unfold square
  rw [data.total.compose, swap_close]
  exact congrArg (fun (value : (motive data method methodEnd ambient).total.At d) => value.2.value)
    ((motive data method methodEnd ambient).kan.cchmFilling.upper _ _)

theorem square_side (side : Bool) :
    data.total.restrict (square data method methodEnd ambient argument) (closeJ d side) =
      if side then argument.path else data.total.restrict ((start data method).apply argument.parameter) CubeSub.weaken := by
  unfold square
  rw [data.total.compose]
  change data.total.restrict _ ((swapFresh d).thenDo (CubeSub.close side).lift) = _
  rw [swap_close_lift]
  exact (((motive data method methodEnd ambient).filler argument).2.endpoint side).trans
    ((congrArg ((line data method).endpoint side).apply ((motive data method methodEnd ambient).filler_at argument)).trans
      (endpoint_contraction data method argument side))

/-- Both directions of the selected square are natural in every
    exterior cubical substitution. -/
theorem square_natural {e : Nat} (sub : CubeSub d e) :
    data.total.restrict (square data method methodEnd ambient argument) sub.lift.lift =
      square data method methodEnd ambient (data.based.restrict argument sub) := by
  unfold square
  rw [data.total.compose, swap_lift_lift, ← data.total.compose]
  exact congrArg (fun (member : (motive data method methodEnd ambient).total.At (e+1)) =>
      data.total.restrict member.2.value (swapFresh e))
    ((motive data method methodEnd ambient).filler_natural argument sub)

include methodEnd in
private theorem joins :
    data.total.restrict (method.line argument.parameter) (CubeSub.close true) =
      data.total.restrict argument.path (CubeSub.close false) :=
  (method_upper data method methodEnd argument.parameter).trans argument.starts.symm

abbrev concatBox :=
  Kan.concatenateBox argument.parameter (method.line argument.parameter) argument.path
    (method.lineAt argument.parameter) argument.along (joins data method methodEnd argument)

/-- The two-wall ambient box selected by canonical J is literally the
    chosen concatenation box. The extra extent in the path formation is empty. -/
theorem ambient_box :
    (line data method).compositionBox ((motive data method methodEnd ambient).box argument) =
      (concatBox data method methodEnd argument).box := by
  apply Box.ext_components
  · exact (contraction_base data method argument).trans
      ((congrArg (context.restrict argument.parameter) (dropBoth_other d).symm).trans
        (context.compose argument.parameter CubeSub.weaken (dropJ d)).symm)
  · apply Extent.ext_holds
    intro e sub
    exact ⟨fun active => active.elim id (fun absent => (Extent.empty_elim absent).elim), Or.inl⟩
  · rfl
  · intro e sub first next
    rcases next with lower | upper
    · have wall := (line data method).compositionBox_side_atEndpoint
        ((motive data method methodEnd ambient).box argument) false sub lower first
      exact wall.trans ((congrArg (fun value => data.total.restrict value (exteriorMap sub).lift)
        (endpoint_contraction data method argument false)).trans
          ((concatBox data method methodEnd argument).side_zero sub lower).symm)
    · have wall := (line data method).compositionBox_side_atEndpoint
        ((motive data method methodEnd ambient).box argument) true sub upper first
      exact wall.trans ((congrArg (fun value => data.total.restrict value (exteriorMap sub).lift)
        (endpoint_contraction data method argument true)).trans
          ((concatBox data method methodEnd argument).side_one sub upper).symm)

/-- The canonical path-induction output is the same chosen composition
    as the original method path followed by the eliminating argument. -/
theorem eliminate_concat :
    ((motive data method methodEnd ambient).eliminate argument).2.value =
      ambient.concatenate argument.parameter (method.line argument.parameter) argument.path
        (method.lineAt argument.parameter) argument.along (joins data method methodEnd argument) :=
  ambient.compose_equal (ambient_box data method methodEnd ambient argument) _ _

end NatCubical.Glue.Sections.SignatureNativeTorusMotiveFiller
