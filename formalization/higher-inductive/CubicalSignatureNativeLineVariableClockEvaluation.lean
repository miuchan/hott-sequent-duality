import CubicalSignatureNativeFixedCodeLineTransport
import CubicalSignatureNativePathInputRule
import CubicalSignatureNativeCodeLineClockSpan

namespace NatCubical.Glue.Sections.SignatureNativeLineVariableClockEvaluation

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeCodeLineClockSpan (intervalDrop)
open SignatureNativeCodeLineTransportSpans (clock)
open SignatureNativeFixedCodeLineTransport (Line transportSpan include_trajectory)
open SignatureNativeUniverseRoofs (Model Arrow)
open SignatureNativePathInputRule (evaluateCube evaluateCube_map evaluateCube_natural evaluateCube_constant evaluateCube_endpoint)
open RelativeMapHomotopy (endPosition)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A} (X : Line ends)

theorem clock_evaluate {d : Nat} (parameter : A.At d) (time : (representable 1).At d) :
    evaluateCube (Cylinder A) ((clock A).line parameter) time = (parameter, time) := by
  apply Prod.ext
  · exact (evaluateCube_map (intervalDrop A) ((clock A).line parameter) time).trans
      (evaluateCube_constant A parameter time)
  · induction time using Quot.ind with
    | mk names =>
      change (Quot.mk _ (fun _ : Fin 1 => names 0) : (representable 1).At d) = Quot.mk _ names
      apply congrArg (Quot.mk _)
      funext axis
      have only : axis = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ axis.isLt))
      cases only
      rfl

abbrev ambient := (transportSpan ends X).apex.reindex (intervalDrop A)
abbrev readApex := (transportSpan ends X).apex.family.reindexFamilyMap (intervalDrop A)
private abbrev route := SignatureNativeLinePathSpans.trajectory (clock A) X.whole

/-- Evaluate a whole lift at its actual variable clock. This uses the
    entire generalized probe, with the earlier parameter unchanged. -/
def evaluate : Arrow (ambient X) X.whole where
  value := {
    apply point := evaluateCube X.whole.family.total ((route X).apply ((readApex X).value.apply point)) point.1.2
    natural point sub := by
      let named := (route X).apply ((readApex X).value.apply point)
      have whole := ((route X).natural ((readApex X).value.apply point) sub).trans
        (congrArg (route X).apply ((readApex X).value.natural point sub))
      exact (evaluateCube_natural X.whole.family.total named point.1.2 sub).trans
        (congrArg (fun line => evaluateCube X.whole.family.total line ((representable 1).restrict point.1.2 sub)) whole) }
  over point := by
    let lift := (readApex X).value.apply point
    let named := (route X).apply lift
    exact (evaluateCube_map X.whole.family.projection named point.1.2).trans
      ((clock_evaluate lift.1 point.1.2).trans (Prod.ext ((readApex X).over point) rfl))

theorem evaluate_signed (side : Bool) {d : Nat} (point : (ambient X).family.total.At d)
    (signed : point.1.2 = endPosition side) :
    (evaluate X).value.apply point =
      (X.include side).value.apply (((transportSpan ends X).leg side).value.apply ((readApex X).value.apply point)) :=
  (congrArg (evaluateCube X.whole.family.total ((route X).apply ((readApex X).value.apply point))) signed).trans
    ((evaluateCube_endpoint X.whole.family.total _ side).trans
      (include_trajectory ends X side ((readApex X).value.apply point)).symm)

end
end NatCubical.Glue.Sections.SignatureNativeLineVariableClockEvaluation
