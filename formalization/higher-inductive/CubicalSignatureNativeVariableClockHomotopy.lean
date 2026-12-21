import CubicalSignatureNativeLineVariableClockLocalization
import CubicalSignatureNativeRelativeMappingPathContraction

namespace NatCubical.Glue.Sections.SignatureNativeVariableClockHomotopy

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model)
open SignatureNativeCodeLinePullbacks (Cylinder)
open SignatureNativeFixedCodeLineTransport (Line)
open SignatureNativeLineVariableClockEvaluation (evaluate)
open SignatureNativeLineVariableClockLocalization (evaluate_eq)
open SignatureNativeVariableClockTransport (restrictClock lower_reads lower_marked variableEvaluation)
open SignatureNativeCodeLineClockSpan (lowerProjection_marked upperProjection_marked)
open SignatureNativeRelativeMappingPathContraction (QuasiInverse)

universe u

noncomputable section

variable {A : Context.{u}} (F : Model (Cylinder A))

/-- Restricting a full clock lift has an actual relative homotopy inverse.
    The two marked evaluations at the common lower end supply the unit
    and counit over the entire variable-clock parameter. -/
def restrictClockQuasiInverse : QuasiInverse (restrictClock F) :=
  QuasiInverse.ofUniformTriangle
    ((lower_reads F).symm ▸ Classical.choice (lower_marked F))
    (Classical.choice (lowerProjection_marked F))

/-- The exact variable clock evaluation has actual cubical homotopies
    over the cylinder parameter, with its entire line retained. -/
def variableEvaluationQuasiInverse : QuasiInverse (variableEvaluation F) :=
  (restrictClockQuasiInverse F).thenMap (QuasiInverse.ofUniform (Classical.choice (upperProjection_marked F)))

/-- The resulting relative inverse concerns the original signed-line
    evaluator on every generalized clock. -/
def evaluateQuasiInverse {ends : Bool → Model A} (X : Line ends) : QuasiInverse (evaluate X) :=
  (evaluate_eq X).symm ▸ variableEvaluationQuasiInverse X.whole

end
end NatCubical.Glue.Sections.SignatureNativeVariableClockHomotopy
