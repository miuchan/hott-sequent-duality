import CubicalSignatureNativeLineVariableClockEvaluation
import CubicalSignatureNativeVariableClockTransport
import CubicalSignatureRoofPostLocalization

namespace NatCubical.Glue.Sections.SignatureNativeLineVariableClockLocalization

open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (Cylinder)
open SignatureNativeFixedCodeLineTransport (Line)
open SignatureNativeUniverseRoofs (Model Marked)
open SignatureNativeLineVariableClockEvaluation (evaluate)
open SignatureNativeVariableClockTransport (Localized variableEvaluation variableEvaluation_value variableEvaluationInverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection.Localization (includeMaps)
open RoofLocalization (Inverse)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A} (X : Line ends)

/-- The exact evaluation of the original fixed signed line agrees with
    the moving-clock upper endpoint comparison on every cube. -/
theorem evaluate_eq : evaluate X = variableEvaluation X.whole :=
  FamilyMap.equal_of_value_eq fun point => (variableEvaluation_value X.whole point).symm

abbrev maps (A : Context.{u}) := includeMaps (D := SignatureNativeUniverseRoofs.category (Cylinder A)) Marked

/-- Invert the exact variable-clock evaluation in the localization at
    the original uniform marks. -/
def evaluateInverse : Inverse (E := Localized A) ((maps A).map (evaluate X)) :=
  (evaluate_eq X).symm ▸ variableEvaluationInverse X.whole

/-- Exact variable-clock evaluation acts by a homotopy equivalence of
    the actual target roof nerves in all degrees. -/
def evaluateRoofInverse (source : Model (Cylinder A)) :=
  SignatureRoofPostLocalization.ofInverse (C := SignatureNativeUniverseRoofs.category (Cylinder A)) Marked source
    (SignatureNativeUniverseRoofs.hypercovers (Cylinder A)) (evaluate X) (evaluateInverse X)

end
end NatCubical.Glue.Sections.SignatureNativeLineVariableClockLocalization
