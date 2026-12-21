import CubicalRussellNormalizedPull

namespace NatCubical.Glue.Sections.Russell.CompositionInput

open BoundSides (CubeSub)

variable (input : CompositionInput.{u} d)

/-- Name every local Glue fibre by its actual pulled-back composition
    input. Its embedding uses the verified raw pullback comparison. -/
def rawCharts : input.LocalRawCharts :=
  input.localRawChartsOf (fun sub => input.rawComparison sub) input.rawComparison_congruent
    (fun sub => input.rawLift sub)

def strictComposeCode : RussellCode.{u} d :=
  input.strictGlueCode input.rawCharts input.fibreExtension

theorem strictComposeCode_onSide {e : Nat} (sub : CubeSub d e) (active : input.extent.holds sub) :
    russellUniverse.restrict input.strictComposeCode sub = (input.side.endpoint true).value sub active :=
  input.strictGlueCode_onSide input.rawCharts
    (input.rawCharts_preserve_upper input.rawComparison_congruent) input.fibreExtension sub active

theorem strictComposeCode_pull_of_preserves {e : Nat} (sub : CubeSub d e)
    (preserves : (input.rawComparison sub).Preserves ((input.pull sub).strictGlueRawKan (input.pull sub).fibreExtension)
      (input.strictGlueRawKan input.fibreExtension)) :
    russellUniverse.restrict input.strictComposeCode sub = (input.pull sub).strictComposeCode :=
  input.strictGlueCode_pull_of_raw sub input.rawComparison_congruent (input.pull sub).rawComparison_congruent
    input.fibreExtension (input.pull sub).fibreExtension preserves
    (fun next _ _ same => input.rawComparison_apply_compose sub next same)

end NatCubical.Glue.Sections.Russell.CompositionInput
