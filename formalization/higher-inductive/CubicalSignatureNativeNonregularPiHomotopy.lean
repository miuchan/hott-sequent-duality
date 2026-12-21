import CubicalSignatureNativeNonregularProductGraph
import CubicalSignatureNativePiGraphHomotopy

namespace NatCubical.Glue.Sections.SignatureNativeNonregularPiHomotopy

open SignatureNativeBooleanProductGraph (nativePrefix arity model arrow path earlier apex sourceBody apexBody
  display draw drawBody finish finishBody finishChoice bodyGraph lowerLine bodyLine graphArguments
  wholeBody_projects product apexProduct copy finish_product)
open SignatureNativeNonregularProductGraph (nonregularBody extended entireResult entireResult_ne_stationary
  wholeBodyComparison wholeBodyComparison_lower wholeBodyComparison_upper wholeBodyComparison_stationary)
open SignatureNativePiGraphHomotopy (GraphPaths whole)
open SignatureNativeKanArgumentGraphTransport (extendCompact_over)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths constant endpoint applyPaths)

noncomputable section
set_option maxHeartbeats 2000000

private theorem extended_over :
    extended.thenMap apexProduct.family.projection =
      (copy.thenMap product.family.projection).thenMap (arity.change path.graph) :=
  extendCompact_over nativePrefix arrow (Z := sourceBody) (T := nonregularBody) drawBody copy

/-- The specific ordinary-Kan graph transport supplies the prescribed
    relative body path with its actual old and extended evaluations. -/
def bodyEvidence : GraphPaths (W := earlier) (U := apex) (Z := sourceBody) (X := apexBody)
    draw drawBody copy extended extended_over where
  whole := wholeBodyComparison
  lower := wholeBodyComparison_lower
  upper := wholeBodyComparison_upper
  projects := wholeBodyComparison_stationary

private abbrev clockChoice := SignatureNativeThinIndexClockSections.BooleanTables.chosen

/-- The native compact comparison for the nonregular example is a
    genuine whole path between distinct whole Π trajectories. -/
def comparison : Map (arity.space model) (paths (paths product.family.total)) :=
  whole draw drawBody copy extended extended_over (arity.motion arrow) lowerLine bodyLine
    (display.motions.projects arrow) (wholeBody_projects lowerLine) finish (arity.motion_graph arrow)
    clockChoice finishChoice graphArguments bodyEvidence

theorem comparison_lower :
    comparison.thenMap (endpoint (paths product.family.total) false) = copy.thenMap (constant product.family.total) :=
  (SignatureNativePiGraphHomotopy.whole_lower draw drawBody copy extended extended_over (arity.motion arrow)
    lowerLine bodyLine (display.motions.projects arrow) (wholeBody_projects lowerLine) finish finishBody
    (arity.motion_graph arrow) bodyGraph clockChoice finishChoice graphArguments bodyEvidence).trans
    (congrArg (fun map => (copy.thenMap map).thenMap (constant product.family.total)) finish_product)

theorem comparison_upper :
    comparison.thenMap (endpoint (paths product.family.total) true) = entireResult :=
  SignatureNativePiGraphHomotopy.whole_upper draw drawBody copy extended extended_over (arity.motion arrow)
    lowerLine bodyLine (display.motions.projects arrow) (wholeBody_projects lowerLine) finish (arity.motion_graph arrow)
    clockChoice finishChoice graphArguments bodyEvidence

theorem comparison_projects :
    comparison.thenMap (applyPaths (applyPaths product.family.projection)) =
      ((copy.thenMap product.family.projection).thenMap (constant (arity.space model))).thenMap
        (constant (paths (arity.space model))) :=
  (SignatureNativePiGraphHomotopy.whole_projects draw drawBody copy extended extended_over (arity.motion arrow)
    lowerLine bodyLine (display.motions.projects arrow) (wholeBody_projects lowerLine) finish (arity.motion_graph arrow)
    clockChoice finishChoice graphArguments bodyEvidence).trans
    (congrArg (fun map => (((copy.thenMap product.family.projection).thenMap map).thenMap (constant (arity.space model))).thenMap
      (constant (paths (arity.space model)))) (arity.change_id model))

theorem comparison_distinct :
    comparison.thenMap (endpoint (paths product.family.total) false) ≠
      comparison.thenMap (endpoint (paths product.family.total) true) := by
  intro same
  exact entireResult_ne_stationary (comparison_upper.symm.trans (same.symm.trans comparison_lower))

end
end NatCubical.Glue.Sections.SignatureNativeNonregularPiHomotopy
