import CubicalSignatureNativePathGraphExtension
import CubicalSignatureNativeVertexExtentFilling
import CubicalSignatureNativeBooleanDiagonalObstruction

namespace NatCubical.Glue.Sections.SignatureNativeBooleanAdjoinedGraph

open SignatureIdentityCompiler (Context)
open SignatureNativePiCofibrantGraph (Graph BodyExtension)
open SignatureNativePiClockComparison (GraphFunctions)
open SignatureNativeBooleanProductGraph (arity arrow apex nativePrefix path display draw finish
  finishBody finishChoice finish_product lowerLine graphArguments product copy)
open SignatureNativeBooleanPathBodyGraph (pathBody pathProduct graphBody bodyMotion pathProductMotion signedBody
  pathProductMotion_signed realizeBody_projects realizeBody_stationary)
open SignatureNativeBooleanDiagonalObstruction (nativeArgumentGraph_not_cofibrant)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open BrownMappingPaths (constant endpoint constant_endpoint)
open DependentProduct (compactMapWithSection)

noncomputable section
set_option maxHeartbeats 1600000

private abbrev Arguments := SignatureNativePiCofibrantGraph.ArgumentSpace (U := apex) (arity.change path.graph)

abbrev cofibrations := SignatureNativePathGraphExtension.cofibrations nativePrefix arrow

/-- Adjoin exactly the actual arguments of the original native graph. -/
def argumentGraph : Graph draw cofibrations := SignatureNativePathGraphExtension.actualGraph nativePrefix arrow

theorem introduces_nonoriginal_extent :
    ∃ (d : Nat) (point : Arguments.At d),
      ¬ Cofibrations.original.allows (argumentGraph.face.extent point) := by
  classical
  apply Classical.byContradiction
  intro denied
  let originalFace : CofibrantParameterFace Cofibrations.original _ := {
    extent := argumentGraph.face.extent
    pull := argumentGraph.face.pull
    allows := fun point => Classical.byContradiction (fun missing => denied ⟨_, point, missing⟩)
    test := argumentGraph.face.test }
  exact nativeArgumentGraph_not_cofibrant ⟨⟨originalFace, argumentGraph.chart, argumentGraph.reads⟩⟩

/-- Fill the original path body projection on the newly admitted graph
    extents, using the same table types and actual argument projections. -/
def bodyUniform : UniformFillers (over := pathBody.family.projection) cofibrations :=
  SignatureNativeVertexExtentFilling.uniform cofibrations (false, false)

variable {Q : Context.{0}} (original : Map Q product.family.total)

def bodyExtension : BodyExtension draw argumentGraph graphBody original :=
  BodyExtension.ofUniform draw argumentGraph graphBody original bodyUniform

def extendProduct : Map Q pathProduct.family.total :=
  SignatureNativePathGraphExtension.extendCompact nativePrefix arrow graphBody original bodyUniform

theorem graphFunctions : GraphFunctions draw graphBody original (extendProduct original) :=
  SignatureNativePathGraphExtension.extendCompact_onGraph nativePrefix arrow graphBody original bodyUniform

/-- The full graph comparison is proved from the relative lift on the
    new extents. The native clock, the comparison and both signed reads
    are still the original ones. -/
theorem whole : (extendProduct original).thenMap pathProductMotion = original.thenMap (constant product.family.total) := by
  have stationary := SignatureNativePiCofibrantGraph.stationary draw argumentGraph graphBody
    (arity.motion arrow) lowerLine bodyMotion (display.motions.projects arrow) (realizeBody_projects lowerLine)
    finish finishBody (arity.motion_graph arrow)
    (realizeBody_stationary draw.value lowerLine finish.value (display.motions.graph arrow))
    SignatureNativeThinIndexClockSections.BooleanTables.chosen finishChoice original (bodyExtension original) graphArguments
  exact stationary.trans (congrArg (fun map => (original.thenMap map).thenMap (constant product.family.total)) finish_product)

theorem signed (side : Bool) :
    (extendProduct original).thenMap
      (compactMapWithSection (SignatureNativeBooleanProductGraph.comparisonAt side) (signedBody side)
        (SignatureNativeThinIndexClockSections.BooleanTables.signed side)).value = original :=
  (congrArg (extendProduct original).thenMap (pathProductMotion_signed side)).symm.trans
    ((congrArg (fun map => map.thenMap (endpoint product.family.total side)) (whole original)).trans
      (congrArg original.thenMap (constant_endpoint product.family.total side)))

theorem copy_moves : (extendProduct copy).thenMap pathProductMotion = copy.thenMap (constant product.family.total) :=
  whole copy

end
end NatCubical.Glue.Sections.SignatureNativeBooleanAdjoinedGraph
