import CubicalSignatureNativeSmallAttachmentAnchorRepair
import CubicalSignatureNativeNamedPathImage

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentImageRepair

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentRoofConnector (Roof)
open SignatureNativeSmallAttachmentAnchorReadback (GeometricComparison)
open SignatureNativeSmallAttachmentAnchorRepair (ComparisonData constantTarget)
open SignatureNativeUniformNameMotion (LiftsUniform endpointRequest trajectory)
open SignatureNativeNamedPathImage (inclusion)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPathFibration (relativeEndsMap)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} {cell : Context.{u}}
  {X Y W : Model (attachment arity cell)} {old new : Roof arity cell (X := X) (Y := Y)}
  (comparison : ComparisonData W old new)
  (lifting : LiftsUniform (inclusion W.name.value))
  (motion : RelativeMapHomotopy (W.name.value.thenMap (endpointRequest comparison.line)) (relativeEndsMap Y.project))
  (respectsName : ∀ {d} {first next : ((attachment arity cell).total W.old).At d},
    W.name.value.apply first = W.name.value.apply next → motion.line first = motion.line next)
  (starts : (motion.atEnd false).value = W.name.value.thenMap (trajectory comparison.line))
  (finishes : (motion.atEnd true).value = constantTarget comparison)

/-- A correction descending to the image of the full attachment
    makes the comparison stationary, retaining both strict roof legs
    and both exact endpoints. -/
def repaired : GeometricComparison cell W old new := by
  let solution := SignatureNativeNamedPathImage.repair W.name.value comparison.line motion respectsName
    lifting Y.family.kan starts
  let line := Classical.choose solution
  have reads := Classical.choose_spec solution
  refine ⟨comparison.toOld, comparison.toNew, comparison.markedNew, comparison.leftAgrees, comparison.baseAgrees,
    line, ?_, (reads.1 false).trans comparison.lower, (reads.1 true).trans comparison.upper⟩
  intro d point
  exact congrArg (fun map => map.apply point) (reads.2.trans finishes)

end

end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentImageRepair
