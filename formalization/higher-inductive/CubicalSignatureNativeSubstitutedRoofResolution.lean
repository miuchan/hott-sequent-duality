import CubicalSignatureNativeRoofResolutionGeometry
import CubicalSignatureNativeSubstitutedCodeLinePathAction
import CubicalSignatureNativeSubstitutedCodeLinePathSquareAction

namespace NatCubical.Glue.Sections.SignatureNativeSubstitutedRoofResolution

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativePrefixUniverseShapes (weaken)
open SignatureNativeRoofResolutionGeometry (Geometry universeStep codeLineStep)
open SignatureNativeMixedCodeLineEvaluated (adjoin)
open SignatureNativeSubstitutedCodeLinePathAction (checked signed_reversal)
open SignatureNativeSubstitutedCodeLinePathSquareAction (signs)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {A : Shape old.paths} (geometry : Geometry old)
  (arity : Generated old.paths A) {S : Shape (old.adjoinUniverse A).paths}
  (generated : Generated (old.adjoinUniverse A).paths S) (sites : Bool → Morphism S (weaken A A))

/-- The actual repaired code line with its two declared substitutions
    inherits the resolution geometry from the previous prefix. -/
def step : Geometry (adjoin (old.adjoinUniverse A) (checked arity generated sites)) :=
  codeLineStep (universeStep geometry arity) generated (checked arity generated sites)
    (signs geometry.square arity generated sites) (signed_reversal arity generated sites geometry.reversal)

end
end NatCubical.Glue.Sections.SignatureNativeSubstitutedRoofResolution
