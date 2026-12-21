import CubicalSignatureNativePrefixCodeMotions
import CubicalSignatureNativePrefixExternalPiMotions

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeDerivation.CodeDerivation

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixExternalPiMotions (productMotions)

universe u

noncomputable section

variable {B : Context.{u}} {host : Host.{u}}

/-- A supplied interpreted leaf needs its own evaluated trajectory. All
    actual syntax constructors compute their trajectories from the body. -/
def LeafMotions {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {source : RawTerm}
    (tree : CodeDerivation host site source) : Type (u+1) := by
  induction tree with
  | known meaning => exact Motions meaning.endpoint
  | fresh _ => exact PUnit
  | retainUniverse _ ih => exact ih
  | shift _ _ _ _ ih => exact ih
  | positive _ _ ih => exact ih
  | decodedPositive _ _ ih => exact ih
  | externalProduct _ _ ih => exact ih

variable {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {source : RawTerm}

/-- Compute the whole exterior motion of the actual recursive code
    interpretation. The same recursion covers arbitrarily nested positive
    cuts and external function types. -/
def motions (tree : CodeDerivation host site source) : LeafMotions tree → Motions tree.evaluate.endpoint := by
  induction tree with
  | known meaning => exact fun leaf => leaf
  | fresh site => exact fun _ => freshMotions host site
  | retainUniverse older ih => exact fun leaves => retainedMotions older.evaluate (ih leaves)
  | shift sub weakening over older ih => exact fun leaves => shiftedMotions sub older.evaluate weakening over (ih leaves)
  | positive step body ih => exact fun leaves => step.motions body.evaluate (ih leaves)
  | decodedPositive step body ih => exact fun leaves => step.motions body.evaluate (ih leaves)
  | externalProduct lookup body ih => exact fun leaves => productMotions lookup body.evaluate (ih leaves)

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeDerivation.CodeDerivation
