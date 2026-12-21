import CubicalSignatureNativePrefixBoundaryGeometry
import CubicalSignatureNativeMixedRecipeCompiler

namespace NatCubical.Glue.Sections.SignatureNativePrefixBoundarySystems

open SignatureIdentityCompiler (Context)

universe u

noncomputable section

variable {B : Context.{u}}

section Compiler

open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativeMixedRecipeCompiler (Decoded)

variable {Q : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site Q.paths scope} {written : RawTerm}

/-- A checked source terminal can take a system of actual typed face
    values instead of an independently supplied global boundary map. -/
def decoded (read : CodeRead host site written) (patches : List (Patch site.parameter read.index))
    (valid : Compatible patches) : Decoded read :=
  let boundary := (assemble patches valid).piece
  ⟨union patches, boundary.value, boundary.over⟩

end Compiler

end
end NatCubical.Glue.Sections.SignatureNativePrefixBoundarySystems
