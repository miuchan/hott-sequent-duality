import CubicalSignatureNativeCheckedEndpointGeometry
import CubicalSignatureNativePrefixGuardedFieldReference
import CubicalSignatureNativeGuardedResultSynthesis

namespace NatCubical.Glue.Sections.SignatureNativeRetainedGuardedGeometry

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions total)
open SignatureNativePrefixGuardedEndpointSource (Boundary Declaration next)
open SignatureNativePrefixGuardedFieldReference
  (retained retained_exact retained_family retainedMotion retainedMotion_exact retainedNaming retainedSupport)
open SignatureNativePrefixGuardedEndpoints (weakenEndpoint weakenMotions)
open SignatureNativeCheckedEndpointGeometry (Source)
open SignatureNativeGuardedResultSynthesis (Result)
open SignatureNativePrefixDecodedDeclarationCertificates (Certificate)
open SignatureNativeRoofResolutionGeometry (Geometry guardStep)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {slot : Nat} {code : Meaning host site (.variable slot)} {motion : Motions code.endpoint}
  {boundary : Boundary code motion} (decl : Declaration code motion boundary)

def geometryAfter (geometry : Geometry P) (source : Source geometry code.endpoint motion) :
    Geometry (next decl) :=
  guardStep geometry site.generated source.square source.reverse decl.naming decl.fibres
    (P.generated_supported site.generated) decl.support

/-- Retaining a decoded code at its shifted lexical address preserves the
    complete geometric source, using the earlier components of the actual
    guarded path square and reversal. -/
theorem sourceAfter (geometry : Geometry P) (source : Source geometry code.endpoint motion) :
    Source (geometryAfter decl geometry source) (retained decl).endpoint (retainedMotion decl) := by
  rw [retainedMotion_exact decl]
  apply Source.transport (retained_exact decl).symm
  constructor
  · intro X Y U V f g square
    exact source.square ⟨square.source.old, square.target.old, congrArg (fun arrow => arrow.old) square.commutes⟩
  · intro X
    exact source.reverse X.old
  · intro X Y f marked
    exact source.marked f.old marked

/-- The guarded successor forgets its new field when evaluating the same
    retained code, so the original marked matching and absolute uniform
    lifting proofs apply to every target at the shifted address. -/
theorem resultAfter (evidence : Result (P := P) code.endpoint) :
    Result (P := next decl) (retained decl).endpoint := by
  rw [retained_exact decl]
  exact ⟨fun f marked => evidence.relative f.old marked, fun X => evidence.projection X.old⟩

/-- Name and support the actual retained family. The chosen terminal
    comparison reads the same old terminal; no modelwise thinness is used. -/
def certificateAfter (terminal : code.endpoint.family P.terminal.obj =
      SignatureNativePointedRoofs.unitFamily (site.input.space P.terminal.obj)) :
    Certificate (P := next decl) (retained decl).endpoint (retainedMotion decl) where
  naming := retainedNaming decl
  support := retainedSupport decl
  terminal := (retained_family decl _).trans terminal

end
end NatCubical.Glue.Sections.SignatureNativeRetainedGuardedGeometry
