import CubicalSignatureNativeCheckedTorusLoops

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusLoopNormalize

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedTorusPrefix (installed admitted)
open SignatureNativeCheckedTorusLoops (firstLoop)
open SignatureNativeCheckedLoopDisplays (displayed)
open SignatureNativePrefixLoopAttachment (Loop)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths applyPaths)

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}}
  (site : Site P.paths scope) (host : Host.{u}) (converts : Reflexive host)
  (X : (installed site host converts).models.Obj)

abbrev firstFamily_eq := displayed site host X.old.old
abbrev firstLine := SignatureNativeCheckedPointedLoop.whole site host (admitted site host converts) X.old

/-- The normalized first loop is the complete original declared line
    read in the chosen shared display. -/
theorem first_normalized :
    (firstLoop site host converts X).pathMap =
      (firstLine site host converts X).thenMap (applyPaths (readSame (firstFamily_eq site host converts X).symm)) := by
  apply Map.equal_of_apply_eq
  intro d probe
  exact congrArg (fun relative => (readSame (firstFamily_eq site host converts X).symm).apply (relative.line probe))
    (SignatureNativeCheckedLoopAttachment.attachment_whole site host (admitted site host converts) X.old)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusLoopNormalize
