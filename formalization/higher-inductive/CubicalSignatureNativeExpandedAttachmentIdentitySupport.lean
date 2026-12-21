import CubicalSignatureNativeExpandedAttachmentDownstream
import CubicalSignatureNativePrefixEndpointNamingSubstitution
import CubicalSignatureNativePrefixCodeLineEndpointReindex

namespace NatCubical.Glue.Sections.SignatureNativeExpandedAttachmentIdentitySupport

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedGuardedTelescope (CheckedHead installed rule)
open SignatureNativeGuardedAttachmentCandidates (attachment)
open SignatureNativeSmallAttachmentPrefix (guardedMotion weakenMap weaken_supported declaredTotal_supported)
open SignatureNativeSmallAttachmentTerminal (project_injective)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeUniversePathNames (name name_base name_source name_whole)
open SignatureNativePrefixUniversePaths (apex_ext)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixCodeLineEndpointReindex (reindexSupport)
open SignatureNativePrefixCodeLineEndpointSubstitution (includeFamily)
open SignatureNativePrefixMemberIdentityTerminal (ThinAlong)
open SignatureNativeExpandedAttachmentSite
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u v

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written : RawType} {formed : TypeForm scope.total} (head : CheckedHead.{u,v} host site written formed)

private abbrev installedAttachment := attachment (rule head)
private abbrev installedMotion := guardedMotion (rule head)
private abbrev result := weakenMap (installedAttachment head) (installedMotion head) (rule head).result

private def chosenRequest {X Y : (installed head).models.Obj} (f : (installed head).models.Hom X Y)
    {A : Context.{u}} (req : SignatureNativePrefixEndpointPathNames.Request (chosen head) f A) :
    SignatureNativeUniversePathNames.Name f.display A where
  base := req.base
  source := req.cap
  whole := req.full
  source_over := req.cap_over
  whole_over := req.full_over
  starts := req.starts

/-- The chosen result display names its entire source cap and moving
    cube by the same universe path data as the installed attachment. -/
def chosenNaming : Naming (chosen head) (chosenMotion head) where
  value {_ _} f {_} req := name f.display (chosenRequest head f req)
  atBase {_ _} f {_} req := name_base f.display (chosenRequest head f req)
  atCap {_ _} f {_} req := name_source f.display (chosenRequest head f req)
  atFull {_ _} f {_} req := name_whole f.display (chosenRequest head f req)
  ext {_ _} f {_ _ _} bases caps whole := apex_ext f.display bases caps whole

private def transportNames {D : Shape (installed head).paths} {E F : Endpoint D}
    (same : E = F) (motion : Motions E) (named : Naming E motion) : Naming F (same ▸ motion) := by
  cases same
  exact named

/-- The expanded display names complete paths over the actual
    constructor input, with its result substitution held fixed. -/
def naming : Naming (expandedMeaning head).endpoint (expandedMeaning_motion head) :=
  transportNames head (expandedMeaning_exact head).symm (expandedMotion head)
    (SignatureNativePrefixEndpointNamingSubstitution.naming (chosen head) (result head)
      (chosenMotion head) (chosenNaming head))

variable (supported : P.Supported head.result)

private def chosenSupported : EndpointSupport (installed head) (chosen head) :=
  declaredTotal_supported (installedAttachment head) (installedMotion head) supported

/-- The expanded type preserves the actual matching pullbacks on the
    installed prefix, including the whole original arity pullback. -/
def matching : EndpointSupport (installed head) (expandedMeaning head).endpoint :=
  (expandedMeaning_exact head).symm ▸
    reindexSupport (result head) (chosen head) ((installed head).generated_supported (memberSite head).generated)
      (weaken_supported (installedAttachment head) (installedMotion head) supported)
      (chosenSupported head supported)

private theorem expandedThin :
    ThinAlong ((expanded head).family (installed head).terminal.obj).family.projection
      (Map.identityMap ((memberSite head).input.space (installed head).terminal.obj)) := by
  intro d point first next firstOver nextOver
  let terminal := (installed head).terminal.obj
  let read := includeFamily (chosen head) (result head) terminal
  apply ((chosen head).family terminal).family.reindexLift ((result head).map terminal) |>.ext
  · exact firstOver.trans nextOver.symm
  · apply project_injective (installedAttachment head) d
    exact (read.over first).trans
      ((congrArg ((result head).map terminal).apply (firstOver.trans nextOver.symm)).trans (read.over next).symm)

/-- The actual terminal attachment model has unit result fibres.
    This supplies precisely the thinness required by identity installation. -/
theorem thin :
    ThinAlong ((expandedMeaning head).endpoint.family (installed head).terminal.obj).family.projection
      (Map.identityMap ((memberSite head).input.space (installed head).terminal.obj)) :=
  (expandedMeaning_exact head).symm ▸ expandedThin head

end
end NatCubical.Glue.Sections.SignatureNativeExpandedAttachmentIdentitySupport
