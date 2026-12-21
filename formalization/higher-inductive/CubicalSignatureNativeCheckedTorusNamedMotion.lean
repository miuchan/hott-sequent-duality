import CubicalSignatureNativeCheckedTorusRecordedGlobal
import CubicalSignatureNativeSmallAttachmentMovingNaturality

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusNamedMotion

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedGlobal (nameAt motionAt motionAt_reads)
open SignatureNativePrefixRelativeMapSpaces (snd)
open SignatureNativeSmallAttachmentMovingNaturality (Motion)
open SignatureNativeSmallAttachmentProducts (attachment)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host) {Shape : Context.{u}}
  (X : (installed site host converts).models.Obj)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader

private abbrev C := (@diagram K P scope site host converts).object X
private abbrev base := snd Shape (C site host converts X).scope.total
private abbrev project := (C site host converts X).projection

/-- Read the line and its starting name on exactly the same native display. -/
def namedMotion
    (name : FamilyMap (base (Shape := Shape) site host converts X) (project site host converts X) (Map.identityMap _))
    (line : RelativeMapHomotopy (base (Shape := Shape) site host converts X) (project site host converts X))
    (starts : (line.atEnd false).value = name.value) : Motion (attachment site.input Shape) where
  start := @nameAt K P scope site host converts X Shape name
  line := @motionAt K P scope site host converts Shape X line
  starts := @motionAt_reads K P scope site host converts Shape X line name false starts

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusNamedMotion
