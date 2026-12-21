import CubicalSignatureNativeAttachmentAnchoredFactor
import CubicalSignatureNativeCheckedTorusPathMatching
import CubicalSignatureNativeCheckedTorusAnchorNameReadback

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphAnchorName

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusRoofRetag (original recover_name)
open SignatureNativeCheckedTorusPathMatching (displayFromLocal)
open SignatureNativeCheckedTorusAnchorNameReadback (physical joint_images geometricName keepsDisplay)
open SignatureNativeSmallAttachmentReselectedAnchor (readName)
open SignatureNativeCheckedTorusJointReplacement (Compatible selected end_preserved)
open SignatureNativeCheckedTorusRecordedGuard (Recorded)
open SignatureNativeAttachmentAnchoredFactor (anchorFamily anchorMap anchor anchorLeft initialName initial_reads)
open SignatureNativeKanGraphFactorization (nativeAnchorLeft_uniform)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

private abbrev shape := attachment site.input Globular.{u}
variable {X Y : Model (shape site)} (f : Arrow X Y) (smallX : Small.{u} X.total) (smallY : Small.{u} Y.total)

abbrev rawAnchor := anchor f smallX smallY (initialName f smallX smallY)
abbrev localAnchor := (diagram site host converts).object (recovered site host converts (rawAnchor site f smallX smallY))
abbrev initial := original site host converts (rawAnchor site f smallX smallY)
abbrev chart := displayFromLocal site host converts (rawAnchor site f smallX smallY)

abbrev request : Map (localAnchor site host converts f smallX smallY).E X.total :=
  (chart site host converts f smallX smallY).value.thenMap (anchorMap f smallX smallY).value

private theorem request_base :
    (request site host converts f smallX smallY).thenMap X.project =
      (localAnchor site host converts f smallX smallY).projection :=
  Map.equal_of_apply_eq fun point =>
    ((anchorMap f smallX smallY).over ((chart site host converts f smallX smallY).value.apply point)).trans
      ((chart site host converts f smallX smallY).over point)

private def requestKan : Kan Cofibrations.original (request site host converts f smallX smallY) :=
  ((physical site host converts (rawAnchor site f smallX smallY)).symm.backwardLift
    (anchorMap f smallX smallY).value).liftKan
      (nativeAnchorLeft_uniform f.display.value X.family.kan smallX smallY).kan

variable (fits : Compatible (localAnchor site host converts f smallX smallY)
  (initial site host converts f smallX smallY) (request site host converts f smallX smallY))

/-- Reselect both actual checker horns while keeping the entire
    projection of the globular attachment to the original source. -/
def localChoice : Recorded (localAnchor site host converts f smallX smallY) :=
  selected (localAnchor site host converts f smallX smallY) (initial site host converts f smallX smallY)
    (request site host converts f smallX smallY) (requestKan site host converts f smallX smallY) fits
    X.project (request_base site host converts f smallX smallY)

abbrev shapeName := (localChoice site host converts f smallX smallY fits).map

def name :
    FamilyMap ((shape site).project X.old) (anchorFamily f smallX smallY).family.projection (Map.identityMap _) :=
  readName (chosen := geometricName site host converts (rawAnchor site f smallX smallY)
    (shapeName site host converts f smallX smallY fits))
    (original := rawAnchor site f smallX smallY)
    (keepsDisplay site host converts (rawAnchor site f smallX smallY) (shapeName site host converts f smallX smallY fits))

theorem reads : (name site host converts f smallX smallY fits).value.thenMap (anchorMap f smallX smallY).value =
    X.name.value :=
  (joint_images site host converts (rawAnchor site f smallX smallY)
    (shapeName site host converts f smallX smallY fits) (anchorMap f smallX smallY).value
    (end_preserved (localAnchor site host converts f smallX smallY)
      (initial site host converts f smallX smallY) (request site host converts f smallX smallY)
      (requestKan site host converts f smallX smallY) fits true)).trans
    (initial_reads f smallX smallY)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphAnchorName
