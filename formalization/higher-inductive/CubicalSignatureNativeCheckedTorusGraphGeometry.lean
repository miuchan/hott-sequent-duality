import CubicalSignatureNativeCheckedTorusGraphAnchorCompatibility
import CubicalSignatureNativeCheckedTorusGraphAnchorRecorded
import CubicalSignatureNativeCheckedTorusGraphOriginalFills

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphGeometry

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusLoops (display familyArrow)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusRoofRetag (original)
open SignatureNativeCheckedTorusGraphAnchorName (name reads)
open SignatureNativeCheckedTorusGraphAnchorCompatibility (fits)
open SignatureNativeAttachmentAnchoredFactor
  (anchor model anchorLeft left right into anchor_marked left_marked into_left into_right left_preserves right_preserves)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallAttachmentModels (Model Arrow category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeTorusCheckedHornNames (wedgeMap)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open SignatureNativeRawTorusProduct (Wedge)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection

universe u
noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

private abbrev shape := attachment site.input Globular.{u}
private abbrev D := @diagram K P scope site host converts
private abbrev view := @global K P scope site host converts

variable {X Y : RecordedModel (D site host converts)} (f : RecordedArrow (D site host converts) X Y)
  (smallX : Small.{u} ((view site host converts).obj X).total)
  (smallY : Small.{u} ((view site host converts).obj Y).total)

abbrev physical := @SignatureNativeCheckedTorusGraphOriginalFills.physical K P scope site host converts X Y f

abbrev fitted := fits site host converts (physical site host converts f) smallX smallY

abbrev anchorName := name site host converts (physical site host converts f) smallX smallY (fitted site host converts f smallX smallY)

abbrev anchorRecorded :=
  SignatureNativeCheckedTorusGraphAnchorRecorded.recorded site host converts (physical site host converts f)
    smallX smallY (fitted site host converts f smallX smallY)

abbrev anchorGeometry := anchor (physical site host converts f) smallX smallY (anchorName site host converts f smallX smallY)

theorem anchor_exact :
    anchorGeometry site host converts f smallX smallY = (view site host converts).obj (anchorRecorded site host converts f smallX smallY) :=
  SignatureNativeCheckedTorusGraphAnchorRecorded.reads site host converts (physical site host converts f)
    smallX smallY (fitted site host converts f smallX smallY)

abbrev factorGeometry := model (physical site host converts f) smallX smallY (anchorName site host converts f smallX smallY)

abbrev targetOld := recovered site host converts (factorGeometry site host converts f smallX smallY)

abbrev anchorOld := (anchorRecorded site host converts f smallX smallY).old

abbrev geometricInto := into (physical site host converts f) smallX smallY (anchorName site host converts f smallX smallY)

abbrev anchorName_reads :=
  reads site host converts (physical site host converts f) smallX smallY (fitted site host converts f smallX smallY)

abbrev geometricAnchor :=
  anchorLeft (physical site host converts f) smallX smallY (anchorName site host converts f smallX smallY)
    (anchorName_reads site host converts f smallX smallY)

abbrev geometricLeft :=
  left (physical site host converts f) smallX smallY (anchorName site host converts f smallX smallY)
    (anchorName_reads site host converts f smallX smallY)

abbrev geometricRight :=
  right (physical site host converts f) smallX smallY (anchorName site host converts f smallX smallY)
    (anchorName_reads site host converts f smallX smallY)

/-- The anchored comparison fixes the actual original left leg of
    the chosen preserving fraction. -/
abbrev left_triangle :=
  into_left (physical site host converts f) smallX smallY (anchorName site host converts f smallX smallY)
    (anchorName_reads site host converts f smallX smallY)

/-- The anchored comparison fixes the complete original right arrow. -/
abbrev right_triangle :=
  into_right (physical site host converts f) smallX smallY (anchorName site host converts f smallX smallY)
    (anchorName_reads site host converts f smallX smallY)

abbrev left_chosen :=
  @left_preserves K P site.input (shape site) ((view site host converts).obj X) ((view site host converts).obj Y)
    (physical site host converts f) smallX smallY (anchorName site host converts f smallX smallY)
    (anchorName_reads site host converts f smallX smallY)

abbrev right_chosen :=
  @right_preserves K P site.input (shape site) ((view site host converts).obj X) ((view site host converts).obj Y)
    (physical site host converts f) smallX smallY (anchorName site host converts f smallX smallY)
    (anchorName_reads site host converts f smallX smallY)

abbrev left_mark :=
  left_marked (physical site host converts f) smallX smallY (anchorName site host converts f smallX smallY)
    (anchorName_reads site host converts f smallX smallY)

abbrev anchor_mark :=
  anchor_marked (physical site host converts f) smallX smallY (anchorName site host converts f smallX smallY)
    (anchorName_reads site host converts f smallX smallY)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphGeometry
