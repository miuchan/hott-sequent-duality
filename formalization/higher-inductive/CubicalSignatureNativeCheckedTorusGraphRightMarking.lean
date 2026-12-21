import CubicalSignatureNativeCheckedTorusGraphSquares
import CubicalSignatureNativeAttachmentAnchoredRightMarking

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphRightMarking

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusLiftedFractions (marked marks geometricMark)
open SignatureNativeCheckedTorusGraphGeometry (physical geometricAnchor geometricRight anchorName anchorName_reads)
open SignatureNativeCheckedTorusGraphSquares (result)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram SignatureNativeCheckedTorusRecordedGlobal.global
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureNativeCheckedTorusRecordedArrows.models
  SignatureNativeCheckedTorusLiftedFractions.recordedCategory SignatureNativeSmallAttachmentModels.category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private abbrev D := @diagram K P scope site host (@converts)
private abbrev shape := attachment site.input Globular.{u}

variable {X Y : RecordedModel (D site host converts)} (f : RecordedArrow (D site host converts) X Y)
  (smallX : Small.{u} ((global site host converts).obj X).total)
  (smallY : Small.{u} ((global site host converts).obj Y).total)

private theorem geometric_marked (covered : marked site host converts f) :
    geometricMark site (geometricRight site host converts f smallX smallY) :=
  @SignatureNativeAttachmentAnchoredFactor.right_marked K P site.input (shape site)
    ((global site host converts).obj X) ((global site host converts).obj Y)
    (physical site host converts f) smallX smallY (anchorName site host converts f smallX smallY)
    (anchorName_reads site host converts f smallX smallY) ((@marks K P scope site host (@converts) X Y f).mpr covered)

/-- The actual preserving right arrow in the selected recorded graph
    is marked whenever the original recorded arrow was marked. -/
theorem right_marked (covered : marked site host converts f) :
    marked site host converts (result site host converts f smallX smallY).right := by
  unfold SignatureNativeCheckedTorusGraphSquares.result
  apply SignatureLocalizedGraphSquares.assemble_right_marked
  · intro A B arrow
    exact @marks K P scope site host (@converts) A B arrow
  · exact geometric_marked site host converts f smallX smallY covered

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphRightMarking
