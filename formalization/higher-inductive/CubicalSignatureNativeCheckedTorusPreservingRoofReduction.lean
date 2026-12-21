import CubicalSignaturePreservingRoofReduction
import CubicalSignatureNativeCheckedTorusGraphRightMarking
import CubicalSignatureNativeCheckedTorusPreservingCategory
import CubicalSignatureNativeFullGuardedJSmallness

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusPreservingRoofReduction

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusRecordedArrows.Native (recorded RecordedMarked)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusPreservingCategory (preserving)
open SignatureNativeCheckedTorusRecordedPreserves (Preserves preserves_id preserves_comp)
open SignatureNativeCheckedTorusGraphSquares (anchor target result)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeFullGuardedJSmallness (displayedSmall)
open SignatureLocalizedGraphSquares (Squares)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.global
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureNativeCheckedTorusRecordedArrows.models
  SignatureNativeCheckedTorusLiftedFractions.recordedCategory SignatureNativeSmallAttachmentModels.category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

private abbrev C := recorded site host converts
private abbrev weak := @RecordedMarked K P scope site host (@converts)
private abbrev good := @Preserves K P scope site host (@converts)

private theorem composeMark {X Y Z : (C site host converts).Obj}
    {f : (C site host converts).Hom X Y} {g : (C site host converts).Hom Y Z}
    (first : weak site host converts f) (next : weak site host converts g) :
    weak site host converts ((C site host converts).thenDo f g) :=
  (installed site host converts).composeMarked first next

variable (small : ∀ model : P.models.Obj, Small.{u} (site.input.space model))

private abbrev smallTotal (vertex : (C site host converts).Obj) :=
  let geometry := (global site host converts).obj vertex
  displayedSmall geometry.family.family (small geometry.old)

variable {A B : (C site host converts).Obj} (arrow : (C site host converts).Hom A B)

private abbrev H := @anchor K P scope site host (@converts) A B arrow
  (smallTotal site host converts small A) (smallTotal site host converts small B)

private abbrev V := @target K P scope site host (@converts) A B arrow
  (smallTotal site host converts small A) (smallTotal site host converts small B)

set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusGraphSquares.result

private def frame : Squares (weak site host converts) (good site host converts)
    (H := H site host converts small arrow) (V := V site host converts small arrow) arrow :=
  @result K P scope site host (@converts) A B arrow
    (smallTotal site host converts small A) (smallTotal site host converts small B)

private def graph : Σ H V : (C site host converts).Obj,
    Squares (weak site host converts) (good site host converts) (H := H) (V := V) arrow :=
  ⟨H site host converts small arrow, V site host converts small arrow, frame site host converts small arrow⟩

private theorem graphMark (covered : weak site host converts arrow) :
    weak site host converts (graph site host converts small arrow).2.2.right :=
  @SignatureNativeCheckedTorusGraphRightMarking.right_marked K P scope site host (@converts) A B arrow
    (smallTotal site host converts small A) (smallTotal site host converts small B) covered

variable {X Y : (C site host converts).Obj} (roof : Cocycle (@weak K P scope site host (@converts)) X Y)

/-- Replace both legs of any actual original recorded cocycle via the
    two literal strict anchored refinement spans. -/
abbrev reduction :=
  @SignaturePreservingRoofReduction.reduce (C site host converts) (@weak K P scope site host (@converts))
    (@good K P scope site host (@converts)) (@composeMark K P scope site host (@converts)) X Y roof
    (@preserves_comp K P scope site host (@converts)) (@graph K P scope site host (@converts) small)
    (@graphMark K P scope site host (@converts) small)

/-- The resulting marked cocycle belongs to the actual preserving-recorded
    category, with its two original endpoint charts. -/
abbrev preservingRoof :=
  @SignaturePreservingRoofReduction.preservingRoof (C site host converts) (@weak K P scope site host (@converts))
    (@good K P scope site host (@converts)) X Y roof (@preserves_comp K P scope site host (@converts))
    (@preserves_id K P scope site host (@converts)) (reduction site host converts small roof)

abbrev preserving_read :=
  @SignaturePreservingRoofReduction.preserving_read (C site host converts) (@weak K P scope site host (@converts))
    (@good K P scope site host (@converts)) X Y roof (@preserves_comp K P scope site host (@converts))
    (@preserves_id K P scope site host (@converts)) (reduction site host converts small roof)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusPreservingRoofReduction
