import CubicalSignatureNativeCheckedTorusRoofRetag
import CubicalSignatureNativeCheckedTorusRecordedFull
import CubicalSignatureNativeCheckedTorusRecordedRoofView

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRecordedRoofReflection

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusRecordedArrows.Native (recorded RecordedMarked)
open SignatureNativeCheckedTorusRecordedGlobal (global nameAt_injective mark_agrees)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusRoofRetag (recover_selected)
open SignatureNativeCheckedTorusRecordedFull (faithful)
open SignatureNativeCheckedTorusRecordedRoofView (geometric render_injective render_faithful)
open SignatureNativeSmallAttachmentModels (category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (Marks)
open SignatureNativeTorusRecordedModels (Globular)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

/-- The geometric display of a recorded label determines its old
    prefix and its full selected name. -/
theorem object_injective : Function.Injective (global site host converts).obj := by
  intro first next same
  have old : first.old = next.old :=
    (recover_selected site host converts first).symm.trans
      ((congrArg (recovered site host converts) same).trans (recover_selected site host converts next))
  rcases first with ⟨firstOld, firstName, firstSelected⟩
  rcases next with ⟨nextOld, nextName, nextSelected⟩
  change firstOld = nextOld at old
  subst nextOld
  have names := nameAt_injective site host converts firstOld same
  cases names
  rfl

private abbrev D := @diagram K P scope site host (@converts)
private abbrev native := @recorded K P scope site host (@converts)
private abbrev ambient := category (attachment site.input Globular.{u})
private abbrev view := @global K P scope site host (@converts)
private abbrev covers := @RecordedMarked K P scope site host (@converts)
private abbrev marked := @Marks K P site.input Globular.{u}

private theorem preserves {A B : (native site host converts).Obj}
    (edge : (native site host converts).Hom A B) (proof : covers site host converts edge) :
    marked site ((view site host converts).map edge) :=
  (@mark_agrees K P scope site host (@converts) A B edge).mpr proof

private theorem reflects {A B : (native site host converts).Obj}
    {first next : (native site host converts).Hom A B}
    (same : (view site host converts).map first = (view site host converts).map next) :
    first = next :=
  @faithful K P scope site host (@converts) A B first next same

variable (X Y : RecordedModel (D site host converts))

/-- The displayed roof determines the original recorded apex, both
    strict legs and the inherited mark. -/
theorem roof_injective : Function.Injective (geometric site host converts X Y).obj :=
  @render_injective (native site host converts) (ambient site) (view site host converts)
    (@covers K P scope site host (@converts)) (@marked K P scope site)
    (@preserves K P scope site host (@converts)) X Y (object_injective site host converts)
    (@reflects K P scope site host (@converts))

/-- The geometric diagram also reflects equality of the strict original
    refinements between the retained roofs. -/
abbrev refinement_faithful :=
  @render_faithful (native site host converts) (ambient site) (view site host converts)
    (@covers K P scope site host (@converts)) (@marked K P scope site)
    (@preserves K P scope site host (@converts)) X Y (@reflects K P scope site host (@converts))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRecordedRoofReflection
