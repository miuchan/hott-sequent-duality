import CubicalSignatureNativeCheckedTorusConnectorLift

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusConnectorFromChart

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram checked)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel PreservesHorns)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusRoofRetag (original nativeLeg nativeLeg_reads nativeLeg_horns nativeLeg_marked)
open SignatureNativeCheckedTorusConnectorReselection (Chart)
open SignatureNativeCheckedTorusConnectorLift (ReselectedConnector)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked)
open SignatureNativeSmallAttachmentProducts (attachment)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private abbrev D := @diagram K P scope site host (@converts)
private abbrev attached := attachment site.input Globular.{u}
private abbrev view := @global K P scope site host (@converts)
private abbrev native := (@installed K P scope site host (@converts)).models

private theorem readHorns {A B : (native site host converts).Obj}
    (arrow : (native site host converts).Hom A B)
    (keeps : PreservesHorns (checked site host converts A) (checked site host converts B)
      ((D site host converts).base (X := A) (Y := B) arrow)
      ((D site host converts).family (X := A) (Y := B) arrow).value) :
    PreservesHorns ((D site host converts).object A) ((D site host converts).object B)
      ((D site host converts).base (X := A) (Y := B) arrow)
      ((D site host converts).family (X := A) (Y := B) arrow).value := keeps

attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram

set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.global

variable {W : Model (attached site)} {A B : RecordedModel (D site host converts)}
  (first : Arrow W ((view site host converts).obj A)) (next : Arrow W ((view site host converts).obj B))

private abbrev f := @nativeLeg K P scope site host (@converts) W A first
private abbrev g := @nativeLeg K P scope site host (@converts) W B next
private abbrev before := @original K P scope site host (@converts) W
private abbrev firstRead := @nativeLeg_reads K P scope site host (@converts) W A first
private abbrev nextRead := @nativeLeg_reads K P scope site host (@converts) W B next

variable {E₀ E₁ P₀ P₁ : Context.{u}} {over₀ : Map E₀ P₀} {over₁ : Map E₁ P₁}
  {base : Map P₀ P₁} (step : FamilyMap over₀ over₁ base)
  (coordinates : @Chart (native site host converts) (D site host converts) (recovered site host converts W) A B
    (f site host converts first) (g site host converts next) E₀ E₁ P₀ P₁ over₀ over₁ base step)
  (firstKeeps : first.display.value.Preserves W.family.kan ((view site host converts).obj A).family.kan)
  (nextKeeps : next.display.value.Preserves W.family.kan ((view site host converts).obj B).family.kan)
  (lastKan : Kan Cofibrations.original over₁)

private abbrev firstHorn := readHorns site host converts (f site host converts first)
  (@nativeLeg_horns K P scope site host (@converts) W A first (@firstKeeps))
private abbrev nextHorn := readHorns site host converts (g site host converts next)
  (@nativeLeg_horns K P scope site host (@converts) W B next (@nextKeeps))

abbrev selection := @SignatureNativeCheckedTorusConnectorReselection.selected (native site host converts) (D site host converts)
  (recovered site host converts W) A B (f site host converts first) (g site host converts next)
  E₀ E₁ P₀ P₁ over₀ over₁ base step coordinates (before site host converts (W := W))
  (firstRead site host converts first) (nextRead site host converts next)
  (firstHorn site host converts first firstKeeps) (nextHorn site host converts next nextKeeps) lastKan

abbrev toFirst := @SignatureNativeCheckedTorusConnectorReselection.toFirst (native site host converts) (D site host converts)
  (recovered site host converts W) A B (f site host converts first) (g site host converts next)
  E₀ E₁ P₀ P₁ over₀ over₁ base step coordinates (before site host converts (W := W))
  (firstRead site host converts first) (nextRead site host converts next)
  (firstHorn site host converts first firstKeeps) (nextHorn site host converts next nextKeeps) lastKan

abbrev toNext := @SignatureNativeCheckedTorusConnectorReselection.toNext (native site host converts) (D site host converts)
  (recovered site host converts W) A B (f site host converts first) (g site host converts next)
  E₀ E₁ P₀ P₁ over₀ over₁ base step coordinates (before site host converts (W := W))
  (firstRead site host converts first) (nextRead site host converts next)
  (firstHorn site host converts first firstKeeps) (nextHorn site host converts next nextKeeps) lastKan

variable (marked : Marked (attached site) first)

/-- A mixed matching chart with chosen-preserving legs gives an actual
    checker-selected name over the same displayed connector. -/
def readConnector : ReselectedConnector (D site host converts)
    (@SignatureNativeMixedPrefixes.Prefix.Marked K (installed site host converts))
    (f site host converts first) (g site host converts next) :=
  ⟨selection site host converts first next step coordinates firstKeeps nextKeeps lastKan, rfl,
    toFirst site host converts first next step coordinates firstKeeps nextKeeps lastKan,
    toNext site host converts first next step coordinates firstKeeps nextKeeps lastKan,
    HEq.rfl, HEq.rfl, @nativeLeg_marked K P scope site host (@converts) W A first marked⟩

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusConnectorFromChart
