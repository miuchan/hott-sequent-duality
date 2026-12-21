import CubicalSignatureNativeCheckedTorusGeometricHornRequests

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusGeometricHornRequests

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeCheckedTorusShapeKanBridge (recovered_display)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (PreservesHorns RecordedModel)
open SignatureNativeCheckedTorusSelectedName (ChecksJ)
open SignatureNativeCheckedTorusRoofRetag (nativeLeg nativeLeg_family)
open SignatureNativeTorusRoofLexicalProfile (geometric)
open SignatureNativeTorusAnchoredSelection (original_fill)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

private abbrev D := @diagram K P scope site host (@converts)
private abbrev ShapeModel := Model (attachment site.input Globular.{u})

variable {M : ShapeModel site}

local notation "Before" => checked site host converts M

variable {label : RecordedModel (D site host converts)}
  (leg : Arrow M (geometric site host converts label))

private abbrev destination := (D site host converts).object label.old
private abbrev nativeExterior := nativeLeg site host converts leg
private abbrev exteriorMap := (D site host converts).family (nativeExterior site host converts leg)
private abbrev destinationChart :=
  SignatureNativeCheckedTorusGraphCharts.chart site host converts (actual := (geometric site host converts label).display) label.old rfl

local notation "Next" => destination site host converts (label := label)
local notation "Native" => nativeExterior site host converts leg
local notation "MapLeg" => exteriorMap site host converts leg
local notation "NextChart" => destinationChart site host converts (label := label)

private theorem exact_indices :
    (SignatureNativeCheckedTorusGraphCharts.base site host converts (old site host converts M)
      (recovered_display site host converts M)).thenMap (site.input.change leg.old) =
      ((D site host converts).base Native).thenMap
        (SignatureNativeCheckedTorusGraphCharts.base site host converts label.old
          (actual := (geometric site host converts label).display) rfl) :=
  SignatureNativeCheckedTorusGraphCharts.indices site host converts
    (recovered_display site host converts M) rfl Native leg.display (nativeLeg_family site host converts leg)

private theorem exact_values :
    (chart site host converts M).value.thenMap leg.value = (MapLeg).value.thenMap (NextChart).value :=
  SignatureNativeCheckedTorusGraphCharts.commutes site host converts
    (recovered_display site host converts M) rfl Native leg.display (nativeLeg_family site host converts leg)

/-- The same physical request needs only the original recorded label of
    an exterior target. Both charts use the literal original displays. -/
theorem exterior_filling (first : ChecksJ site host converts M)
    (order : Bool) {d : Nat} (point : (Before).scope.total.At d) :
    let box := request site host converts M order point
    let ok := allowed site host converts M order point
    leg.value.apply (M.family.kan.cchmFilling.fill box ok) =
      (geometric site host converts label).family.kan.cchmFilling.fill (leg.display.value.mapBox box) ok :=
  original_fill (Before).reader (Next).reader leg.display.value M.family.kan (geometric site host converts label).family.kan
    MapLeg (chart site host converts M) NextChart (exact_indices site host converts leg) (exact_values site host converts leg)
    (SignatureNativeCheckedTorusGraphCharts.preserves site host converts (old site host converts M)
      (recovered_display site host converts M))
    (SignatureNativeCheckedTorusGraphCharts.preserves site host converts label.old
      (actual := (geometric site host converts label).display) rfl)
    (SignatureNativeTorusAnchoredSeed.selected_leg site host converts leg first) order point

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusGeometricHornRequests
