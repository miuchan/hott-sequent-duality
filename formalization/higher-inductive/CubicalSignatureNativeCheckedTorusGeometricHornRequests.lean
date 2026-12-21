import CubicalSignatureNativeCheckedTorusGraphCharts
import CubicalSignatureNativeTorusChartHornReads
import CubicalSignatureNativeTorusAnchoredSeed
import CubicalSignatureNativeTorusAnchoredSelection

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusGeometricHornRequests

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeTorusWedgeEquivalences (globularWedge)
open SignatureNativeCheckedTorusShapeModels (forgetPrefix)
open SignatureNativeCheckedTorusShapeKanBridge (checkedArrow recovered_display recovered_family)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (PreservesHorns)
open SignatureNativeCheckedTorusSelectedName (ChecksJ)
open SignatureNativeTorusAnchoredSelection (original_fill)
open SignatureNativeTorusHornPreservation (native_preserves_wedge)
open SignatureNativeTorusHornReads (ambientBox ambientAllowed)
open SignatureNativeTorusChartHornReads (box_image selected_of_physical)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

private abbrev D := @diagram K P scope site host (@converts)
private abbrev ShapeModel := Model (attachment site.input Globular.{u})

abbrev old (M : ShapeModel site) := (forgetPrefix site host converts globularWedge.{u}).obj M

abbrev checked (M : ShapeModel site) := (D site host converts).object (old site host converts M)

abbrev chart (M : ShapeModel site) :=
  SignatureNativeCheckedTorusGraphCharts.chart site host converts (old site host converts M)
    (recovered_display site host converts M)

/-- Read the actual checked request in the geometric display, retaining
    its two fresh clocks and every side of the original box. -/
def request (M : ShapeModel site) (order : Bool) {d : Nat}
    (point : (checked site host converts M).scope.total.At d) : Box M.project ((d+1)+1) :=
  (chart site host converts M).mapBox (ambientBox (checked site host converts M).reader order point)

theorem allowed (M : ShapeModel site) (order : Bool) {d : Nat}
    (point : (checked site host converts M).scope.total.At d) :
    Cofibrations.original.allows (request site host converts M order point).extent :=
  ambientAllowed (checked site host converts M).reader order point

variable {M N : ShapeModel site} (move : Arrow M N)

abbrev native := checkedArrow site host converts move

local notation "Before" => checked site host converts M
local notation "After" => checked site host converts N
local notation "Native" => native site host converts move

private abbrev lexical := (D site host converts).family (X := old site host converts M) (Y := old site host converts N) Native
private abbrev change := (D site host converts).base (X := old site host converts M) (Y := old site host converts N) Native

abbrev baseChange := @change

private abbrev indices :=
  SignatureNativeCheckedTorusGraphCharts.indices site host converts (recovered_display site host converts M)
    (recovered_display site host converts N) Native move.display (recovered_family site host converts move)

private abbrev values :=
  SignatureNativeCheckedTorusGraphCharts.commutes site host converts (recovered_display site host converts M)
    (recovered_display site host converts N) Native move.display (recovered_family site host converts move)

/-- Ordinary strict geometric refinements transport the two actual
    requests, independently of the composition outputs at those requests. -/
theorem request_map (order : Bool) {d : Nat} (point : (Before).scope.total.At d) :
    move.display.value.mapBox (request site host converts M order point) =
      request site host converts N order ((change site host converts move).apply point) :=
  box_image (Before).reader (After).reader (lexical site host converts move)
    (chart site host converts M) (chart site host converts N) move.display.value
    (indices site host converts move) (values site host converts move)
    (native_preserves_wedge site host converts Native) order point

/-- Only the two declared composition requests are needed to obtain
    strict compatibility of the entire checked horn name along this arrow. -/
theorem preserves_horns
    (keeps : ∀ order {d : Nat} (point : (Before).scope.total.At d),
      let box := request site host converts M order point
      let ok := allowed site host converts M order point
      move.value.apply (M.family.kan.compose box ok) =
        N.family.kan.compose (move.display.value.mapBox box) ok) :
    PreservesHorns Before After (change site host converts move) (lexical site host converts move).value :=
  selected_of_physical (Before).reader (After).reader (lexical site host converts move)
    (chart site host converts M) (chart site host converts N) move.display.value
    (indices site host converts move) (values site host converts move) (native_preserves_wedge site host converts Native)
    M.family.kan N.family.kan
    (SignatureNativeCheckedTorusGraphCharts.preserves site host converts (old site host converts M)
      (recovered_display site host converts M))
    (SignatureNativeCheckedTorusGraphCharts.preserves site host converts (old site host converts N)
      (recovered_display site host converts N))
    (SignatureNativeCheckedTorusGraphCharts.injective site host converts (old site host converts N)
      (recovered_display site host converts N)) keeps

/-- The chosen whole filler of a selected geometric source transports
    through a strict arrow to a selected geometric target at the same
    request used in the scoped completion. -/
theorem selected_filling (first : ChecksJ site host converts M) (next : ChecksJ site host converts N)
    (order : Bool) {d : Nat} (point : (Before).scope.total.At d) :
    let box := request site host converts M order point
    let ok := allowed site host converts M order point
    move.value.apply (M.family.kan.cchmFilling.fill box ok) =
      N.family.kan.cchmFilling.fill (move.display.value.mapBox box) ok :=
  original_fill (Before).reader (After).reader move.display.value M.family.kan N.family.kan
    (lexical site host converts move) (chart site host converts M) (chart site host converts N)
    (indices site host converts move) (values site host converts move)
    (SignatureNativeCheckedTorusGraphCharts.preserves site host converts (old site host converts M)
      (recovered_display site host converts M))
    (SignatureNativeCheckedTorusGraphCharts.preserves site host converts (old site host converts N)
      (recovered_display site host converts N))
    (SignatureNativeTorusAnchoredSeed.selected_arrow site host converts move first next) order point

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusGeometricHornRequests
