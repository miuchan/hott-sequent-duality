import CubicalSignatureNativeCheckedTorusSelectedAnchorFills
import CubicalSignatureNativeCheckedTorusGraphCharts

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusSelectedAnchorFills

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusSelectedName (ChecksJ selected selected_reads)
open SignatureNativeCheckedTorusLoops (display)
open SignatureNativeTorusHornReads (ambientBox)
open SignatureNativeSmallAttachmentModels (Attachment Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)

universe u

noncomputable section

private def retagRequest {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} {shape : Attachment arity}
    {A B : Model shape} (same : A = B) {d : Nat} (box : Box A.project d) : Box B.project d := by
  cases same
  exact box

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000

private abbrev D := @diagram K P scope site host (@converts)
private abbrev shape := attachment site.input Globular.{u}
private abbrev view := @global K P scope site host (@converts)

section ExactChart

variable (X : RecordedModel (D site host converts)) {A : Model (shape site)}
  (same : (view site host converts).obj X = A)

include same in
private theorem chart_display : display site host converts X.old = A.display :=
  congrArg Model.display same

private abbrev readChart := SignatureNativeCheckedTorusGraphCharts.chart site host converts X.old
  (chart_display site host converts X same)

private theorem request_on_chart (order : Bool) {d : Nat}
    (point : (SignatureNativeCheckedTorusGraphOriginalFills.localEnd site host converts X).scope.total.At d) :
    retagRequest same (SignatureNativeCheckedTorusGraphOriginalFills.request site host converts (X := X) order point) =
      (readChart site host converts X same).mapBox
        (ambientBox (SignatureNativeCheckedTorusGraphOriginalFills.localEnd site host converts X).reader order point) := by
  cases same
  rfl

end ExactChart

variable {A : Model (shape site)} (first : ChecksJ site host converts A)

private abbrev chosen := selected site host converts A first

/-- Read the actual retained source into its unchanged physical chart. -/
abbrev chart := readChart site host converts (chosen site host converts first) (selected_reads site host converts A first)

/-- The original physical request is exactly the image of its actual
    lexical `J` box in the retained chart. -/
theorem request_reads (order : Bool) {d : Nat} (point : (parameter site host converts first).At d) :
    request site host converts first order point = (chart site host converts first).mapBox
      (ambientBox (SignatureNativeCheckedTorusGraphOriginalFills.localEnd site host converts
        (chosen site host converts first)).reader order point) :=
  request_on_chart site host converts (chosen site host converts first) (selected_reads site host converts A first) order point

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusSelectedAnchorFills
