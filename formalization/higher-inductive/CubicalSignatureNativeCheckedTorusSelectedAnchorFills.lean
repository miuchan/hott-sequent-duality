import CubicalSignatureNativeCheckedTorusGraphOriginalFills
import CubicalSignatureNativeCheckedTorusSelectedName
import CubicalSignatureNativeCheckedTorusFifthFull

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusSelectedAnchorFills

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusSelectedName (ChecksJ selected selected_reads)
open SignatureNativeCheckedTorusFifthFull (recordedLift)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

section Reidentify

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} {shape : Attachment arity}
  {A A' B B' : Model shape}

private def retag (first : A = A') (next : B = B') (f : Arrow A B) : Arrow A' B' := by
  cases first
  cases next
  exact f

private theorem retag_roundtrip (first : A' = A) (next : B' = B) (f : Arrow A B) :
    retag first next (retag first.symm next.symm f) = f := by
  cases first
  cases next
  rfl

private def retagBox (first : A = A') {d : Nat} (box : Box A.project d) : Box A'.project d := by
  cases first
  exact box

private theorem retagExtent (first : A = A') {d : Nat} (box : Box A.project d) :
    (retagBox first box).extent = box.extent := by
  cases first
  rfl

private theorem retagFilling (first : A = A') (next : B = B') (f : Arrow A B)
    {d : Nat} (box : Box A.project d) (allowed : Cofibrations.original.allows box.extent)
    (old : f.value.apply (A.family.kan.cchmFilling.fill box allowed) =
      B.family.kan.cchmFilling.fill (f.display.value.mapBox box) allowed) :
    let request := retagBox first box
    let permitted : Cofibrations.original.allows request.extent := (retagExtent first box).symm ▸ allowed
    (retag first next f).value.apply (A'.family.kan.cchmFilling.fill request permitted) =
      B'.family.kan.cchmFilling.fill ((retag first next f).display.value.mapBox request) permitted := by
  cases first
  cases next
  exact old

end Reidentify

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.global
set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureNativeCheckedTorusRecordedArrows.models SignatureNativeSmallAttachmentModels.category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

private abbrev D := @diagram K P scope site host (@converts)
private abbrev view := @global K P scope site host (@converts)
private abbrev shape := attachment site.input Globular.{u}

variable {A B : Model (shape site)} (first : ChecksJ site host converts A) (next : ChecksJ site host converts B)

private abbrev old := selected site host converts A first
private abbrev new := selected site host converts B next
private abbrev sourceExact := selected_reads site host converts A first
private abbrev targetExact := selected_reads site host converts B next

variable (f : Arrow A B)

private abbrev moved := retag (sourceExact site host converts first).symm (targetExact site host converts next).symm f

/-- Strictly recover the original selected anchor arrow, with both
    renderings identified by their full recorded names. -/
def native : RecordedArrow (D site host converts) (old site host converts first) (new site host converts next) :=
  (recordedLift site host converts).lift (moved site host converts first next f)

private theorem native_reads : (view site host converts).map (native site host converts first next f) = moved site host converts first next f :=
  (recordedLift site host converts).reads (moved site host converts first next f)

/-- Reidentifying the rendered native arrow returns the literal original arrow. -/
theorem reads : retag (sourceExact site host converts first) (targetExact site host converts next)
    ((view site host converts).map (native site host converts first next f)) = f :=
  (congrArg (retag (sourceExact site host converts first) (targetExact site host converts next))
    (native_reads site host converts first next f)).trans
    (retag_roundtrip (sourceExact site host converts first) (targetExact site host converts next) f)

abbrev parameter := (SignatureNativeCheckedTorusGraphOriginalFills.localEnd site host converts (old site host converts first)).scope.total

variable (order : Bool) {d : Nat} (point : (parameter site host converts first).At d)

private abbrev checkedBox := SignatureNativeCheckedTorusGraphOriginalFills.request site host converts
  (X := old site host converts first) order point
private abbrev checkedAllowed := SignatureNativeCheckedTorusGraphOriginalFills.allowed site host converts
  (X := old site host converts first) order point

/-- The physical J request for this original kept source. -/
abbrev request : Box A.project ((d+1)+1) := retagBox (sourceExact site host converts first)
  (checkedBox site host converts first order point)

theorem allowed : Cofibrations.original.allows (request site host converts first order point).extent :=
  (retagExtent (sourceExact site host converts first) (checkedBox site host converts first order point)).symm ▸
    checkedAllowed site host converts first order point

include next in
/-- A strict arrow between selected kept boundaries respects the entire
    chosen J response after reading back to the original physical displays. -/
theorem known : f.value.apply (A.family.kan.cchmFilling.fill (request site host converts first order point)
      (allowed site host converts first order point)) =
    B.family.kan.cchmFilling.fill (f.display.value.mapBox (request site host converts first order point))
      (allowed site host converts first order point) := by
  have original := SignatureNativeCheckedTorusGraphOriginalFills.known site host converts
    (native site host converts first next f) order point
  have transported := retagFilling (sourceExact site host converts first) (targetExact site host converts next)
    ((view site host converts).map (native site host converts first next f))
    (checkedBox site host converts first order point) (checkedAllowed site host converts first order point) original
  exact Eq.mp (congrArg (fun move : Arrow A B =>
    move.value.apply (A.family.kan.cchmFilling.fill (request site host converts first order point)
      (allowed site host converts first order point)) =
    B.family.kan.cchmFilling.fill (move.display.value.mapBox (request site host converts first order point))
      (allowed site host converts first order point)) (reads site host converts first next f)) transported

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusSelectedAnchorFills
