import CubicalSignatureNativeCheckedTorusPreservingPath
import CubicalSignatureNativeCheckedTorusConnectorGeometricTriangles

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusPreservingAlternateLegs

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow)
open SignatureNativeCheckedTorusRecordedArrows.Native (RecordedMarked)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusRoofRetag (nativeLeg nativeLeg_reads nativeLeg_family nativeLeg_marked)
open SignatureNativeCheckedTorusPreservingPath (selected selected_reads)
open SignatureNativeCheckedTorusConnectorTriangles (RecordedRoof UpperReads)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked)
open SignatureNativeSmallAttachmentHypercovers (hypercovers)
open SignatureNativeSmallAttachmentRoofConnector (Roof)
open SignatureNativePreservingPathFactorization (forget finish graph forget_marked)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection

universe u

noncomputable section

private theorem same_arrow {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths}
    {attached : SignatureNativeSmallAttachmentModels.Attachment arity} {A A' B B' : Model attached}
    (a : A = A') (b : B = B') {f : Arrow A B} {g : Arrow A' B'} (reads : HEq f.display g.display) :
    HEq f g := by
  cases a
  cases b
  rcases f with ⟨_one, _valid⟩
  rcases g with ⟨_two, _checked⟩
  cases eq_of_heq reads
  rfl

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private abbrev applied := attachment site.input Globular.{u}
private abbrev D := @diagram K P scope site host (@converts)
private abbrev named (X : RecordedModel (D site host converts)) : Model (applied site) :=
  (@global K P scope site host (@converts)).obj X

variable {A X Y : RecordedModel (D site host converts)}
  (f : Arrow (named site host converts A) (named site host converts X))
  (g : Arrow (named site host converts A) (named site host converts Y))
  (keeps : g.display.value.Preserves (named site host converts A).family.kan (named site host converts Y).family.kan)

abbrev actual := @selected K P scope site host (@converts) A Y g keeps
abbrev physical := SignatureNativeCheckedTorusPreservingPath.geometric site host converts g keeps

abbrev firstValue := (forget (applied site) g keeps).thenDo f
abbrev nextValue := finish (applied site) g keeps
abbrev graphValue := graph (applied site) g keeps

/-- The actual checked arrow to the fixed left endpoint, on the exact
    underlying pointwise path projection. -/
def left : RecordedArrow (D site host converts) (actual site host converts g keeps) X where
  old := @nativeLeg K P scope site host (@converts) (physical site host converts g keeps) X
    (firstValue site host converts f g keeps)
  agrees := @nativeLeg_reads K P scope site host (@converts) (physical site host converts g keeps) X
    (firstValue site host converts f g keeps)

def right : RecordedArrow (D site host converts) (actual site host converts g keeps) Y where
  old := @nativeLeg K P scope site host (@converts) (physical site host converts g keeps) Y
    (nextValue site host converts g keeps)
  agrees := @nativeLeg_reads K P scope site host (@converts) (physical site host converts g keeps) Y
    (nextValue site host converts g keeps)

def originalGraph : RecordedArrow (D site host converts) A (actual site host converts g keeps) where
  old := @SignatureNativeCheckedTorusOutgoingLeg.lift K P scope site host (@converts) A (physical site host converts g keeps)
    (graphValue site host converts g keeps)
  agrees := @SignatureNativeCheckedTorusOutgoingLeg.name_reads K P scope site host (@converts) A
    (physical site host converts g keeps) (graphValue site host converts g keeps)

variable (mark : Marked (applied site) f)

include mark in
private theorem raw_marked :
    Marked (applied site) (firstValue site host converts f g keeps) :=
  (hypercovers (applied site)).composition (forget_marked (applied site) g keeps) mark

/-- The left mark is inherited by the actual checked earlier leg. -/
abbrev left_marked :=
  @nativeLeg_marked K P scope site host (@converts) (physical site host converts g keeps) X
    (firstValue site host converts f g keeps) (raw_marked site host converts f g keeps mark)

abbrev geometric : Roof site.input Globular.{u} (X := named site host converts X) (Y := named site host converts Y) :=
  ⟨physical site host converts g keeps, firstValue site host converts f g keeps, nextValue site host converts g keeps,
    raw_marked site host converts f g keeps mark⟩

theorem left_reads :
    HEq (firstValue site host converts f g keeps)
      ((global site host converts).map (left site host converts f g keeps)) :=
  same_arrow (@selected_reads K P scope site host (@converts) A Y g keeps).symm rfl
    (@nativeLeg_family K P scope site host (@converts) (physical site host converts g keeps) X
      (firstValue site host converts f g keeps)).symm

theorem right_reads :
    HEq (nextValue site host converts g keeps)
      ((global site host converts).map (right site host converts g keeps)) :=
  same_arrow (@selected_reads K P scope site host (@converts) A Y g keeps).symm rfl
    (@nativeLeg_family K P scope site host (@converts) (physical site host converts g keeps) Y
      (nextValue site host converts g keeps)).symm

theorem graph_reads :
    HEq (graphValue site host converts g keeps)
      ((global site host converts).map (originalGraph site host converts g keeps)) :=
  same_arrow rfl (@selected_reads K P scope site host (@converts) A Y g keeps).symm
    (@SignatureNativeCheckedTorusOutgoingLeg.display_heq K P scope site host (@converts) A
      (physical site host converts g keeps) (graphValue site host converts g keeps)).symm

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusPreservingAlternateLegs
