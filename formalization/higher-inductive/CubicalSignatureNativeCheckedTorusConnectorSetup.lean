import CubicalSignatureNativeCheckedTorusChartRetag
import CubicalSignatureNativeSmallAttachmentConnectorCharts

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusConnectorSetup

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (Marks Roof refine normalKan)
open SignatureNativeSmallAttachmentRoofConnectorModels (normalModel left_marked)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion commonUpper)
open SignatureNativeSmallAttachmentConnectorCharts
  (connectorIso firstIso nextIso firstLeg nextLeg rawIndex connector_projection connector_first connector_next)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusRoofRetag (nativeLeg nativeLeg_marked)
open SignatureNativeCheckedTorusChartRetag (connectorChart)
open SignatureNativeJointRefinementConnector (left right)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open OperationalHypercovers (Cocycle)
open GuardedCarrierReflection

universe u

noncomputable section

section Cast

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} {a : Attachment arity}
  {W Y Z : Model a} (same : Y = Z)

private def retagged (f : Arrow W Y) : Arrow W Z :=
  MarkedComma.castArrow (A := category a) rfl same f

private def retaggedIso {E : Context.{u}} (chart : Iso E Y.total) : Iso E Z.total :=
  same ▸ chart

private theorem retagged_reads {E F : Context.{u}} (first : Iso E W.total) (next : Iso F Y.total)
    (raw : Map E F) (f : Arrow W Y)
    (reads : first.backward.thenMap (raw.thenMap next.forward) = f.value) :
    first.backward.thenMap (raw.thenMap (retaggedIso same next).forward) = (retagged same f).value := by
  cases same
  exact reads

private theorem retagged_mark (f : Arrow W Y) (mark : Marked a f) :
    Marked a (retagged same f) := by
  cases same
  exact mark

end Cast

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option maxHeartbeats 1100000

private abbrev D := @diagram K P scope site host converts
private abbrev shape := attachment site.input Globular.{u}
private abbrev named (X : RecordedModel (D site host converts)) := (@global K P scope site host converts).obj X

variable {X Y : Model (shape site)} {R T : Roof site.input Globular.{u} (X := X) (Y := Y)}
  (e : Cocycle.Refinement (@Marks K P site.input Globular.{u}) R T)
  (first : ReifiedMotion site.input Globular.{u} R) (next : ReifiedMotion site.input Globular.{u} T)
  {A B : RecordedModel (D site host converts)}
  (first_reads : first.upper.apex = named site host converts A)
  (next_reads : next.upper.apex = named site host converts B)

include first_reads in
private theorem first_endpoint :
    (normalModel site.input Globular.{u} first.physicalLine first.small) = named site host converts A :=
  (congrArg (fun item : Roof site.input Globular.{u} (X := X) (Y := Y) => item.apex) first.upper_eq).trans first_reads

include next_reads in
private theorem next_endpoint :
    (normalModel site.input Globular.{u} next.physicalLine next.small) = named site host converts B :=
  (congrArg (fun item : Roof site.input Globular.{u} (X := X) (Y := Y) => item.apex) next.upper_eq).trans next_reads

abbrev leftArrow :=
  retagged (first_endpoint site host converts first first_reads)
    (firstLeg site.input Globular.{u} e first next)

abbrev rightArrow :=
  retagged (next_endpoint site host converts next next_reads)
    (nextLeg site.input Globular.{u} e first next)

def chart :=
  @connectorChart K P scope site host converts (commonUpper site.input Globular.{u} e first next).apex A B
    (leftArrow site host converts e first next first_reads)
    (rightArrow site host converts e first next next_reads)
    _ _ _ _ _ _ _ (refine site.input Globular.{u} R T e)
    (connectorIso site.input Globular.{u} e first next)
    (retaggedIso (first_endpoint site host converts first first_reads) (firstIso site.input Globular.{u} first))
    (retaggedIso (next_endpoint site host converts next next_reads) (nextIso site.input Globular.{u} next))
    (rawIndex site.input Globular.{u} (R := R))
    (connector_projection site.input Globular.{u} e first next)
    (retagged_reads (first_endpoint site host converts first first_reads) _ _ _ _
      (connector_first site.input Globular.{u} e first next))
    (retagged_reads (next_endpoint site host converts next next_reads) _ _ _ _
      (connector_next site.input Globular.{u} e first next))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusConnectorSetup
