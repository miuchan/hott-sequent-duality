import CubicalSignatureNativeCheckedTorusRoofPostConnector
import CubicalSignatureNativeCheckedTorusChartRetag
import CubicalSignatureNativeCheckedTorusConnectorLift

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusPostConnectorSelection

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram checked)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow PreservesHorns)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusRoofRetag (original nativeLeg nativeLeg_reads nativeLeg_horns nativeLeg_marked)
open SignatureNativeCheckedTorusChartRetag (connectorChart)
open SignatureNativeCheckedTorusConnectorLift (ReselectedConnector)
open SignatureNativeCheckedTorusRoofGraphFunctor (posts)
open SignatureNativeSmallAttachmentRoofConnector (Roof Marks normalKan)
open SignatureNativeSmallAttachmentRoofConnectorModels (normalModel)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureNativeCheckedTorusRoofPostMatching (step)
open SignatureNativeCheckedTorusRoofPostConnector
  (common firstIso nextIso connectorIso index connector_projection connector_first connector_next
    toPostUpper toUpperPost toPostUpper_preserves toUpperPost_preserves toPostUpper_marked firstReadArrow nextReadArrow)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection
open OperationalHypercovers (Cocycle)
open CubicalMaps (Iso)

universe u

noncomputable section

section Retag

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} {attached : Attachment arity}
  {W A B : Model attached} (same : A = B)

private def retag (arrow : Arrow W A) : Arrow W B :=
  MarkedComma.castArrow (A := category attached) rfl same arrow

private def retagIso {E : Context.{u}} (source : Iso E A.total) : Iso E B.total := same ▸ source

private theorem retag_reads {E F : Context.{u}} (source : Iso E W.total) (target : Iso F A.total)
    (raw : Map E F) (arrow : Arrow W A)
    (reads : source.backward.thenMap (raw.thenMap target.forward) = arrow.value) :
    source.backward.thenMap (raw.thenMap (retagIso same target).forward) = (retag same arrow).value := by
  cases same
  exact reads

private theorem retag_preserves (arrow : Arrow W A)
    (keeps : arrow.display.value.Preserves W.family.kan A.family.kan) :
    (retag same arrow).display.value.Preserves W.family.kan B.family.kan := by
  cases same
  intro d box allowed
  exact keeps box allowed

private theorem retag_marked (arrow : Arrow W A) (cert : Marked attached arrow) :
    Marked attached (retag same arrow) := by
  cases same
  exact cert

end Retag

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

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

attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.global

variable {X Y Z : Model (attached site)} {R : Roof site.input Globular.{u} (X := X) (Y := Y)}
  (along : Arrow Y Z) (first : ReifiedMotion site.input Globular.{u} R)
  (next : ReifiedMotion site.input Globular.{u} (@posts K P scope site X Y Z along R))
  {A B : RecordedModel (D site host converts)}
  (firstReads : first.upper.apex = (view site host converts).obj A)
  (nextReads : next.upper.apex = (view site host converts).obj B)

private abbrev W := (common site along first next).apex
private abbrev old := recovered site host converts (W site along first next)
private abbrev change := step site R along
include firstReads in
private theorem firstEndpoint : normalModel site.input Globular.{u} first.physicalLine first.small =
    (view site host converts).obj A :=
  (congrArg (fun q : Roof site.input Globular.{u} (X := X) (Y := Y) => q.apex) first.upper_eq).trans firstReads

include nextReads in
private theorem nextEndpoint : normalModel site.input Globular.{u} next.physicalLine next.small =
    (view site host converts).obj B :=
  (congrArg (fun q : Roof site.input Globular.{u} (X := X) (Y := Z) => q.apex) next.upper_eq).trans nextReads

private abbrev firstEq := @firstEndpoint K P scope site host (@converts) X Y R first A firstReads
private abbrev nextEq := @nextEndpoint K P scope site host (@converts) X Y Z R along next B nextReads
private abbrev labelLeft := retag (firstEq site host converts first firstReads) (firstReadArrow site along first next)
private abbrev labelRight := retag (nextEq site host converts along next nextReads) (nextReadArrow site along first next)

/-- The mixed posts connector reads in the original lexical model and
    retains the two differently indexed target displays. -/
def chart :=
  @connectorChart K P scope site host (@converts) (W site along first next) A B
    (labelLeft site host converts along first next firstReads)
    (labelRight site host converts along first next nextReads)
    _ _ _ _ _ _ _ (change site along (R := R)) (connectorIso site along first next)
    (retagIso (firstEq site host converts first firstReads) (firstIso site first))
    (retagIso (nextEq site host converts along next nextReads) (nextIso site along next))
    (index site (R := R)) (connector_projection site along first next)
    (retag_reads (firstEq site host converts first firstReads) _ _ _ _ (connector_first site along first next))
    (retag_reads (nextEq site host converts along next nextReads) _ _ _ _ (connector_next site along first next))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusPostConnectorSelection
