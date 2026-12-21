import CubicalSignatureNativeCheckedTorusPreservingAlternateRoof
import CubicalSignatureNativeCheckedTorusFifthFull
import CubicalSignatureLocalizedSelectedRoofTransport
import CubicalSignatureLocalizedCocyclePresentation

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusPreservingAlternateFraction

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusRecordedArrows.Native (RecordedMarked recorded)
open SignatureNativeCheckedTorusRecordedGlobal (global mark_agrees)
open SignatureLocalizedSelectedRoofTransport (recorded_fraction)
open SignatureNativeCheckedTorusConnectorTriangles (RecordedRoof UpperReads)
open SignatureNativeCheckedTorusPreservingPath (selected_reads)
open SignatureNativeCheckedTorusPreservingAlternateLegs
  (firstValue nextValue graphValue geometric originalGraph left_reads right_reads graph_reads)
open SignatureNativeCheckedTorusPreservingAlternateRoof (alternate reads)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked category)
open SignatureNativePreservingPathFactorization (forget graph_forget graph_finish)
open SignatureNativeTorusRecordedModels (Globular)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection
open OperationalHypercovers (Cocycle)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.global
set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureNativeCheckedTorusRecordedArrows.models
  SignatureNativeSmallAttachmentModels.category
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev D := @diagram K P scope site host (@converts)
private abbrev applied := attachment site.input Globular.{u}
private abbrev view := @global K P scope site host (@converts)
private abbrev named (X : RecordedModel (D site host converts)) : Model (applied site) :=
  (view site host converts).obj X
private abbrev marked := @RecordedMarked K P scope site host (@converts)

private abbrev native := @recorded K P scope site host (@converts)

variable {X Y : (native site host converts).Obj}
  (R : Cocycle (D := native site host converts) (marked site host converts) X Y)

private abbrev rawLeft : Arrow (named site host converts R.apex) (named site host converts X) :=
  (view site host converts).map R.left
private abbrev rawRight : Arrow (named site host converts R.apex) (named site host converts Y) :=
  (view site host converts).map R.right

variable (keeps : (rawRight site host converts R).display.value.Preserves
  (named site host converts R.apex).family.kan (named site host converts Y).family.kan)

private theorem left_triangle :
    (graphValue site host converts (rawRight site host converts R) keeps).thenDo
        (firstValue site host converts (rawLeft site host converts R) (rawRight site host converts R) keeps) =
      rawLeft site host converts R :=
  ((category (applied site)).assoc (graphValue site host converts (rawRight site host converts R) keeps)
    (forget (applied site) (rawRight site host converts R) keeps) (rawLeft site host converts R)).symm.trans
    ((congrArg (fun f => f.thenDo (rawLeft site host converts R))
        (graph_forget (applied site) (rawRight site host converts R) keeps)).trans
      ((category (applied site)).id_then (rawLeft site host converts R)))

variable (target : Cocycle (D := native site host converts) (marked site host converts) X Y)
  (readback : @UpperReads K P scope site host (@converts) X Y
    (geometric site host converts (rawLeft site host converts R) (rawRight site host converts R) keeps
      ((mark_agrees site host converts R.left).mpr R.cover)) target)

/-- A selected pointwise path roof with its exact geometric
    readback represents the original recorded fraction. -/
abbrev equal :=
  @recorded_fraction (native site host converts) (category (applied site))
    (view site host converts) (@SignatureNativeCheckedTorusFifthFull.recordedLift K P scope site host (@converts))
    (@RecordedMarked K P scope site host (@converts)) X Y R target _
    readback.apex
    (firstValue site host converts (rawLeft site host converts R) (rawRight site host converts R) keeps)
    (nextValue site host converts (rawRight site host converts R) keeps)
    readback.left readback.right
    (graphValue site host converts (rawRight site host converts R) keeps)
    (left_triangle site host converts R keeps) (graph_finish (applied site) (rawRight site host converts R) keeps)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusPreservingAlternateFraction
