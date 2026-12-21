import CubicalSignatureNativeCheckedTorusPreservingRoofComparison
import CubicalSignatureNativeCheckedTorusMarkedRefinementFraction

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusPreservingRoofFraction

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow models)
open SignatureNativeCheckedTorusRecordedArrows.Native (recorded RecordedMarked)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusConnectorTriangles (RecordedRoof UpperReads earlier_comp)
open SignatureNativeCheckedTorusPreservingRoofComparison (first next first_fixed next_fixed connector)
open SignatureNativeCheckedTorusMarkedRefinementFraction (fraction_eq)
open SignatureNativePreservingRoofTriangles (alternate source)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureNativeSmallAttachmentRoofConnector (Roof)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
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
private abbrev view := @global K P scope site host (@converts)
private abbrev named (R : RecordedModel (D site host converts)) : Model (attachment site.input Globular.{u}) :=
  (view site host converts).obj R
private abbrev marked := @RecordedMarked K P scope site host (@converts)
private abbrev prefixMarked := @SignatureNativeMixedPrefixes.Prefix.Marked K (installed site host converts)

private theorem mark_reads {X Y : (@recorded K P scope site host (@converts)).Obj}
    (arrow : (@recorded K P scope site host (@converts)).Hom X Y) :
    (marked site host converts) arrow ↔ (prefixMarked site host converts) arrow.old :=
  Iff.rfl

variable {X Y : RecordedModel (D site host converts)}
  {R : Roof site.input Globular.{u} (X := named site host converts X) (Y := named site host converts Y)}
  (motion : ReifiedMotion site.input Globular.{u} R)
  (leftKeeps : R.left.display.value.Preserves R.apex.family.kan (named site host converts X).family.kan)
  (rightKeeps : R.right.display.value.Preserves R.apex.family.kan (named site host converts Y).family.kan)
  (oldRoof newRoof : RecordedRoof site host converts X Y)
  (oldReads : @UpperReads K P scope site host (@converts) X Y motion.upper oldRoof)
  (newReads : @UpperReads K P scope site host (@converts) X Y (alternate site.input Globular.{u} R rightKeeps) newRoof)

private def oldLeft : RecordedArrow (D site host converts) oldRoof.apex X := oldRoof.left
private def newLeft : RecordedArrow (D site host converts) newRoof.apex X := newRoof.left
private def oldRight : RecordedArrow (D site host converts) oldRoof.apex Y := oldRoof.right
private def newRight : RecordedArrow (D site host converts) newRoof.apex Y := newRoof.right

private abbrev literalOld :=
  @Cocycle.mk (models (D site host converts)) (@RecordedMarked K P scope site host (@converts)) X Y oldRoof.apex
    (oldLeft site host converts oldRoof) (oldRight site host converts oldRoof) oldRoof.cover

private abbrev literalNew :=
  @Cocycle.mk (models (D site host converts)) (@RecordedMarked K P scope site host (@converts)) X Y newRoof.apex
    (newLeft site host converts newRoof) (newRight site host converts newRoof) newRoof.cover

section Triangles

set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPreservingRoofComparison.first
  SignatureNativeCheckedTorusPreservingRoofComparison.next
  SignatureNativeCheckedTorusPreservingRoofComparison.first_fixed
  SignatureNativeCheckedTorusPreservingRoofComparison.next_fixed

private abbrev leftTriangle :=
  @earlier_comp K P scope site host (@converts)
    (source site.input Globular.{u} R motion leftKeeps rightKeeps) oldRoof.apex newRoof.apex X
    (first site host converts motion leftKeeps rightKeeps oldRoof oldReads)
    (next site host converts motion leftKeeps rightKeeps newRoof newReads)
    (oldLeft site host converts oldRoof) (newLeft site host converts newRoof)
    (first_fixed site host converts motion leftKeeps rightKeeps oldRoof newRoof oldReads newReads)

private abbrev rightTriangle :=
  @earlier_comp K P scope site host (@converts)
    (source site.input Globular.{u} R motion leftKeeps rightKeeps) oldRoof.apex newRoof.apex Y
    (first site host converts motion leftKeeps rightKeeps oldRoof oldReads)
    (next site host converts motion leftKeeps rightKeeps newRoof newReads)
    (oldRight site host converts oldRoof) (newRight site host converts newRoof)
    (next_fixed site host converts motion leftKeeps rightKeeps oldRoof newRoof oldReads newReads)

end Triangles

set_option allowUnsafeReducibility true in
attribute [local irreducible] leftTriangle rightTriangle
  SignatureNativeCheckedTorusPreservingRoofComparison.connector

/-- The stock normalization and the chosen pointwise normalization
    define the same ordinary fraction in the original recorded category. -/
abbrev equal :=
  @fraction_eq (installed site host converts).models (D site host converts) (prefixMarked site host converts)
    (@RecordedMarked K P scope site host (@converts)) (fun {_ _} _ => Iff.rfl) X Y
    (literalOld site host converts oldRoof) (literalNew site host converts newRoof)
    (fun {_ _ _ _ _} a b => (installed site host converts).composeMarked a b)
    _ _ _
    (@connector K P scope site host (@converts) X Y R motion leftKeeps rightKeeps oldRoof newRoof oldReads newReads)
    (@leftTriangle K P scope site host (@converts) X Y R motion leftKeeps rightKeeps oldRoof newRoof oldReads newReads)
    (@rightTriangle K P scope site host (@converts) X Y R motion leftKeeps rightKeeps oldRoof newRoof oldReads newReads)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusPreservingRoofFraction
