import CubicalSignatureNativeCheckedTorusConnectorSetup

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusConnectorLift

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
open SignatureNativeSmallAttachmentRoofConnectorModels (normalModel left_preserves right_preserves left_marked)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion commonUpper)
open SignatureNativeSmallAttachmentConnectorCharts (firstLeg nextLeg)
open SignatureNativeCheckedTorusFifthStrict (Diagram)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram checked)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow PreservesHorns)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusRoofRetag (original nativeLeg nativeLeg_reads nativeLeg_marked nativeLeg_horns)
open SignatureNativeCheckedTorusConnectorSetup (chart leftArrow rightArrow)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open GuardedCarrierReflection

universe u v w

noncomputable section

/-- A selected common connector with the same two earlier arrows
    and with its original left mark. -/
structure ReselectedConnector {C : SortCategory.{v,w}} (D : Diagram.{u,v,w} C)
    (marks : ∀ {X Y}, C.Hom X Y → Prop) {W : C.Obj} {A B : RecordedModel D}
    (first : C.Hom W A.old) (next : C.Hom W B.old) where
  model : RecordedModel D
  oldReads : model.old = W
  toFirst : RecordedArrow D model A
  toNext : RecordedArrow D model B
  firstOld : HEq toFirst.old first
  nextOld : HEq toNext.old next
  leftMarked : marks toFirst.old

section Retag

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} {attached : Attachment arity}
  {W Y Z : Model attached} (same : Y = Z) (arrow : Arrow W Y)

private theorem retag_preserves (preserves : arrow.display.value.Preserves W.family.kan Y.family.kan) :
    (MarkedComma.castArrow (A := category attached) rfl same arrow : Arrow W Z).display.value.Preserves
      W.family.kan Z.family.kan := by
  cases same
  intro d box allowed
  exact preserves box allowed

private theorem retag_marked (marked : Marked attached arrow) :
    Marked attached (MarkedComma.castArrow (A := category attached) rfl same arrow : Arrow W Z) := by
  cases same
  exact marked

end Retag

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private abbrev D := @diagram K P scope site host (@converts)
private abbrev shape := attachment site.input Globular.{u}
private abbrev named (X : RecordedModel (D site host converts)) := (@global K P scope site host (@converts)).obj X
private abbrev native := (@installed K P scope site host (@converts)).models

private theorem readHorns {A B : (native site host converts).Obj}
    (arrow : (native site host converts).Hom A B)
    (preserves : PreservesHorns (checked site host converts A) (checked site host converts B)
      ((D site host converts).base (X := A) (Y := B) arrow)
      ((D site host converts).family (X := A) (Y := B) arrow).value) :
    PreservesHorns ((D site host converts).object A) ((D site host converts).object B)
      ((D site host converts).base (X := A) (Y := B) arrow)
      ((D site host converts).family (X := A) (Y := B) arrow).value :=
  preserves

attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram

variable {X Y : Model (shape site)} {R T : Roof site.input Globular.{u} (X := X) (Y := Y)}
  (e : Cocycle.Refinement (@Marks K P site.input Globular.{u}) R T)
  (first : ReifiedMotion site.input Globular.{u} R) (next : ReifiedMotion site.input Globular.{u} T)
  {A B : RecordedModel (D site host converts)}
  (firstReads : first.upper.apex = named site host converts A)
  (nextReads : next.upper.apex = named site host converts B)

private abbrev common := (commonUpper site.input Globular.{u} e first next).apex
private abbrev old := recovered site host converts (common site e first next)
private abbrev step := refine site.input Globular.{u} R T e

private abbrev firstEndpoint :
    normalModel site.input Globular.{u} first.physicalLine first.small = named site host converts A :=
  (congrArg (fun roof : Roof site.input Globular.{u} (X := X) (Y := Y) => roof.apex) first.upper_eq).trans firstReads

private abbrev nextEndpoint :
    normalModel site.input Globular.{u} next.physicalLine next.small = named site host converts B :=
  (congrArg (fun roof : Roof site.input Globular.{u} (X := X) (Y := Y) => roof.apex) next.upper_eq).trans nextReads

abbrev firstNative : (native site host converts).Hom (old site host converts e first next) A.old :=
  @nativeLeg K P scope site host (@converts) (common site e first next) A
    (leftArrow site host converts e first next firstReads)

abbrev nextNative : (native site host converts).Hom (old site host converts e first next) B.old :=
  @nativeLeg K P scope site host (@converts) (common site e first next) B
    (rightArrow site host converts e first next nextReads)

private theorem firstKeeps :
    (leftArrow site host converts e first next firstReads).display.value.Preserves
      (common site e first next).family.kan (named site host converts A).family.kan :=
  retag_preserves (firstEndpoint site host converts first firstReads) (firstLeg site.input Globular.{u} e first next)
    (left_preserves site.input Globular.{u} R T e first.physicalLine next.physicalLine
      first.physicalStarts next.physicalStarts first.small next.small)

private theorem nextKeeps :
    (rightArrow site host converts e first next nextReads).display.value.Preserves
      (common site e first next).family.kan (named site host converts B).family.kan :=
  retag_preserves (nextEndpoint site host converts next nextReads) (nextLeg site.input Globular.{u} e first next)
    (right_preserves site.input Globular.{u} R T e first.physicalLine next.physicalLine
      first.physicalStarts next.physicalStarts first.small next.small)

private abbrev names := @original K P scope site host (@converts) (common site e first next)

private abbrev rawChart :=
  @chart K P scope site host (@converts) X Y R T e first next A B firstReads nextReads

private theorem firstRead :
    (names site host converts e first next).map.value.thenMap
      ((D site host converts).family (firstNative site host converts e first next firstReads)).value =
    (tensor (Map.identityMap Globular.{u}) ((D site host converts).base
      (firstNative site host converts e first next firstReads))).thenMap A.geometry.map.value :=
  @nativeLeg_reads K P scope site host (@converts) (common site e first next) A
    (leftArrow site host converts e first next firstReads)

private theorem nextRead :
    (names site host converts e first next).map.value.thenMap
      ((D site host converts).family (nextNative site host converts e first next nextReads)).value =
    (tensor (Map.identityMap Globular.{u}) ((D site host converts).base
      (nextNative site host converts e first next nextReads))).thenMap B.geometry.map.value :=
  @nativeLeg_reads K P scope site host (@converts) (common site e first next) B
    (rightArrow site host converts e first next nextReads)

private theorem firstHorns :
    PreservesHorns ((D site host converts).object (old site host converts e first next)) ((D site host converts).object A.old)
      ((D site host converts).base (firstNative site host converts e first next firstReads))
      ((D site host converts).family (firstNative site host converts e first next firstReads)).value :=
  readHorns site host converts (firstNative site host converts e first next firstReads)
    (@nativeLeg_horns K P scope site host (@converts) (common site e first next) A
      (leftArrow site host converts e first next firstReads) (firstKeeps site host converts e first next firstReads))

private theorem nextHorns :
    PreservesHorns ((D site host converts).object (old site host converts e first next)) ((D site host converts).object B.old)
      ((D site host converts).base (nextNative site host converts e first next nextReads))
      ((D site host converts).family (nextNative site host converts e first next nextReads)).value :=
  readHorns site host converts (nextNative site host converts e first next nextReads)
    (@nativeLeg_horns K P scope site host (@converts) (common site e first next) B
      (rightArrow site host converts e first next nextReads) (nextKeeps site host converts e first next nextReads))

/-- The common geometric connector carries an actual selected fifth
    name over the matching space with both original endpoint values. -/
abbrev selected : RecordedModel (D site host converts) :=
  SignatureNativeCheckedTorusConnectorReselection.selected (D site host converts)
    (firstNative site host converts e first next firstReads) (nextNative site host converts e first next nextReads)
    (step site e) (rawChart site host converts e first next firstReads nextReads)
    (names site host converts e first next) (firstRead site host converts e first next firstReads)
    (nextRead site host converts e first next nextReads) (firstHorns site host converts e first next firstReads)
    (nextHorns site host converts e first next nextReads) (normalKan site.input Globular.{u} T)

abbrev toFirst : RecordedArrow (D site host converts) (selected site host converts e first next firstReads nextReads) A :=
  SignatureNativeCheckedTorusConnectorReselection.toFirst (D site host converts)
    (firstNative site host converts e first next firstReads) (nextNative site host converts e first next nextReads)
    (step site e) (rawChart site host converts e first next firstReads nextReads)
    (names site host converts e first next) (firstRead site host converts e first next firstReads)
    (nextRead site host converts e first next nextReads) (firstHorns site host converts e first next firstReads)
    (nextHorns site host converts e first next nextReads) (normalKan site.input Globular.{u} T)

abbrev toNext : RecordedArrow (D site host converts) (selected site host converts e first next firstReads nextReads) B :=
  SignatureNativeCheckedTorusConnectorReselection.toNext (D site host converts)
    (firstNative site host converts e first next firstReads) (nextNative site host converts e first next nextReads)
    (step site e) (rawChart site host converts e first next firstReads nextReads)
    (names site host converts e first next) (firstRead site host converts e first next firstReads)
    (nextRead site host converts e first next nextReads) (firstHorns site host converts e first next firstReads)
    (nextHorns site host converts e first next nextReads) (normalKan site.input Globular.{u} T)

theorem toFirst_marked :
    (installed site host converts).Marked (toFirst site host converts e first next firstReads nextReads).old :=
  @nativeLeg_marked K P scope site host (@converts) (common site e first next) A
    (leftArrow site host converts e first next firstReads)
    (retag_marked (firstEndpoint site host converts first firstReads) (firstLeg site.input Globular.{u} e first next)
      (left_marked site.input Globular.{u} R T e first.physicalLine next.physicalLine
        first.physicalStarts next.physicalStarts first.small next.small))

/-- Gather the actual reselected apex and its two native legs, to
    reuse their exact earlier reads without expanding the chosen fills. -/
def readConnector :
    ReselectedConnector (D site host converts) (@SignatureNativeMixedPrefixes.Prefix.Marked K (installed site host converts))
      (firstNative site host converts e first next firstReads) (nextNative site host converts e first next nextReads) :=
  ⟨selected site host converts e first next firstReads nextReads, rfl, toFirst site host converts e first next firstReads nextReads,
    toNext site host converts e first next firstReads nextReads, HEq.rfl, HEq.rfl,
    toFirst_marked site host converts e first next firstReads nextReads⟩

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusConnectorLift
