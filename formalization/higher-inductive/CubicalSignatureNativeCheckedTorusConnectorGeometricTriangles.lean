import CubicalSignatureNativeCheckedTorusConnectorSetup
import CubicalSignatureLocalizedCocyclePresentation

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusConnectorTriangles

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (Marks Roof)
open SignatureNativeSmallAttachmentRoofConnectorModels (normalRoof fixed_left fixed_right)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion commonUpper)
open SignatureNativeSmallAttachmentConnectorCharts (firstLeg nextLeg)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusLoops (display familyArrow)
open SignatureNativePrefixUniverseModels (Arrow.thenMap)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow models)
open SignatureNativeCheckedTorusRecordedArrows.Native (RecordedMarked)
open SignatureNativeCheckedTorusRecordedGlobal (global mark_agrees)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusShapeKanBridge (recovered_display)
open SignatureNativeCheckedTorusRoofRetag (nativeLeg nativeLeg_family)
open SignatureNativeCheckedTorusConnectorSetup (leftArrow rightArrow)
open SignatureNativeCheckedTorusChartRetag (prefix_arrow_eq)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)
open GuardedCarrierReflection

universe u

noncomputable section

section Retag

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} {attached : Attachment arity}
  {W X Y : Model attached} {first next : Cocycle (D := category attached) (Marked attached) X Y}
  (same : first = next) (arrow : Arrow W first.apex)

private abbrev aligned : Arrow W next.apex :=
  MarkedComma.castArrow (A := category attached) rfl (congrArg Cocycle.apex same) arrow

private theorem retag_left : (aligned same arrow).thenDo next.left = arrow.thenDo first.left := by
  cases same
  rfl

private theorem retag_right : (aligned same arrow).thenDo next.right = arrow.thenDo first.right := by
  cases same
  rfl

private theorem display_comp_heq
    {A A' B B' Z : SignatureNativePrefixUniverseModels.Model arity}
    (source : A = A') (middle : B = B')
    {left : SignatureNativePrefixUniverseModels.Arrow A B} {left' : SignatureNativePrefixUniverseModels.Arrow A' B'}
    {right : SignatureNativePrefixUniverseModels.Arrow B Z} {right' : SignatureNativePrefixUniverseModels.Arrow B' Z}
    (first : HEq left left') (next : HEq right right') :
    HEq (left.thenMap right) (left'.thenMap right') := by
  cases source
  cases middle
  cases eq_of_heq first
  cases eq_of_heq next
  rfl

end Retag

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

private abbrev D := @diagram K P scope site host (@converts)
private abbrev shape := attachment site.input Globular.{u}
private abbrev render := @global K P scope site host (@converts)
private abbrev named (X : RecordedModel (D site host converts)) : Model (shape site) := (render site host converts).obj X
private abbrev native := (@installed K P scope site host (@converts)).models

attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram

/-- Read a roof in the actual selected recorded category with its
    original inherited mark on the left leg. -/
abbrev RecordedRoof (X Y : RecordedModel (D site host converts)) :=
  Cocycle (D := models (D site host converts)) (@RecordedMarked K P scope site host (@converts)) X Y

section Geometric

variable {X Y : RecordedModel (D site host converts)}

private abbrev ShapeRoof := Roof site.input Globular.{u} (X := named site host converts X) (Y := named site host converts Y)

/-- Both literal selected legs, after reading the upper apex in the
    original recorded chart. -/
structure UpperReads (geometric : ShapeRoof site host converts (X := X) (Y := Y))
    (recorded : RecordedRoof site host converts X Y) where
  apex : geometric.apex = named site host converts recorded.apex
  left : HEq geometric.left ((render site host converts).map recorded.left)
  right : HEq geometric.right ((render site host converts).map recorded.right)

private theorem left_heq {first next : ShapeRoof site host converts (X := X) (Y := Y)} (same : first = next) :
    HEq first.left next.left := by cases same; rfl

private theorem right_heq {first next : ShapeRoof site host converts (X := X) (Y := Y)} (same : first = next) :
    HEq first.right next.right := by cases same; rfl

private theorem retag_comp {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} {attached : Attachment arity}
    {W A A' Z : Model attached} (same : A = A') (first : Arrow W A) (next : Arrow A Z) (next' : Arrow A' Z)
    (reads : HEq next next') :
    (MarkedComma.castArrow (A := category attached) rfl same first : Arrow W A').thenDo next' = first.thenDo next := by
  cases same
  cases eq_of_heq reads
  rfl

variable {R T : ShapeRoof site host converts (X := X) (Y := Y)}
  (e : Cocycle.Refinement (@Marks K P site.input Globular.{u}) R T)
  (first : ReifiedMotion site.input Globular.{u} R) (next : ReifiedMotion site.input Globular.{u} T)
  (firstRoof nextRoof : RecordedRoof site host converts X Y)
  (firstReads : UpperReads site host converts first.upper firstRoof)
  (nextReads : UpperReads site host converts next.upper nextRoof)

private abbrev firstRaw := firstLeg site.input Globular.{u} e first next
private abbrev nextRaw := nextLeg site.input Globular.{u} e first next

abbrev firstArrow :=
  @leftArrow K P scope site host (@converts) (named site host converts X) (named site host converts Y)
    R T e first next firstRoof.apex firstReads.apex

abbrev nextArrow :=
  @rightArrow K P scope site host (@converts) (named site host converts X) (named site host converts Y)
    R T e first next nextRoof.apex nextReads.apex

private abbrev firstEndpoint :=
  (congrArg (fun roof : ShapeRoof site host converts (X := X) (Y := Y) => roof.apex) first.upper_eq).trans firstReads.apex

private abbrev nextEndpoint :=
  (congrArg (fun roof : ShapeRoof site host converts (X := X) (Y := Y) => roof.apex) next.upper_eq).trans nextReads.apex

theorem fixedLeft :
    (firstArrow site host converts e first next firstRoof firstReads).thenDo ((render site host converts).map firstRoof.left) =
      (nextArrow site host converts e first next nextRoof nextReads).thenDo ((render site host converts).map nextRoof.left) :=
  (retag_comp (firstEndpoint site host converts first firstRoof firstReads) (firstRaw site host converts e first next) _ _
    ((left_heq site host converts first.upper_eq).trans firstReads.left)).trans
      ((fixed_left site.input Globular.{u} R T e first.physicalLine next.physicalLine
        first.physicalStarts next.physicalStarts first.small next.small).trans
          (retag_comp (nextEndpoint site host converts next nextRoof nextReads) (nextRaw site host converts e first next) _ _
            ((left_heq site host converts next.upper_eq).trans nextReads.left)).symm)

theorem fixedRight :
    (firstArrow site host converts e first next firstRoof firstReads).thenDo ((render site host converts).map firstRoof.right) =
      (nextArrow site host converts e first next nextRoof nextReads).thenDo ((render site host converts).map nextRoof.right) :=
  (retag_comp (firstEndpoint site host converts first firstRoof firstReads) (firstRaw site host converts e first next) _ _
    ((right_heq site host converts first.upper_eq).trans firstReads.right)).trans
      ((fixed_right site.input Globular.{u} R T e first.physicalLine next.physicalLine
        first.physicalStarts next.physicalStarts first.small next.small).trans
          (retag_comp (nextEndpoint site host converts next nextRoof nextReads) (nextRaw site host converts e first next) _ _
            ((right_heq site host converts next.upper_eq).trans nextReads.right)).symm)

end Geometric
end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusConnectorTriangles
