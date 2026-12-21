import CubicalSignatureNativeCheckedTorusConnectorLift
import CubicalSignatureNativeCheckedTorusConnectorEarlier
import CubicalSignatureNativeCheckedTorusConnectorGeometricTriangles
import CubicalSignatureNativeCheckedTorusRetainedRefinement
import CubicalSignatureNativeCheckedTorusMarkedRefinementFraction

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRecordedRefinement

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentRoofConnector (Marks Roof)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureNativeCheckedTorusFifthStrict (Diagram)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow models)
open SignatureNativeCheckedTorusRecordedArrows.Native (RecordedMarked)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusConnectorLift (ReselectedConnector readConnector)
open SignatureNativeCheckedTorusConnectorTriangles (RecordedRoof UpperReads firstArrow nextArrow fixedLeft fixedRight earlier_comp)
open SignatureNativeCheckedTorusRetainedRefinement (recordedMarks)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open GuardedCarrierReflection

universe u v w

noncomputable section

section Common

variable {C : PrincipalMatching.SortCategory.{v,w}} (D : Diagram.{u,v,w} C)
  (marks : ∀ {A B}, C.Hom A B → Prop)
  {X Y : RecordedModel D}
  (first next : Cocycle (D := models D) (recordedMarks D marks) X Y)

/-- The same marked selected roof strictly refines both upper roofs. -/
structure Common where
  roof : Cocycle (D := models D) (recordedMarks D marks) X Y
  toFirst : Cocycle.Refinement (recordedMarks D marks) roof first
  toNext : Cocycle.Refinement (recordedMarks D marks) roof next

/-- Reading the two refinements identifies the original recorded
    fractions. -/
theorem Common.fraction_eq (common : Common D marks first next) :
    Localization.fraction (recordedMarks D marks) first =
      Localization.fraction (recordedMarks D marks) next :=
  (Localization.fraction_refines _ common.toFirst).symm.trans (Localization.fraction_refines _ common.toNext)

/-- A marked selected connector gives a common refinement when its two
    strict triangles commute in the original prefix. -/
def commonFrom
    (compose : ∀ {A B Z} {a : C.Hom A B} {b : C.Hom B Z}, marks a → marks b → marks (C.thenDo a b))
    {W : C.Obj} {f : C.Hom W first.apex.old} {g : C.Hom W next.apex.old}
    (connector : ReselectedConnector D marks (A := first.apex) (B := next.apex) f g)
    (left : C.thenDo f first.left.old = C.thenDo g next.left.old)
    (right : C.thenDo f first.right.old = C.thenDo g next.right.old) :
    Common D marks first next := by
  rcases connector with ⟨model, oldReads, toFirst, toNext, firstOld, nextOld, marked⟩
  subst W
  cases eq_of_heq firstOld
  cases eq_of_heq nextOld
  let roof : Cocycle (D := models D) (recordedMarks D marks) X Y :=
    ⟨model, toFirst.thenMap first.left, toFirst.thenMap first.right, compose marked first.cover⟩
  exact ⟨roof, ⟨toFirst, rfl, rfl⟩, ⟨toNext, RecordedArrow.ext left.symm, RecordedArrow.ext right.symm⟩⟩

end Common

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private abbrev D := @diagram K P scope site host (@converts)
private abbrev render := @global K P scope site host (@converts)
private abbrev named (X : RecordedModel (D site host converts)) : Model (attachment site.input Globular.{u}) :=
  (render site host converts).obj X
private abbrev oldPrefix : Prefix K := @installed K P scope site host (@converts)
private abbrev marks : ∀ {A B : (oldPrefix site host converts).models.Obj},
    (oldPrefix site host converts).models.Hom A B → Prop :=
  @SignatureNativeMixedPrefixes.Prefix.Marked K (oldPrefix site host converts)

set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
attribute [local irreducible] SignatureNativeCheckedTorusConnectorLift.readConnector

variable {X Y : RecordedModel (D site host converts)}
  {R T : Roof site.input Globular.{u} (X := named site host converts X) (Y := named site host converts Y)}
  (e : Cocycle.Refinement (@Marks K P site.input Globular.{u}) R T)
  (first : ReifiedMotion site.input Globular.{u} R) (next : ReifiedMotion site.input Globular.{u} T)
  (firstRoof nextRoof : RecordedRoof site host converts X Y)
  (firstReads : UpperReads site host converts first.upper firstRoof)
  (nextReads : UpperReads site host converts next.upper nextRoof)

private abbrev firstTarget : RecordedModel (D site host converts) := firstRoof.apex
private abbrev nextTarget : RecordedModel (D site host converts) := nextRoof.apex

private abbrev selectedConnector :=
  @readConnector K P scope site host (@converts)
    (named site host converts X) (named site host converts Y) R T e first next
    (firstTarget site host converts firstRoof) (nextTarget site host converts nextRoof)
    firstReads.apex nextReads.apex

private abbrev earlierLeft :=
  @earlier_comp K P scope site host (@converts) _ firstRoof.apex nextRoof.apex X
    (firstArrow site host converts e first next firstRoof firstReads)
    (nextArrow site host converts e first next nextRoof nextReads) firstRoof.left nextRoof.left
    (fixedLeft site host converts e first next firstRoof nextRoof firstReads nextReads)

private abbrev earlierRight :=
  @earlier_comp K P scope site host (@converts) _ firstRoof.apex nextRoof.apex Y
    (firstArrow site host converts e first next firstRoof firstReads)
    (nextArrow site host converts e first next nextRoof nextReads) firstRoof.right nextRoof.right
    (fixedRight site host converts e first next firstRoof nextRoof firstReads nextReads)

/-- Reselect the connector and retain both triangles in the original
    recorded roofs, with their inherited prefix mark. -/
abbrev commonRefinement :=
  @commonFrom (oldPrefix site host converts).models (D site host converts) (marks site host converts) X Y
    firstRoof nextRoof (fun {_ _ _ _ _} a b => (oldPrefix site host converts).composeMarked a b)
    _ _ _
    (@selectedConnector K P scope site host converts X Y R T e first next firstRoof nextRoof firstReads nextReads)
    (@earlierLeft K P scope site host converts X Y R T e first next firstRoof nextRoof firstReads nextReads)
    (@earlierRight K P scope site host converts X Y R T e first next firstRoof nextRoof firstReads nextReads)

/-- An exact geometric refinement identifies the selected fractions
    in the original recorded marking. -/
abbrev fraction_eq :=
  @SignatureNativeCheckedTorusMarkedRefinementFraction.fraction_eq
    (oldPrefix site host converts).models (D site host converts) (marks site host converts)
    (@RecordedMarked K P scope site host converts) (fun {_ _} _ => Iff.rfl) X Y
    firstRoof nextRoof (fun {_ _ _ _ _} a b => (oldPrefix site host converts).composeMarked a b)
    _ _ _
    (@selectedConnector K P scope site host converts X Y R T e first next firstRoof nextRoof firstReads nextReads)
    (@earlierLeft K P scope site host converts X Y R T e first next firstRoof nextRoof firstReads nextReads)
    (@earlierRight K P scope site host converts X Y R T e first next firstRoof nextRoof firstReads nextReads)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRecordedRefinement
