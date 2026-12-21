import CubicalSignatureNativeCheckedTorusPhysicalRead

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusPhysicalRead

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusRoofSetup (setup)
open SignatureNativeCheckedTorusRoofRetag (recover_name nativeLeg_display atRecovered)
open SignatureNativeCheckedTorusRoofMotion
  (Setup motion start firstLeg nextLeg firstMove nextMove first_start next_start final_recorded)
open SignatureNativeCheckedTorusPathReification (apex leftLeg rightLeg smallApex left_marked)
open SignatureNativeCheckedTorusPhysicalMotion (reified_path left_chart right_chart)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (Roof physical normalProject towardLeft towardRight)
open SignatureNativeSmallAttachmentPhysicalMotion (reified)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureNativeSmallAttachmentMovingNaturality (Motion Move endFunctor)
open SignatureNativeSmallAttachmentMovingRoofs (fixed roof)
open SignatureNativeSmallKanDisplay (decode)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeRelativeKanSmallness (Small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection
open PrincipalMatching (SortCategory)
open RoofLocalization (Functor)
open SignatureNativeCheckedTorusPhysicalReadData (attached D view prepared)

universe u v w x y

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] SignatureNativeCheckedTorusRoofSetup.setup

variable {X Y : RecordedModel (D site host converts)}
  (R : Roof site.input Globular.{u} (X := (view site host converts).obj X) (Y := (view site host converts).obj Y))
  (smallA : Small.{u} R.apex.total) (smallY : Small.{u} ((view site host converts).obj Y).total)

private theorem apex_eq {K : Context.{u}} {P : Prefix K}
    {arity : Shape P.paths} {cell : Context.{u}} {X Y : Model (attachment arity cell)}
    {R T : Roof arity cell (X := X) (Y := Y)} (same : R = T) : R.apex = T.apex :=
  congrArg (fun roof => roof.apex) same

private abbrev wholeRead :=
  (@read K P scope site host converts X Y R smallA smallY).property

private abbrev physicalEnd :=
  @apex_eq K P site.input Globular.{u} ((view site host converts).obj X) ((view site host converts).obj Y)
    _ _ (@wholeRead K P scope site host converts X Y R smallA smallY)

private def freezeTarget {T : SortCategory.{v,w}} {C : SortCategory.{x,y}} (view : Functor T C)
    {apex : C.Obj} {selected : T.Obj} (reads : apex = view.obj selected) :
    {chosen : T.Obj // apex = view.obj chosen} :=
  ⟨selected, reads⟩

attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.global

private abbrev selectedRead :=
  @final_recorded K P scope site host converts X Y (prepared site host converts R smallA smallY)

private def selectedPacket :=
  freezeTarget (view site host converts) (selectedRead site host converts R smallA smallY)

abbrev chosen := (selectedPacket site host converts R smallA smallY).val

/-- The upper physical roof uses precisely the recorded model selected
    by the simultaneous lexical lift. -/
abbrev upper_apex :=
  (@physicalEnd K P scope site host converts X Y R smallA smallY).trans
    (selectedPacket site host converts R smallA smallY).property

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusPhysicalRead
