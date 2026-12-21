import CubicalSignatureNativeCheckedTorusFifthRoofCriterion
import CubicalSignatureNativeCheckedTorusSelectedPath
import CubicalSignatureNativeSmallAttachmentSelectedPath

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusWithHornsPath

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict (Diagram)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (WithHorns RecordedModel presentFunctor retain introduce introduce_retain)
open SignatureNativeCheckedTorusRecordedArrows.Native (fifth)
open SignatureNativeCheckedTorusRecordedGlobal (global fifthGlobal fifth_mark_agrees)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Attachment Marked category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentPointwisePath (model)
open SignatureNativeSmallAttachmentHomotopy (FixesAttachment)
open SignatureLocalizedRoofRefinements (StrictLift)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection
open RoofLocalization (Functor)

universe u v w

noncomputable section

section Readback

variable {K : Context.{u}} {P : Prefix K} {arity : SignatureNativePrefixExpressions.Shape P.paths}
  {attached : Attachment arity} {C : SortCategory.{v,w}} (D : Diagram.{u,v,w} C)
  (render : Functor (SignatureNativeCheckedTorusRecordedArrows.models D) (category attached))
  (path : RecordedModel D → RecordedModel D)

private def chosenPath (X : (WithHorns D).Obj) : (WithHorns D).Obj :=
  retain D (path (introduce D X))

private theorem chosenPath_reads
    (reads : ∀ X, render.obj (path X) = model attached (render.obj X)) (X : (WithHorns D).Obj) :
    ((presentFunctor D).comp render).obj (chosenPath D path X) =
      model attached (((presentFunctor D).comp render).obj X) :=
  (congrArg render.obj (introduce_retain D (path (introduce D X)))).trans (reads (introduce D X))

end Readback

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev checkedAttachment := attachment site.input Globular.{u}
private abbrev native := fifth site host converts
private abbrev view := @fifthGlobal K P scope site host (@converts)
private abbrev D := @diagram K P scope site host (@converts)
private abbrev weak := @SignatureNativeCheckedTorusRecordedArrows.Native.Marked K P scope site host (@converts)

private abbrev selectedLift :=
  @SignatureNativeCheckedTorusFifthRoofCriterion.selectedLift K P scope site host (@converts)

private theorem mark_agrees {X Y : (native site host converts).Obj} (f : (native site host converts).Hom X Y) :
    Marked (checkedAttachment site) ((view site host converts).map f) ↔ weak site host converts f :=
  @fifth_mark_agrees K P scope site host (@converts) X Y f

private abbrev namedPath :=
  @SignatureNativeCheckedTorusSelectedPath.selected K P scope site host (@converts)

variable (X : (native site host converts).Obj)

/-- The actual pointwise path model of the original five declarations.
    Its earlier model and fifth term are recovered by the checked charts. -/
abbrev pathModel : (native site host converts).Obj :=
  chosenPath (D site host converts) (namedPath site host converts) X

theorem pathModel_reads :
    (view site host converts).obj (pathModel site host converts X) =
      model (checkedAttachment site) ((view site host converts).obj X) :=
  chosenPath_reads (D site host converts) (@global K P scope site host (@converts)) (namedPath site host converts)
    (@SignatureNativeCheckedTorusSelectedPath.selected_reads K P scope site host (@converts)) X

set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.fifthGlobal

open SignatureNativeSmallAttachmentSelectedPath (cap endpoint split_cap endpoint_marked endpoints_equal)

abbrev constantArrow : (native site host converts).Hom X (pathModel site host converts X) :=
  @cap K P site.input (checkedAttachment site) (native site host converts) (view site host converts) (selectedLift site host converts)
    X (pathModel site host converts X) (pathModel_reads site host converts X)

abbrev close (side : Bool) : (native site host converts).Hom (pathModel site host converts X) X :=
  @endpoint K P site.input (checkedAttachment site) (native site host converts) (view site host converts) (selectedLift site host converts)
    X (pathModel site host converts X) (pathModel_reads site host converts X) side

abbrev close_cap (side : Bool) :=
  @split_cap K P site.input (checkedAttachment site) (native site host converts) (view site host converts) (selectedLift site host converts)
    X (pathModel site host converts X) (pathModel_reads site host converts X) side

abbrev close_marked (side : Bool) :=
  @endpoint_marked K P site.input (checkedAttachment site) (native site host converts) (view site host converts) (selectedLift site host converts)
    (weak site host converts) (@mark_agrees K P scope site host (@converts)) X (pathModel site host converts X)
    (pathModel_reads site host converts X) side

/-- Both marked evaluations agree in the original native fifth
    localization through their common strict constant section. -/
abbrev close_localized :=
  @endpoints_equal K P site.input (checkedAttachment site) (native site host converts) (view site host converts) (selectedLift site host converts)
    (weak site host converts) (@mark_agrees K P scope site host (@converts)) X (pathModel site host converts X)
    (pathModel_reads site host converts X)

/-- A relative map homotopy stationary on the whole fifth name
    gives equality of the two inherited native localized arrows. -/
abbrev equal_of_relative :=
  @SignatureNativeSmallAttachmentSelectedPath.equal_of_relative K P site.input (checkedAttachment site) (native site host converts)
    (view site host converts) (selectedLift site host converts) (weak site host converts) (@mark_agrees K P scope site host (@converts))
    X (pathModel site host converts X) (pathModel_reads site host converts X)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusWithHornsPath
