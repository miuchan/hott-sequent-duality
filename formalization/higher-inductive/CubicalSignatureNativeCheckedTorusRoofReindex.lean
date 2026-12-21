import CubicalSignatureNativeCheckedTorusFifthRoofCriterion

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofReindex

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusFifthStrict (Diagram)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (models presentFunctor retain introduce_retain)
open SignatureNativeCheckedTorusRecordedArrows.Native (recorded fifth presentation)
open SignatureNativeCheckedTorusRecordedGlobal (global fifthGlobal)
open SignatureNativeCheckedTorusFifthRoofCriterion (RoofReplacement)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Attachment category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentMovingRoofs (StationaryReplacement)
open SignatureNativePrefixExpressions (Shape)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u v w

noncomputable section

private def read {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} {a : Attachment arity}
    {C : SortCategory.{v,w}} (D : Diagram.{u,v,w} C)
    (named : Functor (models D) (category a)) (replace : StationaryReplacement named) :
    StationaryReplacement ((presentFunctor D).comp named) := fun original =>
  let result := replace original
  ⟨result.moving, result.left, result.right, result.cover, result.graph, retain D result.apex,
    result.reads.trans (congrArg named.obj (introduce_retain D result.apex).symm)⟩

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option maxHeartbeats 1000000
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed

private abbrev D := @diagram K P scope site host converts

private abbrev recordedToGeometry := @global K P scope site host converts

private abbrev prepared (replacement : StationaryReplacement (recordedToGeometry site host converts)) :=
  @read K P site.input (attachment site.input Globular.{u}) (installed site host converts).models
    (D site host converts) (recordedToGeometry site host converts) replacement

private theorem view_eq :
    ((presentFunctor (D site host converts)).comp (recordedToGeometry site host converts)) =
      @fifthGlobal K P scope site host converts := rfl

private theorem replacement_type :
    StationaryReplacement ((presentFunctor (D site host converts)).comp (recordedToGeometry site host converts)) =
      RoofReplacement site host converts :=
  congrArg (@StationaryReplacement K P site.input (attachment site.input Globular.{u}) (fifth site host converts))
    (view_eq site host converts)

/-- Lift a stationary replacement for recorded roofs back to the
    original strict models, retaining its chosen name and both legs. -/
def replace_native (recordedReplacement : StationaryReplacement (recordedToGeometry site host converts)) :
    RoofReplacement site host converts :=
  @cast (StationaryReplacement ((presentFunctor (D site host converts)).comp (recordedToGeometry site host converts)))
    (RoofReplacement site host converts) (replacement_type site host converts)
    (@prepared K P scope site host converts (@recordedReplacement))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofReindex
