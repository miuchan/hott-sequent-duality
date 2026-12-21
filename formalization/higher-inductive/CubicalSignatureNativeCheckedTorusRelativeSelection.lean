import CubicalSignatureNativeCheckedTorusRelativeRoofs

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRelativeSelection

open PrincipalMatching (SortCategory)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusPhysicalFullAssembly (GeometricRoof)
open SignatureNativeCheckedTorusStationaryCommonRoof (motion upper_apex upper_reads)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureNativeSmallAttachmentRoofConnector (Roof)
open SignatureNativeTorusRecordedModels (Globular)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)

universe u w x

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}}
  (site : Site P.paths scope) (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private abbrev D := @diagram K P scope site host (@converts)
private abbrev view := @global K P scope site host (@converts)
private abbrev ambient {X Y : RecordedModel (D site host converts)} :=
  SignatureNativeCheckedTorusRoofGraphFunctor.roofCategory site
    ((view site host converts).obj X) ((view site host converts).obj Y)

variable (small : ∀ M : P.models.Obj, Small.{u} (site.input.space M))
  {X Y : RecordedModel (D site host converts)}
  {J : SortCategory.{w,x}}
  (original : Functor J (ambient site host converts (X := X) (Y := Y)))
  (boundary : J.Obj → Prop) [decides : DecidablePred boundary]

private abbrev canonical (i : J.Obj) :
    @ReifiedMotion K P site.input Globular.{u} ((view site host converts).obj X) ((view site host converts).obj Y)
      (original.obj i) :=
  @motion K P scope site host (@converts) small X Y (original.obj i)

abbrev upper (i : J.Obj) : (ambient site host converts (X := X) (Y := Y)).Obj :=
  @SignatureNativeCheckedTorusRelativeRoofs.upper K P scope site ((view site host converts).obj X)
    ((view site host converts).obj Y) small J original (@canonical K P scope site host (@converts) small X Y J original)
    boundary decides i

abbrev Label (roof : (ambient site host converts (X := X) (Y := Y)).Obj) :=
  {selected : RecordedModel (D site host converts) // roof.apex = (view site host converts).obj selected}

/-- The relative stationary comparison reads the already prescribed
    label on the boundary and the actual checker-selected label inside. -/
def selectedUpperLabel (prescribed : ∀ i, boundary i → @Label K P scope site host (@converts) X Y (original.obj i)) (i : J.Obj) :
    @Label K P scope site host (@converts) X Y (@upper K P scope site host (@converts)
      small X Y J original boundary decides i) := by
  by_cases hitBoundary : boundary i
  · have same := @SignatureNativeCheckedTorusRelativeRoofs.upper_boundary K P scope site
      ((view site host converts).obj X) ((view site host converts).obj Y) small J original
      (@canonical K P scope site host (@converts) small X Y J original) boundary decides i hitBoundary
    exact ⟨(prescribed i hitBoundary).val, (congrArg (fun roof : (ambient site host converts (X := X) (Y := Y)).Obj =>
      roof.apex) same).trans (prescribed i hitBoundary).property⟩
  · have same := @SignatureNativeCheckedTorusRelativeRoofs.upper_interior K P scope site
      ((view site host converts).obj X) ((view site host converts).obj Y) small J original
      (@canonical K P scope site host (@converts) small X Y J original) boundary decides i hitBoundary
    exact ⟨@upper_apex K P scope site host (@converts) small X Y (original.obj i),
      (congrArg (fun roof : (ambient site host converts (X := X) (Y := Y)).Obj =>
        roof.apex) same).trans (@upper_reads K P scope site host (@converts) small X Y (original.obj i))⟩

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRelativeSelection
