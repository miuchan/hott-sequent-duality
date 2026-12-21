import CubicalSignatureNativeCheckedTorusRecordedPreserves
import CubicalSignatureNativeCheckedTorusGraphFractionReadback
import CubicalSignatureNativeFullGuardedJSmallness

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRecordedFactors

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusRecordedPreserves (PreservingFractions)
open SignatureNativeCheckedTorusLiftedFractions (recordedCategory geometricCategory marked keeps)
open SignatureLocalizedRoofPreservingAction (Fractions)
open SignatureNativeCheckedTorusGraphGeometry (factorGeometry)
open SignatureNativeCheckedTorusSelectedName (ChecksJ)
open SignatureNativeCheckedTorusGraphFractionReadback (Output result)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open OperationalHypercovers (Cocycle)
open GuardedCarrierReflection
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeFullGuardedJSmallness (displayedSmall)

universe u v w x y

noncomputable section

private theorem exists_roof {S : SortCategory.{v,w}} {C : SortCategory.{x,y}}
    (view : Functor S C) (mark : ∀ {A B}, S.Hom A B → Prop) (good : ∀ {A B}, C.Hom A B → Prop)
    {X Y : S.Obj} (f : S.Hom X Y) (out : Output view mark good f) :
    ∃ roof : Cocycle mark X Y, good (view.map roof.left) ∧ good (view.map roof.right) ∧
      (Localization.includeMaps mark).map f = Localization.fraction mark roof :=
  ⟨out.roof, out.left, out.right, out.reads.symm⟩

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.global
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureNativeCheckedTorusRecordedArrows.models SignatureNativeSmallAttachmentModels.category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private abbrev D := @diagram K P scope site host (@converts)
private abbrev view := @global K P scope site host (@converts)

private abbrev S := recordedCategory site host converts
private abbrev nativeView := @SignatureNativeCheckedTorusLiftedFractions.view K P scope site host (@converts)
private abbrev nativeMark := @marked K P scope site host (@converts)

private def nativeGood {X Y : (S site host converts).Obj} (f : (S site host converts).Hom X Y) : Prop :=
  keeps site ((nativeView site host converts).map f)

private abbrev WrappedFactors :=
  @Fractions (S site host converts) (@nativeMark K P scope site host (@converts)) (@nativeGood K P scope site host (@converts))

set_option allowUnsafeReducibility true in
attribute [local reducible] recordedCategory geometricCategory marked keeps
  SignatureNativeCheckedTorusLiftedFractions.view nativeGood

private theorem sameFactors : WrappedFactors site host converts = PreservingFractions site host converts := rfl

private abbrev objectSmall (small : ∀ model : P.models.Obj, Small.{u} (site.input.space model))
    (X : RecordedModel (D site host converts)) :=
  displayedSmall ((view site host converts).obj X).family.family (small ((view site host converts).obj X).old)

variable {X Y : RecordedModel (D site host converts)} (f : RecordedArrow (D site host converts) X Y)
  (smallX : Small.{u} ((view site host converts).obj X).total)
  (smallY : Small.{u} ((view site host converts).obj Y).total)
  (checked : ChecksJ site host converts (factorGeometry site host converts f smallX smallY))

abbrev factorAt :=
  exists_roof _ _ _ _ (@result K P scope site host (@converts) X Y f smallX smallY checked)

/-- The actual pushed completion meets both native J checks for each strict arrow. -/
abbrev GraphChecks : Prop :=
  ∀ {A B : RecordedModel (D site host converts)} (arrow : RecordedArrow (D site host converts) A B)
    (smallA : Small.{u} ((view site host converts).obj A).total)
    (smallB : Small.{u} ((view site host converts).obj B).total),
    ChecksJ site host converts (factorGeometry site host converts arrow smallA smallB)

variable (small : ∀ model : P.models.Obj, Small.{u} (site.input.space model))
  (checkAll : GraphChecks site host converts)

/-- Convert the checked geometric graph for each original strict arrow. -/
abbrev checkedFactors :=
  fun {A B : RecordedModel (D site host converts)} (arrow : RecordedArrow (D site host converts) A B) =>
    let a := objectSmall site host converts small A
    let b := objectSmall site host converts small B
    @factorAt K P scope site host (@converts) A B arrow a b (@checkAll A B arrow a b)

private abbrev candidate := @checkedFactors K P scope site host (@converts) small (@checkAll)

private theorem integrates :
    (type_of% (@candidate K P scope site host (@converts) small (@checkAll))) =
      WrappedFactors site host converts := rfl

include small checkAll in
/-- Choosing the actual pushed completion for each strict arrow gives
    a preserving fraction in the original recorded localization. -/
theorem fromChecks : PreservingFractions site host converts :=
  no_implicit_lambda% (@Eq.mp (type_of% (@candidate K P scope site host (@converts) small (@checkAll)))
    (PreservingFractions site host converts)
    ((@integrates K P scope site host (@converts)).trans (sameFactors site host converts))
    (@candidate K P scope site host (@converts) small (@checkAll)))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRecordedFactors
