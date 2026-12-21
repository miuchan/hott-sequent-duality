import CubicalSignatureNativeCheckedTorusFifthFull
import CubicalSignatureLocalizedLiftedGraphFactor

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusLiftedFractions

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusRecordedArrows.Native (recorded RecordedMarked)
open SignatureNativeCheckedTorusRecordedGlobal (global mark_agrees)
open SignatureNativeCheckedTorusFifthFull (recordedLift)
open SignatureNativeSmallAttachmentModels (Marked category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open OperationalHypercovers (Cocycle)
open GuardedCarrierReflection
open SignatureLocalizedRoofRefinements (StrictLift)

universe u
noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

def recordedCategory : SortCategory := @recorded K P scope site host converts
def geometricCategory : SortCategory := category (attachment site.input Globular.{u})

def view : Functor (recordedCategory site host converts) (geometricCategory site) :=
  @global K P scope site host converts

def marked : ∀ {X Y : (recordedCategory site host converts).Obj}, (recordedCategory site host converts).Hom X Y → Prop :=
  @RecordedMarked K P scope site host converts

def geometricMark : ∀ {X Y : (geometricCategory site).Obj}, (geometricCategory site).Hom X Y → Prop :=
  @Marked K P site.input (attachment site.input Globular.{u})

def strict : StrictLift (view site host converts) :=
  @recordedLift K P scope site host converts

theorem marks {X Y : (recordedCategory site host converts).Obj} (f : (recordedCategory site host converts).Hom X Y) :
    geometricMark site ((view site host converts).map f) ↔ marked site host converts f :=
  @mark_agrees K P scope site host converts X Y f

def keeps {X Y : (geometricCategory site).Obj} (f : (geometricCategory site).Hom X Y) : Prop :=
  f.display.value.Preserves X.family.kan Y.family.kan

attribute [local irreducible] recordedCategory geometricCategory view keeps

private abbrev S := recordedCategory site host converts
private abbrev C := geometricCategory site
private abbrev name := view site host converts
private abbrev weak := @marked K P scope site host converts
private abbrev mark := @geometricMark K P scope site
private abbrev lift := strict site host converts
private abbrev agrees := @marks K P scope site host converts
private abbrev preserves := @keeps K P scope site

variable {X Y A V : (S site host converts).Obj} (f : (S site host converts).Hom X Y)
  (left : (C site).Hom ((name site host converts).obj V) ((name site host converts).obj X))
  (right : (C site).Hom ((name site host converts).obj V) ((name site host converts).obj Y))
  (anchor : (C site).Hom ((name site host converts).obj A) ((name site host converts).obj X))
  (into : (C site).Hom ((name site host converts).obj A) ((name site host converts).obj V))
  (leftMarked : mark site left) (anchorMarked : mark site anchor)
  (leftReads : (C site).thenDo into left = anchor)
  (rightReads : (C site).thenDo into right = (C site).thenDo anchor ((name site host converts).map f))

/-- Put the two marked geometric legs in the actual native recorded model category. -/
def fraction : Cocycle (D := S site host converts) (weak site host converts) X Y :=
  SignatureLocalizedLiftedGraphFactor.factor (name site host converts) (mark site) (weak site host converts)
    (lift site host converts) (agrees site host converts) left right leftMarked

include anchorMarked leftReads rightReads in
/-- Read the fraction by lifting both original stationary triangles
    before localizing the actual recorded model category. -/
theorem fraction_reads :
    Localization.fraction (weak site host converts) (fraction site host converts left right leftMarked) =
      (Localization.includeMaps (weak site host converts)).map f :=
  SignatureLocalizedLiftedGraphFactor.fraction_reads (name site host converts) (mark site) (weak site host converts)
    (lift site host converts) (agrees site host converts) f left right anchor into anchorMarked leftMarked leftReads rightReads

theorem left_preserves (keep : preserves site left) :
    preserves site ((name site host converts).map (fraction site host converts left right leftMarked).left) :=
  Eq.mpr (congrArg (fun arrow => preserves site arrow) ((lift site host converts).reads left)) keep

theorem right_preserves (keep : preserves site right) :
    preserves site ((name site host converts).map (fraction site host converts left right leftMarked).right) :=
  Eq.mpr (congrArg (fun arrow => preserves site arrow) ((lift site host converts).reads right)) keep

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusLiftedFractions
