import CubicalSignatureNativeCheckedTorusRecordedGlobal

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusNamedLeg

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusLoops (familyArrow)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedGlobal (nameAt nameReads_iff)
open SignatureNativePrefixRelativeMapSpaces (snd tensor)
open SignatureNativeSmallAttachmentModels (Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host) {Shape : Context.{u}}

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader

private abbrev D := @diagram K P scope site host converts
private abbrev ChartName (X : (installed site host converts).models.Obj) :=
  FamilyMap (snd Shape ((D site host converts).object X).scope.total)
    ((D site host converts).object X).projection (Map.identityMap _)

variable {X Y : (installed site host converts).models.Obj}
  (f : (installed site host converts).models.Hom X Y)
  (source : ChartName (Shape := Shape) site host converts X)
  (target : ChartName (Shape := Shape) site host converts Y)

private abbrev nativeSource := nameAt (Shape := Shape) site host converts X source
private abbrev nativeTarget := nameAt (Shape := Shape) site host converts Y target

/-- Exact whole-name reading, with the diagram on the lexical side and
    the actual display arrow on the other side. -/
theorem reads :
    ((nativeSource site host converts source).name.value.thenMap (familyArrow site host converts f).value.value =
      ((attachment site.input Shape).map (familyArrow site host converts f).old).value.thenMap
        (nativeTarget site host converts target).name.value) ↔
    source.value.thenMap ((D site host converts).family (X := X) (Y := Y) f).value =
      (tensor (Map.identityMap Shape) ((D site host converts).base (X := X) (Y := Y) f)).thenMap target.value :=
  @nameReads_iff K P scope site host converts Shape X Y f source target

/-- Display a strict lexical leg with its exact unmodified native display map. -/
def namedLeg (reading : source.value.thenMap ((D site host converts).family (X := X) (Y := Y) f).value =
    (tensor (Map.identityMap Shape) ((D site host converts).base (X := X) (Y := Y) f)).thenMap target.value) :
    Arrow (nativeSource site host converts source) (nativeTarget site host converts target) where
  display := familyArrow site host converts f
  reads := (reads site host converts f source target).mpr reading

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusNamedLeg
