import CubicalSignatureNativeExpandedIntervalModelMaps
import CubicalSignatureMarkedModelReadback

namespace NatCubical.Glue.Sections.SignatureNativeExpandedIntervalEquivalence

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedGuardedTelescope (CheckedHead rule)
open SignatureNativeExpandedAttachmentSite (expandedMeaning expandedMeaning_motion)
open SignatureNativePrefixMemberIdentitySemantics (SelectedMember)
open SignatureNativeExpandedEndpointIdentity (next)
open SignatureNativeExpandedIntervalAttachment (Endpoints)
open SignatureNativeExpandedIntervalModels (Realizes geometry geometric native read write read_write)
open SignatureNativeExpandedIntervalModelMaps (readArrow writeArrow read_writeArrow write_readArrow read_marks)
open SignatureNativeSmallAttachmentModels (Arrow Marked)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open GuardedCarrierReflection

universe u v
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written : RawType} {formed : TypeForm scope.total} (head : CheckedHead.{u,v} host site written formed)
  {first last : RawTerm}
  (lower : SelectedMember (expandedMeaning head) (expandedMeaning_motion head) first)
  (upper : SelectedMember (expandedMeaning head) (expandedMeaning_motion head) last)
  (boundary : Endpoints (rule head)) (realization : Realizes head lower upper boundary)
  (support : P.Supported head.result)

private def forget : Functor (native head lower upper support) (geometric head boundary) where
  obj := read head lower upper boundary realization support
  map := readArrow head lower upper boundary realization support
  map_id _ := Arrow.ext rfl rfl
  map_comp _ _ := Arrow.ext rfl rfl

private def readback : ModelReadback.Readback (geometric head boundary) (native head lower upper support) :=
  ⟨forget head lower upper boundary realization support,
    write head lower upper boundary realization support, read_write head lower upper boundary realization support,
    writeArrow head lower upper boundary realization support, read_writeArrow head lower upper boundary realization support,
    write_readArrow head lower upper boundary realization support⟩

private abbrev rawMarks {X Y : (geometric head boundary).Obj} (f : (geometric head boundary).Hom X Y) :=
  Marked (geometry head boundary) f

private abbrev checkedMarks {X Y} (f : (native head lower upper support).Hom X Y) := (next head lower upper support).Marked f

/-- The actual checked continuation with two endpoint sections has a
    strict model equivalence with its original raw signed attachment. -/
def equivalence : LocalizedEquivalence.Data (geometric head boundary) (native head lower upper support) :=
  ModelReadback.equivalence (readback head lower upper boundary realization support)

theorem realization_marks {X Y : (geometric head boundary).Obj} (f : (geometric head boundary).Hom X Y) :
    checkedMarks head lower upper support ((equivalence head lower upper boundary realization support).forward.map f) ↔
      rawMarks head boundary f :=
  ModelReadback.realization_mark (readback head lower upper boundary realization support) (rawMarks head boundary)
    (checkedMarks head lower upper support) (read_marks head lower upper boundary realization support) f

/-- The equivalence preserves the original marks on the whole guarded
    seed, displayed interval and both boundary sections. -/
def localized : LocalizedEquivalence.Data
    (Localization.category (rawMarks head boundary)) (Localization.category (checkedMarks head lower upper support)) :=
  ModelReadback.localized (readback head lower upper boundary realization support) (rawMarks head boundary)
    (checkedMarks head lower upper support) (read_marks head lower upper boundary realization support)

end
end NatCubical.Glue.Sections.SignatureNativeExpandedIntervalEquivalence
