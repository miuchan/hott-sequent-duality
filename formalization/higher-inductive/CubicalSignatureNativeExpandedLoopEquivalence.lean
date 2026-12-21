import CubicalSignatureNativeExpandedLoopModelMaps
import CubicalSignatureMarkedModelReadback

namespace NatCubical.Glue.Sections.SignatureNativeExpandedLoopEquivalence

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeExpandedAttachmentDownstream (Reflexive)
open SignatureKaposiKovacsSyntax (Scope RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedGuardedTelescope (CheckedHead)
open SignatureNativeExpandedAttachmentIdentity (next)
open SignatureNativeExpandedLoopModels (geometry geometric native read write read_write)
open SignatureNativeExpandedLoopModelMaps (readArrow writeArrow read_writeArrow write_readArrow read_marks)
open SignatureNativeSmallAttachmentModels (Arrow Marked)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open GuardedCarrierReflection
open RoofNerves

universe u v

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written : RawType} {formed : TypeForm scope.total} (head : CheckedHead.{u,v} host site written formed)
  (reflexive : Reflexive host) (support : P.Supported head.result)

private def forget : Functor (native head reflexive support) (geometric head) where
  obj := read head reflexive support
  map := readArrow head reflexive support
  map_id _ := Arrow.ext rfl rfl
  map_comp _ _ := Arrow.ext rfl rfl

private def readback : ModelReadback.Readback (geometric head) (native head reflexive support) :=
  ⟨forget head reflexive support, write head reflexive support, read_write head reflexive support,
    writeArrow head reflexive support, read_writeArrow head reflexive support, write_readArrow head reflexive support⟩

private abbrev rawMarks {X Y : (geometric head).Obj} (f : (geometric head).Hom X Y) := Marked (geometry head) f
private abbrev checkedMarks {X Y} (f : (native head reflexive support).Hom X Y) := (next head reflexive support).Marked f

/-- The actual continued syntax and the simultaneous guarded seed
    and loop attachment have equivalent categories of strict models. -/
def equivalence : LocalizedEquivalence.Data (geometric head) (native head reflexive support) :=
  ModelReadback.equivalence (readback head reflexive support)

theorem realization_marks {X Y : (geometric head).Obj} (f : (geometric head).Hom X Y) :
    checkedMarks head reflexive support ((equivalence head reflexive support).forward.map f) ↔ rawMarks head f :=
  ModelReadback.realization_mark (readback head reflexive support) (rawMarks head) (checkedMarks head reflexive support)
    (read_marks head reflexive support) f

/-- Both readings preserve the original marks on the whole seed and
    loop models and induce an equivalence of their marked localizations. -/
def localized : LocalizedEquivalence.Data
    (Localization.category (rawMarks head)) (Localization.category (checkedMarks head reflexive support)) :=
  ModelReadback.localized (readback head reflexive support) (rawMarks head) (checkedMarks head reflexive support)
    (read_marks head reflexive support)

end
end NatCubical.Glue.Sections.SignatureNativeExpandedLoopEquivalence
