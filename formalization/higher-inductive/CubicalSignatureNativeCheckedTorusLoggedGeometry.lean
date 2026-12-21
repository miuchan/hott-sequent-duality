import CubicalSignatureNativeTorusLoggedReadback
import CubicalSignatureNativeCheckedTorusAnchorNameReadback

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusLoggedGeometry

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (checked diagram)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusLoops (display)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusRoofRetag (original recover_name)
open SignatureNativeCheckedTorusShapeKanBridge (nameModel recovered_display)
open SignatureNativeCheckedTorusChartRetag (recoveredIso)
open SignatureNativeCheckedTorusFifthModels (actualChart checkedReader chosen_family)
open SignatureNativeCheckedTorusFifthCoherentTransport (family_exact nativeBoundary)
open SignatureNativeCheckedTorusWedgeAgreement (lexical_seed)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallKanDisplay (encode decode iso decode_preserves)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeTorusLoggedReadback (Chart)
open SignatureNativeTorusLoggedNameCover (Labels carrier kan liftedName lifted_wedge)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option maxHeartbeats 1000000

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)
  (X : RecordedModel (@diagram K P scope site host converts))

abbrev src := checked site host converts X.old

variable (smallBase : Small.{u} (src site host converts X).scope.total)
  (smallOld : Small.{u} (src site host converts X).E)

private abbrev carrierSmall := SignatureNativeTorusLoggedNameCover.small (src site host converts X) smallBase smallOld
private abbrev proj := SignatureNativeLoggedKanCover.over (Labels (src site host converts X))
  (SignatureNativeTorusHornRequestImage.slice (src site host converts X).reader)
private abbrev choices := kan (src site host converts X)
private abbrev body := liftedName (src site host converts X) X.geometry
private abbrev earlier := (display site host converts X.old).old

/-- The literal small geometric model carrying the logged Kan and the
    entire lifted written name. -/
def geometry : Model (attachment site.input Globular.{u}) :=
  nameModel site.input Globular.{u} (earlier site host converts X) (proj site host converts X)
    (carrierSmall site host converts X smallBase smallOld) (choices site host converts X) (body site host converts X)

abbrev newOld := recovered site host converts (geometry site host converts X smallBase smallOld)
abbrev dst := checked site host converts (newOld site host converts X smallBase smallOld)


theorem same_base : (src site host converts X).scope.total =
    (dst site host converts X smallBase smallOld).scope.total := by
  let candidate := geometry site host converts X smallBase smallOld
  have displays : candidate.display = display site host converts (newOld site host converts X smallBase smallOld) :=
    (recovered_display site host converts candidate).symm
  have spaces := congrArg (fun model : SignatureNativePrefixUniverseModels.Model site.input => site.input.space model.old) displays
  exact spaces

def parameterIso {A B : Context.{u}} (eq : A = B) : Iso A B := by
  cases eq
  exact ⟨Map.identityMap _, Map.identityMap _, fun _ => rfl, fun _ => rfl⟩

theorem parameter_value {A B : Context.{u}} (same : A = B) {d : Nat} (p : A.At d) :
    HEq ((parameterIso same).forward.apply p) p := by cases same; rfl

private abbrev carrierIso := iso (proj site host converts X) (carrierSmall site host converts X smallBase smallOld)
private abbrev lexicalIso := recoveredIso site host converts (geometry site host converts X smallBase smallOld)

def chartIso : Iso (carrier (src site host converts X)) (dst site host converts X smallBase smallOld).E where
  forward := (carrierIso site host converts X smallBase smallOld).backward.thenMap
    (lexicalIso site host converts X smallBase smallOld).forward
  backward := (lexicalIso site host converts X smallBase smallOld).backward.thenMap
    (carrierIso site host converts X smallBase smallOld).forward
  backward_forward p := (congrArg (carrierIso site host converts X smallBase smallOld).forward.apply
    ((lexicalIso site host converts X smallBase smallOld).backward_forward
      ((carrierIso site host converts X smallBase smallOld).backward.apply p))).trans
    ((carrierIso site host converts X smallBase smallOld).forward_backward p)
  forward_backward p := (congrArg (lexicalIso site host converts X smallBase smallOld).forward.apply
    ((carrierIso site host converts X smallBase smallOld).backward_forward
      ((lexicalIso site host converts X smallBase smallOld).backward.apply p))).trans
    ((lexicalIso site host converts X smallBase smallOld).forward_backward p)

theorem chart_over {d : Nat} (p : (carrier (src site host converts X)).At d) :
    (dst site host converts X smallBase smallOld).projection.apply ((chartIso site host converts X smallBase smallOld).forward.apply p) =
      (proj site host converts X).apply p :=
  (congrArg (fun map => map.apply ((carrierIso site host converts X smallBase smallOld).backward.apply p))
    (SignatureNativeCheckedTorusChartRetag.projection_reads site host converts (geometry site host converts X smallBase smallOld))).trans
    ((encode (proj site host converts X) (carrierSmall site host converts X smallBase smallOld)).over p)

theorem chart_over_heq {d : Nat} (p : (carrier (src site host converts X)).At d) :
    HEq ((dst site host converts X smallBase smallOld).projection.apply
        ((chartIso site host converts X smallBase smallOld).forward.apply p))
      ((proj site host converts X).apply p) := by
  have exact := @chart_over K P scope site host (@converts) X smallBase smallOld d p
  exact heq_of_eq exact



end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusLoggedGeometry
