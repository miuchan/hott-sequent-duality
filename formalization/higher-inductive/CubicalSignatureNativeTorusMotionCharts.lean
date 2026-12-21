import CubicalSignatureNativeCheckedTorusGraphCharts
import CubicalSignatureNativeCheckedTorusAnchorNameReadback
import CubicalSignatureNativeTorusRoofLexicalProfile

namespace NatCubical.Glue.Sections.SignatureNativeTorusMotionCharts

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusShapeKanBridge (recovered_display recovered_family checkedArrow)
open SignatureNativeCheckedTorusGraphCharts (chartIso_forward baseIso baseIso_forward indices)
open SignatureNativeCheckedTorusChartRetag (recoveredIso)
open SignatureNativeCheckedTorusRoofRetag (original)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusAnchorNameReadback (Name geometricName keepsDisplay lexical_original_reads)
open SignatureNativeCheckedTorusLoops (display)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open SignatureNativeRoofExteriorProfiles (category Profile request profile_ext)
open SignatureNativeExteriorRoofCompletion (Completion completed projection Move)
open SignatureNativeTorusRoofLexicalProfile (lexical totalChart parameterChart charts)
open SignatureNativeSmallKanDisplay (decode encode iso)
open SignatureNativeSmallAttachmentRoofConnector (Marks)
open SignatureNativeSmallAttachmentReselectedAnchor (readName)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open CubicalMaps (Iso)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000

private abbrev applied := attachment site.input Globular.{u}
private abbrev D := @diagram K P scope site host (@converts)
private abbrev roofs (X Y : Model (applied site)) := category site.input Globular.{u} X Y

variable {X Y : Model (applied site)} (R : (roofs site X Y).Obj)

private abbrev old := recovered site host converts R.apex

abbrev Lex := (lexical site host converts X Y).object R

abbrev domain : Map (Product Globular.{u} (site.input.space R.apex.old))
    (Product Globular.{u} (Lex site host converts R).scope.total) :=
  tensor (Map.identityMap Globular.{u}) (parameterChart site host converts R).backward

private theorem inverse_base_identity (origin : (installed site host converts).models.Obj)
    {actual : SignatureNativePrefixUniverseModels.Model site.input} (same : display site host converts origin = actual) :
    HEq (@baseIso K P scope site host (@converts) origin actual same).backward
      (Map.identityMap ((D site host converts).object origin).scope.total) := by
  cases same
  rfl

private theorem physical_domain_identity : domain site host converts R = Map.identityMap _ := by
  have base : (parameterChart site host converts R).backward = Map.identityMap (site.input.space R.apex.old) :=
    eq_of_heq (inverse_base_identity site host converts (old site host converts R) (recovered_display site host converts R.apex))
  exact Map.equal_of_apply_eq fun p => Prod.ext rfl (congrArg (fun f => f.apply p.2) base)

private theorem physical_chart : (totalChart site host converts R).forward = (recoveredIso site host converts R.apex).backward :=
  (@chartIso_forward K P scope site host (@converts) (old site host converts R) R.apex.display
    (recovered_display site host converts R.apex)).trans rfl

def swap {A B : Context.{u}} : Map (Product A B) (Product B A) := ⟨Prod.swap, fun _ _ => rfl⟩

theorem original_reads :
    ((domain site host converts R).thenMap (original site host converts R.apex).map.value).thenMap
      (totalChart site host converts R).forward = swap.thenMap R.apex.name.value :=
  (congrArg (fun m => (m.thenMap (original site host converts R.apex).map.value).thenMap
    (totalChart site host converts R).forward) (physical_domain_identity site host converts R)).trans
    ((congrArg (original site host converts R.apex).map.value.thenMap (physical_chart site host converts R)).trans
      (lexical_original_reads site host converts R.apex))

abbrev render (named : Name site host converts R.apex) := geometricName site host converts R.apex named

abbrev renderedName (named : Name site host converts R.apex) :=
  readName (chosen := render site host converts R named) (original := R.apex) (keepsDisplay site host converts R.apex named)

/-- The chart also reads a reselected whole name on exactly the same geometric display. -/
theorem selected_reads (named : Name site host converts R.apex) :
    ((domain site host converts R).thenMap named.value).thenMap (totalChart site host converts R).forward =
      swap.thenMap (renderedName site host converts R named).value :=
  (congrArg (fun m => (m.thenMap named.value).thenMap (totalChart site host converts R).forward)
    (physical_domain_identity site host converts R)).trans
    ((congrArg named.value.thenMap (physical_chart site host converts R)).trans rfl)


end
end NatCubical.Glue.Sections.SignatureNativeTorusMotionCharts
