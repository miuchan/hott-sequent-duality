import CubicalSignatureNativeTorusRoofLexicalExterior
import CubicalSignatureNativeCheckedTorusProfileSeed

namespace NatCubical.Glue.Sections.SignatureNativeTorusRoofLexicalProfile

open PrincipalMatching (SortCategory Diagram DiagramMap)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusShapeKanBridge (checkedArrow recovered_display recovered_family)
open SignatureNativeCheckedTorusGraphCharts (chartIso chartIso_forward baseIso baseIso_forward commutes)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram checked)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel PreservesHorns)
open SignatureNativeCheckedTorusRecordedGlobal (object)
open SignatureNativeCheckedTorusRoofRetag (original nativeLeg nativeLeg_family nativeLeg_reads nativeLeg_horns)
open SignatureNativeCheckedTorusHornReplacement (atQ)
open SignatureNativeCheckedTorusRecordedGuard (horns seedIn)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open SignatureNativeCheckedTorusRelativeRankSelection (displays)
open SignatureNativeRoofExteriorProfiles (category Profile profiles carriers requests)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open CubicalMaps (Iso)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev attached := attachment site.input Globular.{u}
private abbrev D := @diagram K P scope site host (@converts)


section Exterior

variable (Xn Yn : RecordedModel (D site host converts))
  (R : (Roofs site (geometric site host converts Xn) (geometric site host converts Yn)).Obj)

variable (keepsL : R.left.display.value.Preserves R.apex.family.kan (geometric site host converts Xn).family.kan)
  (keepsR : R.right.display.value.Preserves R.apex.family.kan (geometric site host converts Yn).family.kan)

include keepsL keepsR in
private theorem both_horns (side : Bool) :
    PreservesHorns ((lexical site host converts _ _).object R)
      ((D site host converts).object (outside site host converts Xn Yn side).old)
      (changes site host converts Xn Yn R side)
      (((profile site host converts _ _).component R).thenMap (coordinate site host converts Xn Yn R side)) := by
  cases side
  · let source := (D site host converts).object (recovered site host converts R.apex)
    let into := nativeLeg site host converts R.left
    let proof := @diagram_horns K P scope site host (@converts) (recovered site host converts R.apex) Xn.old
      into (nativeLeg_horns site host converts R.left keepsL)
    exact (congrArg (horns source).thenMap (left_component site host converts Xn Yn R)).trans proof
  · let source := (D site host converts).object (recovered site host converts R.apex)
    let into := nativeLeg site host converts R.right
    let proof := @diagram_horns K P scope site host (@converts) (recovered site host converts R.apex) Yn.old
      into (nativeLeg_horns site host converts R.right keepsR)
    exact (congrArg (horns source).thenMap (right_component site host converts Xn Yn R)).trans proof

private theorem coordinates_separate (d : Nat) {first next : (Profile site.input Globular.{u} R).At d}
    (baseEq : (arity site host converts R).apply first = (arity site host converts R).apply next)
    (legs : ∀ side, (coordinate site host converts Xn Yn R side).apply first =
      (coordinate site host converts Xn Yn R side).apply next) : first = next := by
  let source := parameterChart site host converts R
  let x := exteriorChart site host converts Xn
  let y := exteriorChart site host converts Yn
  apply SignatureNativeRoofExteriorProfiles.profile_ext site.input Globular.{u} (roof := R)
  · exact (source.forward_backward _).symm.trans
      ((congrArg source.forward.apply baseEq).trans (source.forward_backward _))
  · exact (x.forward_backward _).symm.trans
      ((congrArg x.forward.apply (legs false)).trans (x.forward_backward _))
  · exact (y.forward_backward _).symm.trans
      ((congrArg y.forward.apply (legs true)).trans (y.forward_backward _))

/-- Preservation of the two named horn computations on both exterior
    legs gives the upper seed equation in the entire paired profile. -/
theorem seed_from_horns
    (readHorns : ∀ side, PreservesHorns ((lexical site host converts _ _).object R)
      ((D site host converts).object (outside site host converts Xn Yn side).old)
      (changes site host converts Xn Yn R side)
      (((profile site host converts _ _).component R).thenMap (coordinate site host converts Xn Yn R side))) :
    (atQ ((lexical site host converts _ _).object R) seedIn).thenMap
      ((originalName site host converts Xn Yn R).map.value.thenMap ((profile site host converts _ _).component R)) =
    (horns ((lexical site host converts _ _).object R)).thenMap ((profile site host converts _ _).component R) :=
  @SignatureNativeCheckedTorusProfileSeed.seed
    ((lexical site host converts (geometric site host converts Xn) (geometric site host converts Yn)).object R)
    (originalName site host converts Xn Yn R) (Profile site.input Globular.{u} R)
    ((profile site host converts (geometric site host converts Xn) (geometric site host converts Yn)).component R)
    (arity site host converts R) (profile_over site host converts R)
    (fun side => (D site host converts).object (outside site host converts Xn Yn side).old)
    (fun side => (outside site host converts Xn Yn side).geometry)
    (coordinate site host converts Xn Yn R) (changes site host converts Xn Yn R)
    (both_reads site host converts Xn Yn R) readHorns (coordinates_separate site host converts Xn Yn R)

include keepsL keepsR in
/-- Preservation of all chosen operations on both exterior legs
    supplies the named horn equations. -/
theorem seed :
    (atQ ((lexical site host converts _ _).object R) seedIn).thenMap
      ((originalName site host converts Xn Yn R).map.value.thenMap ((profile site host converts _ _).component R)) =
    (horns ((lexical site host converts _ _).object R)).thenMap ((profile site host converts _ _).component R) :=
  seed_from_horns site host converts Xn Yn R (both_horns site host converts Xn Yn R keepsL keepsR)

end Exterior

end
end NatCubical.Glue.Sections.SignatureNativeTorusRoofLexicalProfile
