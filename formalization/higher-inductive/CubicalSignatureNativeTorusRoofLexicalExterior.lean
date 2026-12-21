import CubicalSignatureNativeTorusRoofLexicalProfile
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

variable {X Y : Model (attached site)} (roof : (Roofs site X Y).Obj)

private abbrev read := recovered_display site host converts roof.apex

section Exterior

abbrev geometric (label : RecordedModel (D site host converts)) : Model (attached site) :=
  @object K P scope site host (@converts) label

abbrev exteriorChart (label : RecordedModel (D site host converts)) :
    Iso ((D site host converts).object label.old).E (geometric site host converts label).total :=
  @chartIso K P scope site host (@converts) label.old (geometric site host converts label).display rfl

private theorem exterior_square {dest : RecordedModel (D site host converts)}
    (leg : Arrow roof.apex (geometric site host converts dest)) :
    ((totalChart site host converts roof).forward.thenMap leg.value).thenMap (exteriorChart site host converts dest).backward =
      ((D site host converts).family (nativeLeg site host converts leg)).value := by
  have input := @chartIso_forward K P scope site host (@converts) (recovered site host converts roof.apex)
    roof.apex.display (read site host converts roof)
  have output := @chartIso_forward K P scope site host (@converts) dest.old (geometric site host converts dest).display rfl
  have route := @commutes K P scope site host (@converts) (recovered site host converts roof.apex)
    roof.apex.display (read site host converts roof) dest.old (geometric site host converts dest).display rfl
    (nativeLeg site host converts leg) leg.display (nativeLeg_family site host converts leg)
  apply Map.equal_of_apply_eq
  intro d point
  let out := exteriorChart site host converts dest
  exact (congrArg (fun map => out.backward.apply (leg.value.apply (map.apply point))) input).trans
    ((congrArg (fun map => out.backward.apply (map.apply point)) route).trans
      ((congrArg (fun map => out.backward.apply
        (map.apply (((D site host converts).family (nativeLeg site host converts leg)).value.apply point))) output.symm).trans
        (out.backward_forward _)))

variable (Xn Yn : RecordedModel (D site host converts))
  (R : (Roofs site (geometric site host converts Xn) (geometric site host converts Yn)).Obj)

abbrev leftCoordinate : Map (Profile site.input Globular.{u} R) ((D site host converts).object Xn.old).E :=
  (SignatureNativeRoofExteriorProfiles.left site.input Globular.{u} R).value.thenMap
    (exteriorChart site host converts Xn).backward

abbrev rightCoordinate : Map (Profile site.input Globular.{u} R) ((D site host converts).object Yn.old).E :=
  (SignatureNativeRoofExteriorProfiles.right site.input Globular.{u} R).value.thenMap
    (exteriorChart site host converts Yn).backward

theorem left_component :
    ((profile site host converts _ _).component R).thenMap (leftCoordinate site host converts Xn Yn R) =
      ((D site host converts).family (nativeLeg site host converts R.left)).value :=
  exterior_square site host converts R R.left

theorem right_component :
    ((profile site host converts _ _).component R).thenMap (rightCoordinate site host converts Xn Yn R) =
      ((D site host converts).family (nativeLeg site host converts R.right)).value :=
  exterior_square site host converts R R.right

abbrev originalName := original site host converts R.apex

theorem left_reads :
    (originalName site host converts Xn Yn R).map.value.thenMap
      (((profile site host converts _ _).component R).thenMap (leftCoordinate site host converts Xn Yn R)) =
    (tensor (Map.identityMap Globular.{u})
      ((D site host converts).base (nativeLeg site host converts R.left))).thenMap Xn.geometry.map.value :=
  (congrArg (originalName site host converts Xn Yn R).map.value.thenMap (left_component site host converts Xn Yn R)).trans
    (nativeLeg_reads site host converts R.left)

theorem right_reads :
    (originalName site host converts Xn Yn R).map.value.thenMap
      (((profile site host converts _ _).component R).thenMap (rightCoordinate site host converts Xn Yn R)) =
    (tensor (Map.identityMap Globular.{u})
      ((D site host converts).base (nativeLeg site host converts R.right))).thenMap Yn.geometry.map.value :=
  (congrArg (originalName site host converts Xn Yn R).map.value.thenMap (right_component site host converts Xn Yn R)).trans
    (nativeLeg_reads site host converts R.right)


def outside : Bool → RecordedModel (D site host converts)
  | false => Xn
  | true => Yn

def coordinate : ∀ side, Map (Profile site.input Globular.{u} R)
    ((D site host converts).object (outside site host converts Xn Yn side).old).E
  | false => leftCoordinate site host converts Xn Yn R
  | true => rightCoordinate site host converts Xn Yn R

def changes : ∀ side, Map ((lexical site host converts _ _).object R).scope.total
    ((D site host converts).object (outside site host converts Xn Yn side).old).scope.total
  | false => (D site host converts).base (nativeLeg site host converts R.left)
  | true => (D site host converts).base (nativeLeg site host converts R.right)

section CheckedHorns

attribute [local semireducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram

theorem diagram_horns {A B : (installed site host converts).models.Obj}
    (edge : (installed site host converts).models.Hom A B)
    (actual : PreservesHorns (checked site host converts A) (checked site host converts B)
      ((D site host converts).base edge) ((D site host converts).family edge).value) :
    PreservesHorns ((D site host converts).object A) ((D site host converts).object B)
      ((D site host converts).base edge) ((D site host converts).family edge).value :=
  actual

end CheckedHorns

theorem both_reads (side : Bool) :
    (originalName site host converts Xn Yn R).map.value.thenMap
      (((profile site host converts _ _).component R).thenMap (coordinate site host converts Xn Yn R side)) =
    (tensor (Map.identityMap Globular.{u}) (changes site host converts Xn Yn R side)).thenMap
      (outside site host converts Xn Yn side).geometry.map.value := by
  cases side
  · exact left_reads site host converts Xn Yn R
  · exact right_reads site host converts Xn Yn R

end Exterior

end
end NatCubical.Glue.Sections.SignatureNativeTorusRoofLexicalProfile
