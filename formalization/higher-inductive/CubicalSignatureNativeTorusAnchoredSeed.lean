import CubicalSignatureNativeTorusRoofLexicalExteriorSeed
import CubicalSignatureNativeCheckedTorusNativeRoofProfile
import CubicalSignatureNativeCheckedTorusSelectedSeedArrows
import CubicalSignatureNativeCheckedTorusMarkedRoofSelection

namespace NatCubical.Glue.Sections.SignatureNativeTorusAnchoredSeed

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel PreservesHorns)
open SignatureNativeCheckedTorusRecordedGuard (horns seedIn)
open SignatureNativeCheckedTorusHornReplacement (atQ)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusSelectedName (ChecksJ selected_iff)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusShapeKanBridge (checkedArrow)
open SignatureNativeCheckedTorusRoofRetag (original nativeLeg nativeLeg_reads)
open SignatureNativeCheckedTorusNativeRoofProfile (nativeLeg_triangle)
open SignatureNativeCheckedTorusMarkedRoofSelection (horn_reads raw_reads)
open SignatureNativeTorusRoofLexicalProfile (Roofs geometric lexical profile originalName left_component right_component diagram_horns)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open SignatureNativeTorusHornAttachment (FilledWedge)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev D := @diagram K P scope site host (@converts)
private abbrev attached := attachment site.input Globular.{u}

variable {W Z : Model (attached site)}

/-- A strict map between actual selected geometric names preserves the
    whole original J seeds, without preserving every chosen Kan box. -/
theorem selected_arrow (move : Arrow W Z) (first : ChecksJ site host converts W) (next : ChecksJ site host converts Z) :
    PreservesHorns ((D site host converts).object (recovered site host converts W))
      ((D site host converts).object (recovered site host converts Z))
      ((D site host converts).base (checkedArrow site host converts move))
      ((D site host converts).family (checkedArrow site host converts move)).value :=
  SignatureNativeCheckedTorusSelectedSeedArrows.boundary (original site host converts W) (original site host converts Z) _ _
    (raw_reads site host converts move) ((selected_iff site host converts W).mpr first) ((selected_iff site host converts Z).mpr next)

variable {X : RecordedModel (D site host converts)}

theorem selected_leg (move : Arrow W (geometric site host converts X)) (checks : ChecksJ site host converts W) :
    PreservesHorns ((D site host converts).object (recovered site host converts W)) ((D site host converts).object X.old)
      ((D site host converts).base (nativeLeg site host converts move)) ((D site host converts).family (nativeLeg site host converts move)).value := by
  let S := (D site host converts).object (recovered site host converts W)
  let leg := nativeLeg site host converts move
  let output := ((D site host converts).family leg).value
  let indices := (D site host converts).base leg
  exact (congrArg (fun name => name.thenMap output) ((selected_iff site host converts W).mpr checks).symm).trans
    ((congrArg (atQ S seedIn).thenMap (nativeLeg_reads site host converts move)).trans
      (congrArg (tensor (Map.identityMap FilledWedge.{u}) indices).thenMap X.geometry.selected_seed))

/-- A preserving anchor followed by an arbitrary strict selected leg
    gives the two actual lexical seed equations on the original leg. -/
theorem through_anchor (refine : Arrow W Z) (left : Arrow Z (geometric site host converts X))
    (originalLeg : Arrow W (geometric site host converts X)) (triangle : refine.thenDo left = originalLeg)
    (keeps : refine.display.value.Preserves W.family.kan Z.family.kan) (checks : ChecksJ site host converts Z) :
    PreservesHorns ((D site host converts).object (recovered site host converts W)) ((D site host converts).object X.old)
      ((D site host converts).base (nativeLeg site host converts originalLeg))
      ((D site host converts).family (nativeLeg site host converts originalLeg)).value := by
  let C := (installed site host converts).models
  let W₀ := recovered site host converts W
  let Z₀ := recovered site host converts Z
  let first : C.Hom W₀ Z₀ := checkedArrow site host converts refine
  let next : C.Hom Z₀ X.old := nativeLeg site host converts left
  let old : C.Hom W₀ X.old := nativeLeg site host converts originalLeg
  let prop (g : C.Hom W₀ X.old) := PreservesHorns ((D site host converts).object W₀) ((D site host converts).object X.old)
    ((D site host converts).base g) ((D site host converts).family g).value
  have actual : prop (C.thenDo first next) :=
    SignatureNativeCheckedTorusSelectedSeedArrows.compose (D site host converts) first next
      (horn_reads site host converts refine keeps) (selected_leg site host converts left checks)
  exact (congrArg prop (nativeLeg_triangle site host converts refine originalLeg left triangle)).mp actual

section Roof

variable (Xn Yn : RecordedModel (D site host converts))
  {R A : (Roofs site (geometric site host converts Xn) (geometric site host converts Yn)).Obj}
  (refine : (Roofs site (geometric site host converts Xn) (geometric site host converts Yn)).Hom R A)
  (keeps : refine.value.display.value.Preserves R.apex.family.kan A.apex.family.kan)
  (checks : ChecksJ site host converts A.apex)

include keeps checks in
theorem seed :
    (atQ ((lexical site host converts _ _).object R) seedIn).thenMap
      ((originalName site host converts Xn Yn R).map.value.thenMap ((profile site host converts _ _).component R)) =
    (horns ((lexical site host converts _ _).object R)).thenMap ((profile site host converts _ _).component R) := by
  apply SignatureNativeTorusRoofLexicalProfile.seed_from_horns site host converts Xn Yn R
  intro side
  cases side
  · exact (congrArg (horns ((D site host converts).object (recovered site host converts R.apex))).thenMap
      (left_component site host converts Xn Yn R)).trans
      (through_anchor site host converts refine.value A.left R.left refine.left keeps checks)
  · exact (congrArg (horns ((D site host converts).object (recovered site host converts R.apex))).thenMap
      (right_component site host converts Xn Yn R)).trans
      (through_anchor site host converts refine.value A.right R.right refine.right keeps checks)

end Roof

end
end NatCubical.Glue.Sections.SignatureNativeTorusAnchoredSeed
