import CubicalSignatureNativeCheckedTorusOutgoingLeg
import CubicalSignatureNativeTorusWedgeOfName

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphNameCharts

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusLoops (familyArrow)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusRecordedArrows.Native (recorded)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusRoofRetag (original)
open SignatureNativeCheckedTorusOutgoingLeg (lift display_heq name_reads)
open SignatureNativeSmallAttachmentModels (Model Arrow category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeTorusCheckedHornNames (wedgeMap)
open SignatureNativeTorusWedgeOfName (preserves_wedge)
open SignatureNativeCheckedTorusFifthStrict (CheckedBoundary)
open SignatureNativeCheckedTorusHornReplacement (Original)
open SignatureNativeCheckedTorusRecordedGuard (Recorded)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open SignatureNativeRawTorusProduct (Wedge)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u
noncomputable section

structure Outgoing {S : SortCategory} {C : SortCategory} (view : Functor S C) where
  chosen : S.Obj
  original : C.Obj
  outgoing : C.Hom (view.obj chosen) original

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 530000

private abbrev shape := attachment site.input Globular.{u}
private abbrev D := @diagram K P scope site host converts
private abbrev view := @global K P scope site host converts

/-- The exposed matched shapes for the outgoing strict name equation.
    The source is already a literal recorded checker-selected model. -/
abbrev Frame := @Outgoing (recorded site host converts) (category (shape site)) (view site host converts)

variable (frame : Frame site host converts)

abbrev earlier : (installed site host converts).models.Hom frame.chosen.old
    (recovered site host converts frame.original) :=
  @lift K P scope site host converts frame.chosen frame.original frame.outgoing

theorem physical_read :
    HEq (familyArrow site host converts (earlier site host converts frame)) frame.outgoing.display :=
  @display_heq K P scope site host converts frame.chosen frame.original frame.outgoing

abbrev seed := frame.chosen.geometry
abbrev targetName := original site host converts frame.original
abbrev lexicalInto := (D site host converts).family (earlier site host converts frame)
abbrev base := (D site host converts).base (earlier site host converts frame)

private abbrev sourceEnd := (D site host converts).object frame.chosen.old
private abbrev targetEnd := (D site host converts).object (recovered site host converts frame.original)
private abbrev exactReads := @name_reads K P scope site host converts frame.chosen frame.original frame.outgoing

private theorem wedge_from_probes {S T : CheckedBoundary.{u}} (first : Recorded S) (next : Original T)
    (base : Map S.scope.total T.scope.total) (move : Map S.E T.E)
    (reads : ∀ {d} (p : (Product Globular.{u} S.scope.total).At d),
      move.apply (first.map.value.apply p) = next.map.value.apply (p.1, base.apply p.2)) :
    (wedgeMap S.reader).thenMap move = (tensor (Map.identityMap Wedge.{u}) base).thenMap (wedgeMap T.reader) :=
  @preserves_wedge S T first next base move (Map.equal_of_apply_eq reads)

private theorem exactProbe {d : Nat} (p : (Product Globular.{u} (sourceEnd site host converts frame).scope.total).At d) :
    (lexicalInto site host converts frame).value.apply ((seed site host converts frame).map.value.apply p) =
      (targetName site host converts frame).map.value.apply (p.1, (base site host converts frame).apply p.2) :=
  congrArg (fun name => name.apply p) (exactReads site host converts frame)

abbrev original_wedge :=
  @wedge_from_probes (sourceEnd site host converts frame) (targetEnd site host converts frame)
    (seed site host converts frame) (targetName site host converts frame)
    (base site host converts frame) (lexicalInto site host converts frame).value (exactProbe site host converts frame)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphNameCharts
