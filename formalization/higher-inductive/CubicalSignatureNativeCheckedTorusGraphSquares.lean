import CubicalSignatureLocalizedGraphSquares
import CubicalSignatureNativeCheckedTorusGraphFractionReadback
import CubicalSignatureNativeCheckedTorusGraphSelectedFactor

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphSquares

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusGraphGeometry
  (physical anchorRecorded anchorGeometry anchorName anchorName_reads anchor_exact factorGeometry geometricInto geometricAnchor
    geometricLeft geometricRight left_triangle right_triangle anchor_mark left_mark left_chosen right_chosen)
open SignatureNativeCheckedTorusGraphSelectedFactor (selected_packet)
open SignatureNativeCheckedTorusGraphFractionReadback (vertex)
open SignatureNativeCheckedTorusLiftedFractions (recordedCategory geometricCategory view marked geometricMark keeps strict marks)
open SignatureNativeCheckedTorusSelectedName (selected_reads)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeRelativeKanSmallness (Small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open SignatureLocalizedGraphSquares (assemble)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram SignatureNativeCheckedTorusRecordedGlobal.global
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureNativeCheckedTorusRecordedArrows.models SignatureNativeSmallAttachmentModels.category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private abbrev S := recordedCategory site host converts
private abbrev C := geometricCategory site
private abbrev name := @view K P scope site host (@converts)
private abbrev weak := @marked K P scope site host (@converts)
private abbrev geoMark := @geometricMark K P scope site
private abbrev tested := @keeps K P scope site
private abbrev D := @diagram K P scope site host (@converts)
private abbrev shape := attachment site.input Globular.{u}

section ExactRoof

variable {X Y H V : (S site host converts).Obj} (arrow : (S site host converts).Hom X Y)
  {a v : (C site).Obj} (first : a = (name site host converts).obj H) (second : v = (name site host converts).obj V)
  (anchor : (C site).Hom a ((name site host converts).obj X))
  (left : (C site).Hom v ((name site host converts).obj X)) (right : (C site).Hom v ((name site host converts).obj Y))
  (bridge : (C site).Hom a v) (anchorMarked : geoMark site anchor) (leftMarked : geoMark site left)
  (anchorKeeps : tested site anchor) (leftKeeps : tested site left) (rightKeeps : tested site right)
  (leftTriangle : (C site).thenDo bridge left = anchor)
  (rightTriangle : (C site).thenDo bridge right = (C site).thenDo anchor ((name site host converts).map arrow))

attribute [local irreducible] recordedCategory geometricCategory view keeps

private abbrev prepared :=
  @assemble (S site host converts) (C site) (name site host converts) (geoMark site) (tested site) (weak site host converts)
    (strict site host converts) (@marks K P scope site host (@converts)) X Y H V arrow a v first second
    anchor left right bridge anchorMarked leftMarked anchorKeeps leftKeeps rightKeeps leftTriangle rightTriangle

private abbrev readback :=
  @SignatureNativeCheckedTorusGraphFractionReadback.assemble K P scope site host (@converts) X Y H V arrow a v first second
    left right anchor bridge leftMarked anchorMarked leftTriangle rightTriangle leftKeeps rightKeeps

private theorem retainsRoof :
    (prepared site host converts arrow first second anchor left right bridge anchorMarked leftMarked
      anchorKeeps leftKeeps rightKeeps leftTriangle rightTriangle).roof =
    (readback site host converts arrow first second anchor left right bridge anchorMarked leftMarked
      leftKeeps rightKeeps leftTriangle rightTriangle).roof := by
  subst a
  subst v
  rfl

end ExactRoof

variable {X Y : RecordedModel (D site host converts)} (f : RecordedArrow (D site host converts) X Y)
  (smallX : Small.{u} ((global site host converts).obj X).total)
  (smallY : Small.{u} ((global site host converts).obj Y).total)

private abbrev checks := @selected_packet K P scope site host (@converts) X Y f smallX smallY

/-- The actual selected anchor and actual selected completion vertex. -/
abbrev anchor := @anchorRecorded K P scope site host (@converts) X Y f smallX smallY

abbrev target := @vertex K P scope site host (@converts) X Y f smallX smallY (checks site host converts f smallX smallY)

private theorem anchor_keeps : tested site (geometricAnchor site host converts f smallX smallY) :=
  @SignatureNativeAttachmentAnchoredFactor.anchor_preserves K P site.input (shape site)
    ((global site host converts).obj X) ((global site host converts).obj Y)
    (physical site host converts f) smallX smallY (anchorName site host converts f smallX smallY)
    (anchorName_reads site host converts f smallX smallY)

private abbrev anchorFound := @anchor_exact K P scope site host (@converts) X Y f smallX smallY

private abbrev targetFound :=
  (selected_reads site host converts (factorGeometry site host converts f smallX smallY)
    (checks site host converts f smallX smallY)).symm

private abbrev prepare :=
  @prepared K P scope site host (@converts) X Y (anchor site host converts f smallX smallY)
    (target site host converts f smallX smallY) f (anchorGeometry site host converts f smallX smallY)
    (factorGeometry site host converts f smallX smallY) (anchorFound site host converts f smallX smallY)
    (targetFound site host converts f smallX smallY)

/-- The actual pre-quotient zigzag for the original strict arrow, with
    both marked and Kan-preserving left legs. -/
abbrev result :=
  (prepare site host converts f smallX smallY) (geometricAnchor site host converts f smallX smallY)
    (geometricLeft site host converts f smallX smallY) (geometricRight site host converts f smallX smallY)
    (geometricInto site host converts f smallX smallY) (anchor_mark site host converts f smallX smallY)
    (left_mark site host converts f smallX smallY) (anchor_keeps site host converts f smallX smallY)
    (left_chosen site host converts f smallX smallY) (right_chosen site host converts f smallX smallY)
    (left_triangle site host converts f smallX smallY) (right_triangle site host converts f smallX smallY)

/-- The preserving roof is exactly the one already used for the original
    recorded fraction theorem. -/
abbrev roof_reads :=
  @retainsRoof K P scope site host (@converts) X Y (anchor site host converts f smallX smallY)
    (target site host converts f smallX smallY) f (anchorGeometry site host converts f smallX smallY)
    (factorGeometry site host converts f smallX smallY) (anchorFound site host converts f smallX smallY)
    (targetFound site host converts f smallX smallY)
    (geometricAnchor site host converts f smallX smallY) (geometricLeft site host converts f smallX smallY)
    (geometricRight site host converts f smallX smallY) (geometricInto site host converts f smallX smallY)
    (anchor_mark site host converts f smallX smallY) (left_mark site host converts f smallX smallY)
    (anchor_keeps site host converts f smallX smallY) (left_chosen site host converts f smallX smallY)
    (right_chosen site host converts f smallX smallY) (left_triangle site host converts f smallX smallY)
    (right_triangle site host converts f smallX smallY)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphSquares
