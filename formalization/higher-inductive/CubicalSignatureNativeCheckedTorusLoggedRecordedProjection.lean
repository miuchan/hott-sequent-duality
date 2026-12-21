import CubicalSignatureNativeCheckedTorusLoggedSelected
import CubicalSignatureNativeCheckedTorusLoggedMarked
import CubicalSignatureNativeCheckedTorusRecordedFull

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusLoggedRecordedProjection

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow)
open SignatureNativeCheckedTorusRecordedArrows.Native (recorded RecordedMarked)
open SignatureNativeCheckedTorusRecordedGlobal (global object mark_agrees)
open SignatureNativeCheckedTorusLoggedGeometry (src)
open SignatureNativeCheckedTorusLoggedSelected (cover cover_reads)
open SignatureNativeCheckedTorusLoggedMarked (project project_marked)
open SignatureNativeCheckedTorusRecordedFull (lift lift_reads)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked category)
open SignatureNativeTorusRecordedModels (Globular)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection

universe u

noncomputable section

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

private theorem cast_marked {K : Context.{u}} {P : Prefix K}
    {scope : SignatureNativePrefixExpressions.Shape P.paths}
    {cell : Context.{u}} {A B C : Model (attachment scope cell)}
    (same : A = B) (f : Arrow A C) (marked : Marked (attachment scope cell) f) :
    Marked (attachment scope cell)
      (MarkedComma.castArrow (A := category (attachment scope cell)) same rfl f) := by
  cases same
  exact marked

section RecordMark

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)
  {A B' : (recorded site host converts).Obj}
  (arrow : Arrow ((global site host converts).obj A) ((global site host converts).obj B'))

private theorem mark_lift (chosen : Marked (attachment site.input Globular.{u}) arrow) :
    RecordedMarked site host converts (@lift B P scope site host (@converts) A B' arrow) :=
  (@mark_agrees B P scope site host (@converts) A B' (@lift B P scope site host (@converts) A B' arrow)).mp
    ((@lift_reads B P scope site host (@converts) A B' arrow).symm ▸ chosen)

end RecordMark

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)
  (X : RecordedModel (@diagram K P scope site host converts))
  (size : Small.{u} (src site host converts X).scope.total) (small : Small.{u} (src site host converts X).E)

private abbrev view := @global K P scope site host (@converts)

private abbrev logged := cover site host converts X size small
private abbrev source := @object K P scope site host (@converts) (logged site host converts X size small)
private abbrev target := @object K P scope site host (@converts) X

/-- The geometric marked projection from the actual rendered native
    logged record, with its exact previously verified whole name. -/
def geometric : Arrow (source site host converts X size small) (target site host converts X) :=
  MarkedComma.castArrow (A := category (attachment site.input Globular.{u}))
    (cover_reads site host converts X size small).symm rfl (project site host converts X size small)

theorem geometric_marked : Marked (attachment site.input Globular.{u}) (geometric site host converts X size small) :=
  cast_marked (cover_reads site host converts X size small).symm (project site host converts X size small)
    (project_marked site host converts X size small)

/-- The protected cover projects by an actual native recorded arrow,
    not only by its raw geometric counterpart. -/
abbrev projection : RecordedArrow (@diagram K P scope site host converts) (logged site host converts X size small) X :=
  @lift K P scope site host (@converts) (logged site host converts X size small) X
    (geometric site host converts X size small)

abbrev projection_reads := @lift_reads K P scope site host (@converts) (logged site host converts X size small) X
  (geometric site host converts X size small)

/-- The protected native recorded cover remains marked over the original
    record. -/
abbrev projection_marked := @mark_lift K P scope site host (@converts) (logged site host converts X size small) X
  (geometric site host converts X size small) (geometric_marked site host converts X size small)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusLoggedRecordedProjection
