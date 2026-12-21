import CubicalSignatureNativeAttachmentComponentwisePullback
import CubicalSignatureNativePullbackDescent
import CubicalSignatureNativeCheckedTorusRecordedPreserves
import CubicalSignatureNativeCheckedTorusFifthFull
import CubicalSignatureNativeCheckedTorusSelectedName

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusPreservingPullback

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow)
open SignatureNativeCheckedTorusRecordedArrows.Native (recorded RecordedMarked)
open SignatureNativeCheckedTorusRecordedGlobal (global mark_agrees)
open SignatureNativeCheckedTorusFifthFull (recordedLift)
open SignatureNativeCheckedTorusRecordedPreserves (Preserves)
open SignatureNativeCheckedTorusSelectedName (ChecksJ selected selected_reads)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Pullback)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.global
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureNativeCheckedTorusRecordedArrows.models SignatureNativeSmallAttachmentModels.category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

private abbrev D := @diagram K P scope site host (@converts)
private abbrev view := @global K P scope site host (@converts)
private abbrev attached := attachment site.input Globular.{u}

variable {X Y Z : RecordedModel (D site host converts)}
  (a : RecordedArrow (D site host converts) X Z) (b : RecordedArrow (D site host converts) Y Z)
  (first : Preserves site host converts a) (next : Preserves site host converts b)
  (mark : RecordedMarked site host converts b)

private abbrev firstMap := (view site host converts).map a
private abbrev nextMap := (view site host converts).map b
private abbrev geometricMark := (mark_agrees site host converts b).mpr mark
private abbrev old := P.markedPullback (firstMap site host converts a).old (nextMap site host converts b).old
  (geometricMark site host converts b mark).1
private abbrev uniform := Classical.choice (geometricMark site host converts b mark).2
private abbrev matching := (uniform site host converts b mark).kan

/-- The actual attachment pullback with both componentwise Kan operations. -/
abbrev geometric :=
  @SignatureNativeAttachmentComponentwisePullback.pullback K P site.input (attached site)
    ((view site host converts).obj X) ((view site host converts).obj Y) ((view site host converts).obj Z)
    (firstMap site host converts a) (nextMap site host converts b)
    (old site host converts a b mark).val.cone (matching site host converts b mark) first next

abbrev geometric_left_keeps :=
  @SignatureNativeAttachmentComponentwisePullback.left_keeps K P site.input (attached site)
    ((view site host converts).obj X) ((view site host converts).obj Y) ((view site host converts).obj Z)
    (firstMap site host converts a) (nextMap site host converts b)
    (old site host converts a b mark).val.cone (matching site host converts b mark) first next

abbrev geometric_right_keeps :=
  @SignatureNativeAttachmentComponentwisePullback.right_keeps K P site.input (attached site)
    ((view site host converts).obj X) ((view site host converts).obj Y) ((view site host converts).obj Z)
    (firstMap site host converts a) (nextMap site host converts b)
    (old site host converts a b mark).val.cone (matching site host converts b mark) first next

abbrev geometric_joint :=
  @SignatureNativeAttachmentComponentwisePullback.relative_joint K P site.input (attached site)
    ((view site host converts).obj X) ((view site host converts).obj Y) ((view site host converts).obj Z)
    (firstMap site host converts a) (nextMap site host converts b)
    (old site host converts a b mark).val.cone (matching site host converts b mark) first next

abbrev geometric_left_marked :=
  @SignatureNativeAttachmentComponentwisePullback.left_marked K P site.input (attached site)
    ((view site host converts).obj X) ((view site host converts).obj Y) ((view site host converts).obj Z)
    (firstMap site host converts a) (nextMap site host converts b)
    (old site host converts a b mark).val.cone (matching site host converts b mark) first next
    (old site host converts a b mark).property (uniform site host converts b mark)

variable (checked : ChecksJ site host converts (geometric site host converts a b first next mark).apex)

private abbrev chosen := selected site host converts (geometric site host converts a b first next mark).apex checked

private abbrev exactApex := (selected_reads site host converts
  (geometric site host converts a b first next mark).apex checked).symm

/-- Lift the same geometric pullback to the strict recorded category. -/
abbrev recordedPullback :=
  @SignatureNativePullbackDescent.pullback (recorded site host converts) (category (attached site))
    (view site host converts) (recordedLift site host converts) X Y Z a b
    (geometric site host converts a b first next mark) (chosen site host converts a b first next mark checked)
    (exactApex site host converts a b first next mark checked)

private def preservesOnDisplay {A B : Model (attached site)} (f : Arrow A B) : Prop :=
  f.display.value.Preserves A.family.kan B.family.kan

abbrev left_keeps :=
  @SignatureNativePullbackDescent.left_property (recorded site host converts) (category (attached site))
    (view site host converts) (recordedLift site host converts) X Y Z a b
    (geometric site host converts a b first next mark) (chosen site host converts a b first next mark checked)
    (exactApex site host converts a b first next mark checked)
    (@preservesOnDisplay K P scope site) (geometric_left_keeps site host converts a b first next mark)

abbrev right_keeps :=
  @SignatureNativePullbackDescent.right_property (recorded site host converts) (category (attached site))
    (view site host converts) (recordedLift site host converts) X Y Z a b
    (geometric site host converts a b first next mark) (chosen site host converts a b first next mark checked)
    (exactApex site host converts a b first next mark checked)
    (@preservesOnDisplay K P scope site) (geometric_right_keeps site host converts a b first next mark)

private abbrev both := recordedPullback site host converts a b first next mark checked

abbrev left_marked :=
  (mark_agrees site host converts (both site host converts a b first next mark checked).left).mp
    (@SignatureNativePullbackDescent.left_property (recorded site host converts) (category (attached site))
      (view site host converts) (recordedLift site host converts) X Y Z a b
      (geometric site host converts a b first next mark) (chosen site host converts a b first next mark checked)
      (exactApex site host converts a b first next mark checked)
      (@Marked K P site.input (attached site)) (geometric_left_marked site host converts a b first next mark))

variable {T : RecordedModel (D site host converts)}
  (p : RecordedArrow (D site host converts) T X) (q : RecordedArrow (D site host converts) T Y)
  (commutes : p.thenMap a = q.thenMap b)
  (keepP : Preserves site host converts p) (keepQ : Preserves site host converts q)

include commutes in
private theorem mapped_commutes :
    ((view site host converts).map p).thenDo (firstMap site host converts a) =
      ((view site host converts).map q).thenDo (nextMap site host converts b) :=
  ((view site host converts).map_comp p a).symm.trans
    ((congrArg (view site host converts).map commutes).trans ((view site host converts).map_comp q b))

private abbrev geom_lift_keeps :=
  @SignatureNativeAttachmentComponentwisePullback.lift_keeps K P site.input (attached site)
    ((view site host converts).obj X) ((view site host converts).obj Y) ((view site host converts).obj Z)
    (firstMap site host converts a) (nextMap site host converts b)
    (old site host converts a b mark).val.cone (matching site host converts b mark) first next
    ((view site host converts).obj T) ((view site host converts).map p) ((view site host converts).map q)
    (mapped_commutes site host converts a b p q commutes) keepP keepQ

/-- A universal comparison between chosen-preserving cones preserves
    the same ambient operations. -/
abbrev lift_keeps :=
  @SignatureNativePullbackDescent.lift_property (recorded site host converts) (category (attached site))
    (view site host converts) (recordedLift site host converts) X Y Z a b
    (geometric site host converts a b first next mark) (chosen site host converts a b first next mark checked)
    (exactApex site host converts a b first next mark checked) (@preservesOnDisplay K P scope site)
    T p q commutes (geom_lift_keeps site host converts a b first next mark p q commutes keepP keepQ)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusPreservingPullback
