import CubicalSignatureNativeCheckedTorusPreservingPullback
import CubicalSignatureNativeCheckedTorusPreservingCategory
import CubicalSignatureNativeCheckedTorusSelectedPullbackReflection

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusPreservingHypercovers

open SignatureNativeCheckedTorusPreservingPullback
  (geometric geometric_left_keeps geometric_right_keeps geometric_joint recordedPullback left_keeps right_keeps left_marked lift_keeps)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusFifthFull (recordedLift)
open SignatureNativeCheckedTorusSelectedName (selected selected_reads)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow)
open SignatureNativeCheckedTorusRecordedArrows.Native (recorded RecordedMarked)
open SignatureNativeCheckedTorusRecordedGlobal (global mark_agrees)
open SignatureNativeCheckedTorusRecordedPreserves (Preserves preserves_id preserves_comp)
open SignatureNativeCheckedTorusPreservingCategory (preserving marked forget)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open PrincipalMatching (SortCategory)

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

private abbrev checks :=
  @SignatureNativeCheckedTorusSelectedPullbackReflection.checks K P scope site host (@converts)
    (geometric site host converts a b first next mark).apex X Y
    (geometric site host converts a b first next mark).left (geometric site host converts a b first next mark).right
    (@geometric_left_keeps K P scope site host (@converts) X Y Z a b first next mark)
    (@geometric_right_keeps K P scope site host (@converts) X Y Z a b first next mark)
    (@geometric_joint K P scope site host (@converts) X Y Z a b first next mark)

private abbrev chosenOperations := @Preserves K P scope site host (@converts)
private abbrev identityPreserves := @preserves_id K P scope site host (@converts)
private abbrev compositionPreserves := @preserves_comp K P scope site host (@converts)


variable {A B C : (preserving site host converts).Obj}
  (f : (preserving site host converts).Hom A C) (g : (preserving site host converts).Hom B C)
  (covered : marked site host converts g)

private abbrev namedChecks := checks site host converts f.val g.val f.property g.property covered
private abbrev chosenCone := recordedPullback site host converts f.val g.val f.property g.property covered
  (namedChecks site host converts f g covered)

/-- The chosen preserving cone has this same apex and projections in
    the full recorded category, where its universal lift accepts every strict arrow. -/
abbrev fullRecordedPullback := chosenCone site host converts f g covered

/-- The componentwise geometric pullback is an actual strict pullback
    in the category of preserving recorded arrows. -/
abbrev preservingPullback :=
  @SignatureNativePullbackDescent.restrictPullback (recorded site host converts)
    (chosenOperations site host converts) (identityPreserves site host converts) (compositionPreserves site host converts)
    A B C f g (chosenCone site host converts f g covered)
    (left_keeps site host converts f.val g.val f.property g.property covered (namedChecks site host converts f g covered))
    (right_keeps site host converts f.val g.val f.property g.property covered (namedChecks site host converts f g covered))
    (fun {_} p q same keepP keepQ => lift_keeps site host converts f.val g.val f.property g.property covered
      (namedChecks site host converts f g covered) p q same keepP keepQ)

abbrev left_preserving_marked := left_marked site host converts f.val g.val f.property g.property covered
  (namedChecks site host converts f g covered)

/-- The inherited marks define a hypercover system on the preserving
    selected category. -/
abbrev hypercovers :=
  @SignatureNativePullbackDescent.hypercovers (preserving site host converts) (category (attached site))
    ((forget site host converts).comp (view site host converts))
    (@marked K P scope site host (@converts)) (@Marked K P site.input (attached site))
    (SignatureNativeSmallAttachmentHypercovers.hypercovers (attached site))
    (fun {_ _} f => mark_agrees site host converts f.val)
    (fun {_ _ _} f g covered => ⟨preservingPullback site host converts f g covered,
      left_preserving_marked site host converts f g covered⟩)

private abbrev literalCone := geometric site host converts f.val g.val f.property g.property covered
private abbrev selectedApex := selected site host converts (literalCone site host converts f g covered).apex
  (namedChecks site host converts f g covered)

/-- The canonical preserving base change renders the same geometric apex. -/
abbrev apex_reads := selected_reads site host converts (literalCone site host converts f g covered).apex
  (namedChecks site host converts f g covered)

/-- The left projection renders the same geometric leg after the apex identification. -/
abbrev left_reads :=
  @SignatureNativePullbackDescent.left_reads (recorded site host converts) (category (attached site))
    (view site host converts) (recordedLift site host converts) A B C f.val g.val
    (literalCone site host converts f g covered) (selectedApex site host converts f g covered)
    (apex_reads site host converts f g covered).symm

abbrev right_reads :=
  @SignatureNativePullbackDescent.right_reads (recorded site host converts) (category (attached site))
    (view site host converts) (recordedLift site host converts) A B C f.val g.val
    (literalCone site host converts f g covered) (selectedApex site host converts f g covered)
    (apex_reads site host converts f g covered).symm

abbrev lift_reads {T : (preserving site host converts).Obj}
    (p : (preserving site host converts).Hom T A) (q : (preserving site host converts).Hom T B)
    (same : (preserving site host converts).thenDo p f = (preserving site host converts).thenDo q g) :=
  @SignatureNativePullbackDescent.lift_reads (recorded site host converts) (category (attached site))
    (view site host converts) (recordedLift site host converts) A B C f.val g.val
    (literalCone site host converts f g covered) (selectedApex site host converts f g covered)
    (apex_reads site host converts f g covered).symm T p.val q.val (congrArg Subtype.val same)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusPreservingHypercovers
