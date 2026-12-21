import CubicalSignatureMarkedRoofTargetChange
import CubicalSignatureNativeCheckedTorusRankedRoofComparison
import CubicalSignatureNativeSmallAttachmentCotensorVertexMarks
import CubicalSignatureNativeSmallAttachmentCotensorKan
import CubicalSignatureLocalizationTransformations

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusPreservingVertexRoofs

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusRecordedGlobal (global mark_agrees)
open SignatureNativeCheckedTorusSelectedCotensor (selected_reads)
open SignatureNativeCheckedTorusPreservingCategory (preserving marked)
open SignatureNativeCheckedTorusPreservingCotensor (power)
open SignatureNativeCheckedTorusPreservingHypercovers (hypercovers)
open SignatureNativeCheckedTorusRecordedPreserves (Preserves)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Model Arrow category)
open SignatureNativeSmallAttachmentProducts (attachment)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection
open RoofNerves

universe u v w

noncomputable section

private theorem retainProp {C : SortCategory.{v,w}} (property : ∀ {A B}, C.Hom A B → Prop)
    {A B X Y : C.Obj} (source : A = X) (target : B = Y) {arrow : C.Hom A B} (witness : property arrow) :
    property (MarkedComma.castArrow source target arrow) := by
  cases source
  cases target
  exact witness

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.global
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureNativeCheckedTorusRecordedArrows.models SignatureNativeSmallAttachmentModels.category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev S := preserving site host converts
private abbrev attached := attachment site.input Globular.{u}
private abbrev G := category (attached site)
private abbrev view := @global K P scope site host (@converts)
private abbrev strict := @SignatureNativeCheckedTorusFifthFull.recordedLift K P scope site host (@converts)
private abbrev marks := @marked K P scope site host (@converts)
private abbrev system := @hypercovers K P scope site host (@converts)

variable (Y : (S site host converts).Obj) {rank : Nat} (vertex : CubeSub rank 0)

private abbrev shapeRead := (@selected_reads K P scope site host (@converts) Y rank).symm

private abbrev value := SignatureNativeSmallAttachmentCotensor.evaluate (attached site) ((view site host converts).obj Y) vertex

private abbrev rendered := MarkedComma.castArrow (A := G site) (shapeRead site host converts Y (rank := rank)) rfl
  (value site host converts Y vertex)

private abbrev retained := (strict site host converts).lift (rendered site host converts Y vertex)

private abbrev reads := (strict site host converts).reads (rendered site host converts Y vertex)

private def chosenKan {A B : Model (attached site)} (f : Arrow A B) : Prop :=
  f.display.value.Preserves A.family.kan B.family.kan

private theorem kept : Preserves site host converts (retained site host converts Y vertex) :=
  (congrArg (@chosenKan K P scope site _ _) (reads site host converts Y vertex)).mpr
    (@retainProp (G site) (@chosenKan K P scope site) _ _ _ _ (shapeRead site host converts Y (rank := rank)) rfl
      (value site host converts Y vertex)
      (SignatureNativeSmallAttachmentCotensor.evaluate_kan (attached site) ((view site host converts).obj Y) vertex))

/-- Evaluation at a vertex is an actual chosen-Kan-preserving recorded arrow. -/
def evaluate : (S site host converts).Hom (power site host converts rank Y) Y :=
  ⟨retained site host converts Y vertex, kept site host converts Y vertex⟩

abbrev evaluate_reads := reads site host converts Y vertex

/-- Its mark is the inherited original matching mark, transported along the exact chart. -/
theorem evaluate_marked : marked site host converts (evaluate site host converts Y vertex) :=
  (mark_agrees site host converts (retained site host converts Y vertex)).mp
    ((congrArg (@SignatureNativeSmallAttachmentModels.Marked K P site.input (attached site) _ _)
        (reads site host converts Y vertex)).mpr
      (@retainProp (G site) (@SignatureNativeSmallAttachmentModels.Marked K P site.input (attached site)) _ _ _ _
        (shapeRead site host converts Y (rank := rank)) rfl (value site host converts Y vertex)
        (SignatureNativeSmallAttachmentCotensor.evaluate_marked (attached site) ((view site host converts).obj Y) vertex)))

variable (X : (S site host converts).Obj)

abbrev postVertex :=
  @SignatureMarkedRoofTargetChange.post (S site host converts) (@marks K P scope site host (@converts))
    (power site host converts rank Y) Y X (evaluate site host converts Y vertex)

abbrev pullVertex :=
  @SignatureMarkedRoofTargetChange.pull (S site host converts) (@marks K P scope site host (@converts))
    (system site host converts) (power site host converts rank Y) Y (evaluate site host converts Y vertex)
    (evaluate_marked site host converts Y vertex) X

abbrev vertexUnit :=
  @SignatureMarkedRoofTargetChange.unit (S site host converts) (@marks K P scope site host (@converts))
    (system site host converts) (power site host converts rank Y) Y (evaluate site host converts Y vertex)
    (evaluate_marked site host converts Y vertex) X

abbrev vertexCounit :=
  @SignatureMarkedRoofTargetChange.counit (S site host converts) (@marks K P scope site host (@converts))
    (system site host converts) (power site host converts rank Y) Y (evaluate site host converts Y vertex)
    (evaluate_marked site host converts Y vertex) X

abbrev vertexSourceHomotopy := Nerve.transformationHomotopy (vertexUnit site host converts Y vertex X)

abbrev vertexTargetHomotopy := Nerve.transformationHomotopy (vertexCounit site host converts Y vertex X)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusPreservingVertexRoofs
