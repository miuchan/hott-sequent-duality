import CubicalSignatureNativeCheckedTorusPreservingRelativeCotensor
import CubicalSignatureNativeSmallAttachmentCotensorRestrictionAlgebra
import CubicalSignatureRankedArrowChart
import CubicalSignatureRankedRoofComparison

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRankedRoofComparison

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusSelectedCotensor (selected_reads)
open SignatureNativeCheckedTorusPreservingCategory (preserving marked forget)
open SignatureNativeCheckedTorusPreservingCotensor (power constant constant_reads cotensorFunctor map_reads map_marked)
open SignatureNativeCheckedTorusPreservingHypercovers (hypercovers)
open SignatureNativeCheckedTorusRecordedPreserves (Preserves)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Model Arrow category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureLocalizedRoofRefinements (StrictLift)
open SignatureRankedArrowCalculus (Chart Cotensor Restriction RestrictionChart)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection
open RoofLocalization (Functor)

universe u v w

noncomputable section

private theorem cast_keeps {C : SortCategory.{v,w}} (keeps : ∀ {A B}, C.Hom A B → Prop)
    {A B X Y : C.Obj} (source : A = X) (target : B = Y) {arrow : C.Hom A B} (witness : keeps arrow) :
    keeps (MarkedComma.castArrow source target arrow) := by
  cases source
  cases target
  exact witness

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host) (rank : Nat)

attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.global
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureNativeCheckedTorusRecordedArrows.models SignatureNativeSmallAttachmentModels.category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private abbrev S := preserving site host converts
private abbrev attached := attachment site.input Globular.{u}
private abbrev G := category (attached site)
private abbrev recordedView := @global K P scope site host (@converts)
private abbrev view := (forget site host converts).comp (recordedView site host converts)
private abbrev strict := @SignatureNativeCheckedTorusFifthFull.recordedLift K P scope site host (@converts)
private abbrev nativePower := cotensorFunctor site host converts rank
private abbrev ambient := SignatureNativeSmallAttachmentCotensor.cotensorAlgebra (attached site) rank

variable (X : (S site host converts).Obj)

private abbrev reads := (@selected_reads K P scope site host (@converts) X rank).symm

private abbrev twice :=
  (congrArg (ambient site rank).power.obj (reads site host converts rank X)).trans
    (reads site host converts rank ((nativePower site host converts rank).obj X))

private abbrev raw := SignatureNativeSmallAttachmentCotensor.diagonal (attached site) rank ((view site host converts).obj X)

private abbrev named := MarkedComma.castArrow (A := G site) (twice site host converts rank X)
  (reads site host converts rank X) (raw site host converts rank X)

private abbrev retained := (strict site host converts).lift (named site host converts rank X)

private abbrev retained_reads := (strict site host converts).reads (named site host converts rank X)

private def keeps {A B : Model (attached site)} (arrow : Arrow A B) : Prop :=
  arrow.display.value.Preserves A.family.kan B.family.kan

private theorem retained_keeps : Preserves site host converts (retained site host converts rank X) :=
  (congrArg (@keeps K P scope site _ _) (retained_reads site host converts rank X)).mpr
    (@cast_keeps (G site) (@keeps K P scope site) _ _ _ _ (twice site host converts rank X)
      (reads site host converts rank X) (raw site host converts rank X)
      (SignatureNativeSmallAttachmentCotensor.diagonal_kan (attached site) rank ((view site host converts).obj X)))

/-- The diagonal of two whole rank blocks is an actual preserving
    recorded arrow between the actual selected cotensors. -/
def diagonal : (S site host converts).Hom ((nativePower site host converts rank).obj ((nativePower site host converts rank).obj X))
    ((nativePower site host converts rank).obj X) :=
  ⟨retained site host converts rank X, retained_keeps site host converts rank X⟩

private def chart : Chart (view site host converts) (ambient site rank) (nativePower site host converts rank) where
  reads := reads site host converts rank
  constant := constant site host converts rank
  diagonal := diagonal site host converts rank
  map_reads := @map_reads K P scope site host (@converts) rank
  constant_reads := constant_reads site host converts rank
  diagonal_reads := retained_reads site host converts rank

private theorem reflect {X Y : (S site host converts).Obj} : Function.Injective (@(view site host converts).map X Y) := by
  intro f g same
  apply Subtype.ext
  exact ((strict site host converts).recovers f.val).symm.trans
    ((congrArg (strict site host converts).lift same).trans ((strict site host converts).recovers g.val))

/-- The actual selected finite cube cotensor has strict diagonal and
    unit laws in the preserving-recorded model category. -/
abbrev algebra :=
  @SignatureRankedArrowCalculus.Chart.algebra (S site host converts) (G site) (view site host converts) (ambient site rank)
    (nativePower site host converts rank) (chart site host converts rank) (@reflect K P scope site host (@converts))

private abbrev marks := @marked K P scope site host (@converts)
private abbrev system := @hypercovers K P scope site host (@converts)
private abbrev preserved := @map_marked K P scope site host (@converts) rank

/-- The actual category of marked roofs with rank-parametrized right
    legs and rank-parametrized preserving refinements. -/
abbrev ranked :=
  @SignatureRankedRoofComparison.category (S site host converts) (algebra site host converts rank)
    (@marks K P scope site host (@converts))

abbrev ordinary :=
  fun X Y => OperationalHypercovers.Cocycle.category (@marks K P scope site host (@converts))
    X ((nativePower site host converts rank).obj Y)

abbrev includeOrdinary :=
  @SignatureRankedRoofComparison.includeOrdinary (S site host converts) (algebra site host converts rank)
    (@marks K P scope site host (@converts))

/-- Use the actual marked relative cotensor, in the same preserving
    recorded category, to turn a parametrized refinement into a strict one. -/
abbrev replacement :=
  @SignatureRankedRoofComparison.replacement (S site host converts) (algebra site host converts rank)
    (@marks K P scope site host (@converts)) (system site host converts) (@preserved K P scope site host (@converts) rank)

abbrev evaluation :=
  @SignatureRankedRoofComparison.evaluation (S site host converts) (algebra site host converts rank)
    (@marks K P scope site host (@converts)) (system site host converts) (@preserved K P scope site host (@converts) rank)

abbrev constants :=
  @SignatureRankedRoofComparison.constant (S site host converts) (algebra site host converts rank)
    (@marks K P scope site host (@converts)) (system site host converts) (@preserved K P scope site host (@converts) rank)

/-- The replacement has exactly the checker-selected componentwise
    relative cotensor apex, with the existing inherited left mark. -/
theorem replacement_apex {X Y : (S site host converts).Obj} (roof : (ranked site host converts rank X Y).Obj) :
    ((replacement site host converts rank X Y).obj roof).apex =
      (SignatureNativeCheckedTorusPreservingRelativeCotensor.pullback site host converts rank roof.left roof.cover).apex := rfl

abbrev rankedHomotopy :=
  @SignatureRankedRoofComparison.simplicialEvaluation (S site host converts) (algebra site host converts rank)
    (@marks K P scope site host (@converts)) (system site host converts) (@preserved K P scope site host (@converts) rank)

abbrev ordinaryHomotopy :=
  @SignatureRankedRoofComparison.simplicialConstant (S site host converts) (algebra site host converts rank)
    (@marks K P scope site host (@converts)) (system site host converts) (@preserved K P scope site host (@converts) rank)

section RankChange

variable {sourceRank targetRank : Nat} (sub : CubeSub sourceRank targetRank)

private def geometricSubstitution : Restriction (ambient site sourceRank) (ambient site targetRank) where
  component X := SignatureNativeSmallAttachmentCotensor.restrict (attached site) X sub
  natural f := SignatureNativeSmallAttachmentCotensor.restriction_natural (attached site) sub f
  constant X := SignatureNativeSmallAttachmentCotensor.restriction_constant (attached site) sub X
  diagonal X := SignatureNativeSmallAttachmentCotensor.restriction_diagonal (attached site) sub X

private abbrev rawRestriction (X : (S site host converts).Obj) :=
  SignatureNativeSmallAttachmentCotensor.restrict (attached site) ((view site host converts).obj X) sub

private abbrev namedRestriction (X : (S site host converts).Obj) :=
  MarkedComma.castArrow (A := G site) (reads site host converts sourceRank X) (reads site host converts targetRank X)
    (rawRestriction site host converts sub X)

private abbrev retainedRestriction (X : (S site host converts).Obj) :=
  (strict site host converts).lift (namedRestriction site host converts sub X)

private abbrev restriction_reads (X : (S site host converts).Obj) :=
  (strict site host converts).reads (namedRestriction site host converts sub X)

private theorem restriction_keeps (X : (S site host converts).Obj) :
    Preserves site host converts (retainedRestriction site host converts sub X) :=
  (congrArg (@keeps K P scope site _ _) (restriction_reads site host converts sub X)).mpr
    (@cast_keeps (G site) (@keeps K P scope site) _ _ _ _ (reads site host converts sourceRank X)
      (reads site host converts targetRank X) (rawRestriction site host converts sub X)
      (SignatureNativeSmallAttachmentCotensor.restrict_kan (attached site) ((view site host converts).obj X) sub))

/-- Substitutions of any two cube ranks give real preserving recorded arrows. -/
def restrictionArrow (X : (S site host converts).Obj) :
    (S site host converts).Hom ((nativePower site host converts sourceRank).obj X)
      ((nativePower site host converts targetRank).obj X) :=
  ⟨retainedRestriction site host converts sub X, restriction_keeps site host converts sub X⟩

private def restrictionChart : RestrictionChart (chart site host converts sourceRank)
    (chart site host converts targetRank) (geometricSubstitution site sub) where
  component := restrictionArrow site host converts sub
  reads := restriction_reads site host converts sub

/-- The actual restriction commutes with arbitrary preserving arrows,
    the constant units, and diagonal composition at the two ranks. -/
abbrev rankSubstitution :=
  @SignatureRankedArrowCalculus.RestrictionChart.substitution (S site host converts) (G site) (view site host converts)
    (ambient site sourceRank) (ambient site targetRank) (nativePower site host converts sourceRank)
    (nativePower site host converts targetRank) (chart site host converts sourceRank) (chart site host converts targetRank)
    (geometricSubstitution site sub) (restrictionChart site host converts sub) (@reflect K P scope site host (@converts))

abbrev restrictRanked :=
  @SignatureRankedRoofComparison.restrictRanked (S site host converts) (algebra site host converts sourceRank)
    (@marks K P scope site host (@converts)) (algebra site host converts targetRank) (rankSubstitution site host converts sub)

abbrev restrictOrdinary :=
  @SignatureRankedRoofComparison.restrictOrdinary (S site host converts) (algebra site host converts sourceRank)
    (@marks K P scope site host (@converts)) (algebra site host converts targetRank) (rankSubstitution site host converts sub)

/-- Naturality of the full roof replacement under a change of cube rank,
    by strict maps of the original preserving relative pullbacks. -/
abbrev replacementRestriction :=
  @SignatureRankedRoofComparison.replacementRestriction (S site host converts) (algebra site host converts sourceRank)
    (@marks K P scope site host (@converts)) (system site host converts) (@preserved K P scope site host (@converts) sourceRank)
    (algebra site host converts targetRank) (rankSubstitution site host converts sub) (@preserved K P scope site host (@converts) targetRank)

abbrev roofRestrictionHomotopy (X Y : (S site host converts).Obj) :=
  RoofNerves.Nerve.transformationHomotopy (replacementRestriction site host converts sub X Y)

abbrev evaluationRestriction {X Y : (S site host converts).Obj} :=
  @SignatureRankedRoofComparison.evaluationRestriction (S site host converts) (algebra site host converts sourceRank)
    (@marks K P scope site host (@converts)) X Y (system site host converts) (@preserved K P scope site host (@converts) sourceRank)
    (algebra site host converts targetRank) (rankSubstitution site host converts sub) (@preserved K P scope site host (@converts) targetRank)

abbrev constantRestriction {X Y : (S site host converts).Obj} :=
  @SignatureRankedRoofComparison.constantRestriction (S site host converts) (algebra site host converts sourceRank)
    (@marks K P scope site host (@converts)) X Y (system site host converts) (@preserved K P scope site host (@converts) sourceRank)
    (algebra site host converts targetRank) (rankSubstitution site host converts sub) (@preserved K P scope site host (@converts) targetRank)

end RankChange

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRankedRoofComparison
