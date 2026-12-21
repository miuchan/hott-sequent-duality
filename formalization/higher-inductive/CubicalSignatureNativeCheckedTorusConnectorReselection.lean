import CubicalSignatureNativeCheckedTorusJointReplacement
import CubicalSignatureNativeJointRefinementConnector

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusConnectorReselection

open SignatureIdentityCompiler (Context)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open SignatureNativeCheckedTorusFifthStrict (Diagram)
open SignatureNativeCheckedTorusHornReplacement (Original Q atQ)
open SignatureNativeCheckedTorusRecordedGuard (horns seedIn)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow PreservesHorns)
open SignatureNativeCheckedTorusJointReplacement
  (Compatible roofApex liftLeft liftRight liftLeft_old liftRight_old)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeTorusHornAttachment (FilledWedge)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open SignatureNativeJointMappingPathFactorization (Apex forget Pair pairIndex pairLeft pairRight originalJoint)
open SignatureNativeJointRefinementConnector (left right restrictedJointKan restricted_named_eq)

universe u x y

noncomputable section

variable {C : SortCategory.{x,y}} (D : Diagram.{u,x,y} C) {old : C.Obj}
  {X Y : RecordedModel D} (f : C.Hom old X.old) (g : C.Hom old Y.old)
  {E₀ E₁ P₀ P₁ : Context.{u}} {over₀ : Map E₀ P₀} {over₁ : Map E₁ P₁}
  {pairChange : Map P₀ P₁} (step : FamilyMap over₀ over₁ pairChange)

/-- Exact charts for the reified connector and its two named target
    apices. The index (P₀) already identifies the images at the original
    fixed endpoints of the two roofs. -/
structure Chart where
  source : Iso (Apex step) (D.object old).E
  first : Iso E₀ (D.object X.old).E
  next : Iso E₁ (D.object Y.old).E
  arity : Map P₀ (Q (D.object old))
  arity_reads : source.backward.thenMap (((forget step).thenMap over₀).thenMap arity) = (D.object old).projection
  first_reads : source.backward.thenMap ((left step).value.thenMap first.forward) = (D.family f).value
  next_reads : source.backward.thenMap ((right step).value.thenMap next.forward) = (D.family g).value

variable (chart : Chart D f g step)

abbrev Matching := Pair (leftBase := Map.identityMap P₀) (rightBase := pairChange) (leftOver := over₀) (rightOver := over₁)

abbrev matchMap : Map (D.object old).E (Matching (over₀ := over₀) (over₁ := over₁) (pairChange := pairChange)) :=
  chart.source.over (originalJoint (left step) (right step))

def matchKan (kan₁ : Kan Cofibrations.original over₁) : Kan Cofibrations.original (matchMap D f g step chart) :=
  (chart.source.backwardLift (originalJoint (left step) (right step))).liftKan (restrictedJointKan step kan₁)

abbrev parameters :
    Map (Matching (over₀ := over₀) (over₁ := over₁) (pairChange := pairChange)) (Q (D.object old)) :=
  (pairIndex (leftBase := Map.identityMap P₀) (rightBase := pairChange) (leftOver := over₀) (rightOver := over₁)).thenMap chart.arity

theorem parameters_reads : (matchMap D f g step chart).thenMap (parameters D f g step chart) = (D.object old).projection :=
  chart.arity_reads

abbrev firstValue :=
  (pairLeft (leftBase := Map.identityMap P₀) (rightBase := pairChange) (leftOver := over₀) (rightOver := over₁)).value.thenMap chart.first.forward

abbrev nextValue :=
  (pairRight (leftBase := Map.identityMap P₀) (rightBase := pairChange) (leftOver := over₀) (rightOver := over₁)).value.thenMap chart.next.forward

theorem firstValue_reads : (matchMap D f g step chart).thenMap (firstValue D f g step chart) = (D.family f).value :=
  chart.first_reads

theorem nextValue_reads : (matchMap D f g step chart).thenMap (nextValue D f g step chart) = (D.family g).value :=
  chart.next_reads

variable (before : Original (D.object old))
  (firstName : before.map.value.thenMap (D.family f).value =
    (tensor (Map.identityMap Globular.{u}) (D.base f)).thenMap X.geometry.map.value)
  (nextName : before.map.value.thenMap (D.family g).value =
    (tensor (Map.identityMap Globular.{u}) (D.base g)).thenMap Y.geometry.map.value)
  (firstHorns : PreservesHorns (D.object old) (D.object X.old) (D.base f) (D.family f).value)
  (nextHorns : PreservesHorns (D.object old) (D.object Y.old) (D.base g) (D.family g).value)

private abbrev writtenBefore := (atQ (D.object old) seedIn).thenMap before.map.value

include firstName firstHorns in
private theorem first_here :
    ((horns (D.object old)).thenMap chart.source.backward).thenMap (left step).value =
      ((writtenBefore D before).thenMap chart.source.backward).thenMap (left step).value := by
  have same : (horns (D.object old)).thenMap (D.family f).value = (writtenBefore D before).thenMap (D.family f).value :=
    firstHorns.trans (((congrArg ((atQ (D.object old) seedIn).thenMap) firstName).trans
      (congrArg (tensor (Map.identityMap FilledWedge.{u}) (D.base f)).thenMap X.geometry.selected_seed)).symm)
  have withChart := (congrArg (horns (D.object old)).thenMap chart.first_reads).trans
    (same.trans (congrArg (writtenBefore D before).thenMap chart.first_reads).symm)
  apply Map.equal_of_apply_eq
  intro d point
  let a := (left step).value.apply (chart.source.backward.apply ((horns (D.object old)).apply point))
  let b := (left step).value.apply (chart.source.backward.apply ((writtenBefore D before).apply point))
  exact (chart.first.backward_forward a).symm.trans
    ((congrArg chart.first.backward.apply (congrArg (fun name => name.apply point) withChart)).trans (chart.first.backward_forward b))

include nextName nextHorns in
private theorem next_here :
    ((horns (D.object old)).thenMap chart.source.backward).thenMap (right step).value =
      ((writtenBefore D before).thenMap chart.source.backward).thenMap (right step).value := by
  have same : (horns (D.object old)).thenMap (D.family g).value = (writtenBefore D before).thenMap (D.family g).value :=
    nextHorns.trans (((congrArg ((atQ (D.object old) seedIn).thenMap) nextName).trans
      (congrArg (tensor (Map.identityMap FilledWedge.{u}) (D.base g)).thenMap Y.geometry.selected_seed)).symm)
  have withChart := (congrArg (horns (D.object old)).thenMap chart.next_reads).trans
    (same.trans (congrArg (writtenBefore D before).thenMap chart.next_reads).symm)
  apply Map.equal_of_apply_eq
  intro d point
  let a := (right step).value.apply (chart.source.backward.apply ((horns (D.object old)).apply point))
  let b := (right step).value.apply (chart.source.backward.apply ((writtenBefore D before).apply point))
  exact (chart.next.backward_forward a).symm.trans
    ((congrArg chart.next.backward.apply (congrArg (fun name => name.apply point) withChart)).trans (chart.next.backward_forward b))

include firstName nextName firstHorns nextHorns in
/-- Preserving both complete selected horns gives compatibility in
    the restricted matching target, including its fixed pair coordinate. -/
theorem compatible : Compatible (D.object old) before (matchMap D f g step chart) :=
  restricted_named_eq step ((horns (D.object old)).thenMap chart.source.backward)
    ((writtenBefore D before).thenMap chart.source.backward)
    (first_here D f g step chart before firstName firstHorns) (next_here D f g step chart before nextName nextHorns)

variable (kan₁ : Kan Cofibrations.original over₁)

private abbrev together := matchMap D f g step chart
private abbrev chosen := matchKan D f g step chart kan₁
private abbrev fits := compatible D f g step chart before firstName nextName firstHorns nextHorns

/-- Reselect the whole actual fifth name while both connector legs
    remain fixed. No Kan operation on the unrestricted pair is used. -/
abbrev selected :=
  roofApex D old before (together D f g step chart) (chosen D f g step chart kan₁)
    (fits D f g step chart before firstName nextName firstHorns nextHorns)
    (parameters D f g step chart) (parameters_reads D f g step chart)

abbrev toFirst :=
  liftLeft D old before X f (together D f g step chart) (chosen D f g step chart kan₁)
    (fits D f g step chart before firstName nextName firstHorns nextHorns)
    (parameters D f g step chart) (parameters_reads D f g step chart) (firstValue D f g step chart)
    (firstValue_reads D f g step chart) firstName

abbrev toNext :=
  liftRight D old before Y g (together D f g step chart) (chosen D f g step chart kan₁)
    (fits D f g step chart before firstName nextName firstHorns nextHorns)
    (parameters D f g step chart) (parameters_reads D f g step chart) (nextValue D f g step chart)
    (nextValue_reads D f g step chart) nextName

theorem toFirst_old : (toFirst D f g step chart before firstName nextName firstHorns nextHorns kan₁).old = f := rfl

theorem toNext_old : (toNext D f g step chart before firstName nextName firstHorns nextHorns kan₁).old = g := rfl

/-- Every exact equality of composites toward a fixed selected
    endpoint is retained by the reselected connector. -/
theorem fixed_composite {Z : RecordedModel D} (first : RecordedArrow D X Z) (next : RecordedArrow D Y Z)
    (commutes : C.thenDo f first.old = C.thenDo g next.old) :
    RecordedArrow.thenMap (toFirst D f g step chart before firstName nextName firstHorns nextHorns kan₁) first =
      RecordedArrow.thenMap (toNext D f g step chart before firstName nextName firstHorns nextHorns kan₁) next :=
  RecordedArrow.ext commutes

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusConnectorReselection
