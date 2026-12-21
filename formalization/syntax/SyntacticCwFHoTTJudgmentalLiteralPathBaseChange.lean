import SyntacticCwFHoTTJudgmentalNamedSectionBaseChange
import SyntacticCwFHammockForwardFunctoriality
import CubicalSignatureSimplicialStrictFibreNaturality

namespace SyntacticCwF.HoTTComprehension.Judgmental.Identities

open FibrantSlice (terminal terminalComparisonInverse)
open HammockRoofWords (sliceMarking)
open SyntacticCwF.Hammock (mapMappingSpace mapMappingSpace_forward prePoint postPoint forward forward_comp)
open NatCubical.Glue.Sections
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialMappingObject (postcompose productMap)
open SignatureSimplicialKanHomotopyCategory (completeMap completeMap_reads unit)
open SignatureSimplicialProductRealization (diagonal)

noncomputable section

variable {Γ Δ : TelescopeContext} (A : Family Γ) (u : Arrow Δ Γ)

private abbrev F := FibrantSlice.BaseChange.functor u
private abbrev H := fun (B : Family Γ) => sectionHammock (familyRepresentative B)
private abbrev K := fun (B : Family Δ) => sectionHammock (familyRepresentative B)
private abbrev baseMap := (terminalComparisonInverse u).inv
private theorem keeps (u : Arrow Δ Γ) {X Y : FibrantSlice.Object Γ}
    (f : FibrantSlice.Arrow X Y) (weak : (sliceMarking Γ).weak f) :
    (sliceMarking Δ).weak ((F u).map f) :=
  FibrantSlice.BaseChange.preservesWeak u f weak

/-- Pull back the single actual section hammock, then change its
    endpoints by the terminal and display comparisons. -/
def reindexSectionHammock : Simplicial.Map (H A) (K (pullFamily A u)) :=
  ((mapMappingSpace (sliceMarking Δ) (F u) (keeps u)
    (terminal Γ) (writtenDisplay (familyRepresentative A))).thenMap
      (prePoint (sliceMarking Δ) ((F u).obj (writtenDisplay (familyRepresentative A)))
        (forward (sliceMarking Δ) (baseMap u)))).thenMap
      (postPoint (sliceMarking Δ) (terminal Δ) (forward (sliceMarking Δ) (reindexNamedDisplay A u)))

/-- Every original named section gives the exact reindexed forward
    point in every simplex degree of the actual section hammock. -/
theorem reindexSectionHammock_point (a : Member A) :
    (writtenMemberHammock A a).thenMap (reindexSectionHammock A u) =
      writtenMemberHammock (pullFamily A u) (pullMember u a) := by
  let M := sliceMarking Δ
  let first := baseMap u
  let middle := FibrantSlice.BaseChange.map u (writtenMember A a)
  let last := reindexNamedDisplay A u
  let prep := (prePoint M ((F u).obj (writtenDisplay (familyRepresentative A))) (forward M first)).thenMap
    (postPoint M (terminal Δ) (forward M last))
  change ((forward (sliceMarking Γ) (writtenMember A a)).thenMap
    (mapMappingSpace M (F u) (keeps u) (terminal Γ)
      (writtenDisplay (familyRepresentative A)))).thenMap prep = _
  have moved := mapMappingSpace_forward (sliceMarking Γ) M (F u) (keeps u) (writtenMember A a)
  refine (congrArg (fun map => map.thenMap prep) moved).trans ?_
  apply Simplicial.Map.ext
  intro n point
  cases point
  have pre : (prePoint M ((F u).obj (writtenDisplay (familyRepresentative A))) (forward M first)).apply
      ((forward M middle).apply (n := n) PUnit.unit) = (forward M (first.thenMap middle)).apply PUnit.unit :=
    forward_comp M first middle
  have read : (first.thenMap middle).thenMap last = writtenMember (pullFamily A u) (pullMember u a) :=
    ((FibrantSlice.category Δ).assoc first middle last).trans (pullNamedSection_exact A u a)
  exact (congrArg (fun x => (postPoint M (terminal Δ) (forward M last)).apply x) pre).trans
    ((forward_comp M (first.thenMap middle) last).trans
      (congrArg (fun edge => (forward M edge).apply PUnit.unit) read))

/-- The original diagonal commutes strictly with arbitrary pullback of
    the actual section hammock. -/
theorem reindexSectionHammock_diagonal :
    (diagonal (H A)).thenMap (productMap (reindexSectionHammock A u) (reindexSectionHammock A u)) =
      (reindexSectionHammock A u).thenMap (diagonal (K (pullFamily A u))) := rfl

/-- The chosen completed section map preserves each written member
    point before taking any path or homotopy fibre. -/
theorem reindexCompletedSections_point (a : Member A) :
    ((writtenMemberHammock A a).thenMap (unit (H A))).thenMap (completeMap (reindexSectionHammock A u)) =
      (writtenMemberHammock (pullFamily A u) (pullMember u a)).thenMap (unit (K (pullFamily A u))) :=
  (congrArg (writtenMemberHammock A a).thenMap (completeMap_reads (reindexSectionHammock A u))).trans
    (congrArg (fun map => map.thenMap (unit (K (pullFamily A u)))) (reindexSectionHammock_point A u a))

private def mapPaths := postcompose (K := SignatureBisimplicialSkeletalAttachment.representable 1)
  (completeMap (reindexSectionHammock A u))

private def mapPair := productMap (completeMap (reindexSectionHammock A u)) (completeMap (reindexSectionHammock A u))

private abbrev ends := SignatureSimplicialLiteralPaths.endpointPair

private theorem mapPaths_ends :
    (mapPaths A u).thenMap (ends (completedSections (pullFamily A u))) =
      (ends (completedSections A)).thenMap (mapPair A u) := rfl

private theorem mapPair_reads (a b : Member A) :
    (completedSectionPair A a b).thenMap (mapPair A u) =
      completedSectionPair (pullFamily A u) (pullMember u a) (pullMember u b) :=
  Simplicial.Map.ext fun x => Prod.ext
    (congrArg (fun map => map.apply x) (reindexCompletedSections_point A u a))
    (congrArg (fun map => map.apply x) (reindexCompletedSections_point A u b))

/-- Reindex the full literal Δ¹ path space along any substitution.
    Both original written members are first pulled in the typed
    quotient, and the whole path is postcomposed by the completed
    map of the single actual section hammock. -/
def reindexLiteralSectionPaths (a b : Member A) :
    Simplicial.Map (LiteralSectionPaths A a b)
      (LiteralSectionPaths (pullFamily A u) (pullMember u a) (pullMember u b)) where
  apply x := ⟨((mapPaths A u).apply x.val.1, x.val.2), by
    have agrees := congrArg (mapPair A u).apply x.property
    have first := congrArg (fun map => map.apply x.val.1) (mapPaths_ends A u)
    exact first.trans (agrees.trans (congrArg (fun map => map.apply x.val.2) (mapPair_reads A u a b)))⟩
  natural shape x := Subtype.ext (Prod.ext ((mapPaths A u).natural shape x.val.1) rfl)

/-- Exact readback of the whole reindexed path at every generalized
    probe of Δ¹ times the exterior simplex. -/
theorem reindexLiteralSectionPaths_reads (a b : Member A) {n : Nat}
    (x : (LiteralSectionPaths A a b).grade n) {d : Nat}
    (probe : (SignatureSimplicialMappingObject.product
      (SignatureBisimplicialSkeletalAttachment.representable 1)
      (SignatureBisimplicialSkeletalAttachment.representable n)).grade d) :
    ((reindexLiteralSectionPaths A u a b).apply x).val.1.apply probe =
      (completeMap (reindexSectionHammock A u)).apply (x.val.1.apply probe) := rfl

end
end SyntacticCwF.HoTTComprehension.Judgmental.Identities
