import SyntacticCwFHoTTJudgmentalWholeHammockRoofBaseChange
import SyntacticCwFHoTTJudgmentalEndpointRoofConeBaseChange

namespace SyntacticCwF.HoTTComprehension.Judgmental.Identities

open NatCubical.Glue.Sections
open SignatureSimplicialRealization (Simplicial)
open FibrantSlice (Object terminal terminalComparisonInverse toTerminal)
open FibrantSlice.BaseChange (object reindexHammock)
open HammockRoofWords (sliceMarking)
open SyntacticCwF.Hammock (mappingSpace degree mapMappingSpace_composition mapMappingSpace_forward
  prePoint postPoint forward forwardWord forward_comp backward backwardWord Word)

noncomputable section

variable {Γ Δ : TelescopeContext} (u : Arrow Δ Γ)

local infixr:70 " ≫ₛ " => FibrantSlice.Arrow.thenMap

private abbrev F := FibrantSlice.BaseChange.functor u
private abbrev N := sliceMarking Δ
private abbrev source := object u (terminal Γ)
private abbrev compareTerminal := toTerminal (source u)

private theorem terminalWeak : (N (Δ := Δ)).weak (compareTerminal u) :=
  ((FibrantSlice.hypercovers Δ).isomorphisms ⟨terminalComparisonInverse u⟩).2

private abbrev maps {B : TelescopeContext} (X : Object B) :=
  mappingSpace (sliceMarking B) (terminal B) X

private abbrev post {B : TelescopeContext} {X Y : Object B} (f : FibrantSlice.Arrow X Y) :=
  postPoint (sliceMarking B) (terminal B) (forward (sliceMarking B) f)

private abbrev head := backward (N (Δ := Δ)) (compareTerminal u) (terminalWeak u)

/-- Reindex a section hammock, letting its original reindexed terminal
    object be the apex of the backward terminal comparison. -/
def reindexSectionHammockBackward {X : Object Γ} {Y : Object Δ}
    (view : FibrantSlice.Arrow (object u X) Y) : Simplicial.Map (maps X) (maps Y) :=
  (reindexHammock u (terminal Γ) X).thenMap
    ((postPoint (N (Δ := Δ)) (source u) (forward (N (Δ := Δ)) view)).thenMap
      (prePoint (N (Δ := Δ)) Y (head u)))

/-- Postcomposition by any strictly compatible slice arrow commutes
    with the backward-terminal reindexing of the entire hammock. -/
theorem reindexSectionHammockBackward_post {X Y : Object Γ} {X' Y' : Object Δ}
    (f : FibrantSlice.Arrow X Y) (g : FibrantSlice.Arrow X' Y')
    (left : FibrantSlice.Arrow (object u X) X') (right : FibrantSlice.Arrow (object u Y) Y')
    (agrees : (F u).map f ≫ₛ right = left ≫ₛ g) :
    (reindexSectionHammockBackward u left).thenMap (post g) =
      (post f).thenMap (reindexSectionHammockBackward u right) := by
  apply Simplicial.Map.ext
  intro n w
  let old := sliceMarking Γ
  let marking := N (Δ := Δ)
  let order := degree marking n
  let begin := (head u).apply (n := n) PUnit.unit
  let lower := (forward marking left).apply (n := n) PUnit.unit
  let upper := (forward marking right).apply (n := n) PUnit.unit
  let oldEdge := (forward old f).apply (n := n) PUnit.unit
  let newEdge := (forward marking g).apply (n := n) PUnit.unit
  let movedEdge := (forward marking ((F u).map f)).apply (n := n) PUnit.unit
  let moved := (reindexHammock u (terminal Γ) X).apply w
  let movedPost := (reindexHammock u (terminal Γ) Y).apply ((degree old n).thenDo w oldEdge)
  have read : movedPost = order.thenDo moved movedEdge :=
    (mapMappingSpace_composition (M := old) marking (F u) (FibrantSlice.BaseChange.preservesWeak u) w oldEdge).trans
      (congrArg (order.thenDo moved) (congrArg (fun m => m.apply (n := n) PUnit.unit)
        (mapMappingSpace_forward old marking (F u) (FibrantSlice.BaseChange.preservesWeak u) f)))
  have square : order.thenDo lower newEdge = order.thenDo movedEdge upper :=
    (forward_comp marking left g).trans
      ((congrArg (fun f => (forward marking f).apply (n := n) PUnit.unit) agrees.symm).trans
        (forward_comp marking ((F u).map f) right).symm)
  have postReads : order.thenDo (order.thenDo moved lower) newEdge = order.thenDo movedPost upper :=
    (order.assoc moved lower newEdge).trans
      ((congrArg (order.thenDo moved) square).trans
        ((order.assoc moved movedEdge upper).symm.trans (congrArg (· |> fun word => order.thenDo word upper) read.symm)))
  change order.thenDo (order.thenDo begin (order.thenDo moved lower)) newEdge = order.thenDo begin (order.thenDo movedPost upper)
  exact (order.assoc begin (order.thenDo moved lower) newEdge).trans (congrArg (order.thenDo begin) postReads)

variable (A : Family Γ)

/-- The actual backward-terminal reindexing of the complete written
    path hammock. -/
def reindexWholePathHammockBackward := reindexSectionHammockBackward u (reindexWholePathDisplay A u)

/-- The same direction of the terminal comparison on the endpoint
    hammock. -/
def reindexEndpointHammockBackward := reindexSectionHammockBackward u (reindexEndpointDisplay A u)

theorem reindexWholePathHammockBackward_ends :
    (reindexWholePathHammockBackward u A).thenMap (endpointHammock (familyRepresentative (pullFamily A u))) =
      (endpointHammock (familyRepresentative A)).thenMap (reindexEndpointHammockBackward u A) :=
  reindexSectionHammockBackward_post u (writtenEnds (familyRepresentative A))
    (writtenEnds (familyRepresentative (pullFamily A u))) _ _ (reindexWholePathDisplay_ends A u)

/-- The old named boundary under backward-terminal reindexing is
    precisely the moved graph with its original reindexed terminal
    apex. This is an equality of whole simplicial points. -/
theorem reindexEndpointHammockBackward_point (a b : Member A) :
    (boundaryHammock A a b).thenMap (reindexEndpointHammockBackward u A) =
      movedEndpointHammockPoint u A a b := by
  let marking := N (Δ := Δ)
  let f := writtenBoundary A a b
  let view := reindexEndpointDisplay A u
  let moved := movedEndpointGraph u A a b
  let Y := endpointObject (familyRepresentative (pullFamily A u))
  let tail := prePoint marking Y (head u)
  let middle := postPoint marking (source u) (forward marking view)
  have mapped := mapMappingSpace_forward (sliceMarking Γ) marking (F u) (FibrantSlice.BaseChange.preservesWeak u) f
  refine (congrArg (fun m => (m.thenMap middle).thenMap tail) mapped).trans ?_
  apply Simplicial.Map.ext
  intro n point
  cases point
  have postReads : ((forward marking ((F u).map f)).thenMap middle).apply (n := n) PUnit.unit =
      (forward marking moved.right).apply PUnit.unit :=
    (forward_comp marking ((F u).map f) view).trans
      (congrArg (fun step => (forward marking step).apply (n := n) PUnit.unit)
        (movedEndpointGraph_reads u A a b).symm)
  let leading := backwardWord marking n (compareTerminal u) (terminalWeak u)
  let final := forwardWord marking n moved.right
  have raw : (tail.apply (Word.reduce final)) = (movedEndpointHammockPoint u A a b).apply (n := n) PUnit.unit :=
    Word.reduce_append leading final
  exact (congrArg tail.apply postReads).trans raw

/-- Entering the actual reindexed endpoint roof nerve is the same
    simplicial map as entering the old endpoint hammock and then
    applying its backward-terminal reindexing. -/
theorem reindexEndpointRoofs_hammock :
    (Simplicial.nerveMap (reindexEndpointRoofs u A)).thenMap
      (HammockRoofWords.sectionToHammock (endpointObject (familyRepresentative (pullFamily A u)))) =
      (HammockRoofWords.sectionToHammock (endpointObject (familyRepresentative A))).thenMap
        (reindexEndpointHammockBackward u A) := by
  let X := endpointObject (familyRepresentative A)
  let Y := endpointObject (familyRepresentative (pullFamily A u))
  let marking := N (Δ := Δ)
  let view := reindexEndpointDisplay A u
  let covered : FibrantSlice.Marked (compareTerminal u) :=
    (FibrantSlice.hypercovers Δ).isomorphisms ⟨terminalComparisonInverse u⟩
  let mapped := FibrantSlice.BaseChange.mapAcyclicRoofs u (terminal Γ) X
  let pushed := SignatureMarkedRoofTargetChange.post (C := FibrantSlice.category Δ) FibrantSlice.Marked (source u) view
  let extended := SyntacticCwF.Hammock.RoofWords.extendSource (C := FibrantSlice.category Δ) FibrantSlice.Marked
    (X := source u) (X' := terminal Δ) (Y := Y) (FibrantSlice.hypercovers Δ) (compareTerminal u) covered
  let left := prePoint marking Y (head u)
  let right := postPoint marking (source u) (forward marking view)
  let entry := HammockRoofWords.sectionToHammock Y
  have routes : reindexEndpointRoofs u A = mapped.comp (pushed.comp extended) := rfl
  have extendRead : (Simplicial.nerveMap extended).thenMap entry =
      (HammockRoofWords.sliceAcyclicToHammock (source u) Y).thenMap left :=
    SyntacticCwF.Hammock.RoofWords.toHammock_extendSource (C := FibrantSlice.category Δ) marking
      FibrantSlice.Marked (X := source u) (X' := terminal Δ) (Y := Y) (FibrantSlice.hypercovers Δ)
      (compareTerminal u) covered HammockRoofWords.sliceAcyclicRefinement_marked
      HammockRoofWords.sliceAcyclicRefinement_marked (fun _ mark => mark.2)
  have postRead : (Simplicial.nerveMap pushed).thenMap (HammockRoofWords.sliceAcyclicToHammock (source u) Y) =
      (HammockRoofWords.sliceAcyclicToHammock (source u) (object u X)).thenMap right :=
    SyntacticCwF.Hammock.RoofWords.toHammock_post (C := FibrantSlice.category Δ) marking FibrantSlice.Marked
      HammockRoofWords.sliceAcyclicRefinement_marked HammockRoofWords.sliceAcyclicRefinement_marked (fun _ mark => mark.2) view
  exact (congrArg (fun f => (Simplicial.nerveMap f).thenMap entry) routes).trans
    ((congrArg (fun m => (Simplicial.nerveMap mapped).thenMap ((Simplicial.nerveMap pushed).thenMap m)) extendRead).trans
      ((congrArg (fun m => (Simplicial.nerveMap mapped).thenMap (m.thenMap left)) postRead).trans
        (congrArg (fun m => m.thenMap (right.thenMap left))
          (FibrantSlice.BaseChange.acyclicRoofHammock_natural u (terminal Γ) X).symm)))

end
end SyntacticCwF.HoTTComprehension.Judgmental.Identities
