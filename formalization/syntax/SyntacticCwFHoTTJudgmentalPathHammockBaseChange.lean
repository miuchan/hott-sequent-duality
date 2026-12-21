import SyntacticCwFHoTTJudgmentalPathSliceBaseChange
import CubicalSignatureSimplicialStrictFibreNaturality

namespace SyntacticCwF.HoTTComprehension.Judgmental.Identities

open NatCubical.Glue.Sections
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialMappingObject (productMap)
open SignatureSimplicialProductRealization (pair)
open SignatureSimplicialNamedHomotopyFibre (fibre)
open SignatureSimplicialStrictFibreNaturality (stationary)
open FibrantSlice (Object terminal terminalComparisonInverse)
open FibrantSlice.BaseChange (object)
open HammockRoofWords (sliceMarking)
open SyntacticCwF.Hammock (mappingSpace degree mapMappingSpace mapMappingSpace_composition mapMappingSpace_forward
  prePoint postPoint forward forward_comp)

noncomputable section

variable {Γ Δ : TelescopeContext} (u : Arrow Δ Γ)
private abbrev prior := FibrantSlice.BaseChange.functor u
private abbrev baseBack := (terminalComparisonInverse u).inv
private abbrev target := FibrantSlice.category Δ
local infixr:70 " ≫ₛ " => FibrantSlice.Arrow.thenMap

private theorem weak (u : Arrow Δ Γ) {X Y : Object Γ} (f : FibrantSlice.Arrow X Y) (good : (sliceMarking Γ).weak f) :
    (sliceMarking Δ).weak ((prior u).map f) :=
  FibrantSlice.BaseChange.preservesWeak u f good

private abbrev maps {B : TelescopeContext} (X : Object B) :=
  mappingSpace (sliceMarking B) (terminal B) X

private abbrev reindex {X : Object Γ} {X' : Object Δ} (view : FibrantSlice.Arrow (object u X) X') : Simplicial.Map (maps X) (maps X') :=
  ((mapMappingSpace (sliceMarking Δ) (prior u) (weak u) (terminal Γ) X).thenMap
    (prePoint (sliceMarking Δ) (object u X) (forward (sliceMarking Δ) (baseBack u)))).thenMap
      (postPoint (sliceMarking Δ) (terminal Δ) (forward (sliceMarking Δ) view))

private abbrev post {B : TelescopeContext} {X Y : Object B} (arrow : FibrantSlice.Arrow X Y) :=
  postPoint (sliceMarking B) (terminal B) (forward (sliceMarking B) arrow)

private theorem reindex_post {X Y : Object Γ} {X' Y' : Object Δ}
    (f : FibrantSlice.Arrow X Y) (f' : FibrantSlice.Arrow X' Y')
    (fx : FibrantSlice.Arrow (object u X) X') (fy : FibrantSlice.Arrow (object u Y) Y')
    (agrees : (prior u).map f ≫ₛ fy = fx ≫ₛ f') :
    (reindex u fx).thenMap (post f') = (post f).thenMap (reindex u fy) := by
  apply Simplicial.Map.ext
  intro n w
  let M := sliceMarking Γ
  let N := sliceMarking Δ
  let tail := (forward N fy).apply (n := n) PUnit.unit
  let head := (forward N (baseBack u)).apply (n := n) PUnit.unit
  let x := (forward N fx).apply (n := n) PUnit.unit
  let y := (forward N f').apply (n := n) PUnit.unit
  let arrow := (forward M f).apply (n := n) PUnit.unit
  let arrow' := (forward N ((prior u).map f)).apply (n := n) PUnit.unit
  let read := (mapMappingSpace N (prior u) (weak u) (terminal Γ) X).apply w
  let readPost := (mapMappingSpace N (prior u) (weak u) (terminal Γ) Y).apply ((degree M n).thenDo w arrow)
  let D := degree N n
  have reads : readPost = D.thenDo read arrow' :=
    (mapMappingSpace_composition N (prior u) (weak u) w arrow).trans
      (congrArg (D.thenDo read) (congrArg (fun map => map.apply (n := n) PUnit.unit)
        (mapMappingSpace_forward M N (prior u) (weak u) f)))
  have common : D.thenDo x y = D.thenDo arrow' tail :=
    (forward_comp N fx f').trans
      ((congrArg (fun arrow => (forward N arrow).apply (n := n) PUnit.unit) agrees.symm).trans
        (forward_comp N ((prior u).map f) fy).symm)
  change D.thenDo (D.thenDo (D.thenDo head read) x) y = D.thenDo (D.thenDo head readPost) tail
  exact (D.assoc (D.thenDo head read) x y).trans
    ((congrArg (D.thenDo (D.thenDo head read)) common).trans
      ((D.assoc (D.thenDo head read) arrow' tail).symm.trans
        (congrArg (· |> fun word => D.thenDo word tail)
          ((D.assoc head read arrow').trans (congrArg (D.thenDo head) reads.symm)))))

private theorem reindex_point {X : Object Γ} {Y : Object Δ}
    (f : FibrantSlice.Arrow (terminal Γ) X) (view : FibrantSlice.Arrow (object u X) Y) :
    (forward (sliceMarking Γ) f).thenMap (reindex u view) =
      forward (sliceMarking Δ) (baseBack u ≫ₛ (prior u).map f ≫ₛ view) := by
  let N := sliceMarking Δ
  let restore := (prePoint N (object u X) (forward N (baseBack u))).thenMap (post view)
  have mapped := mapMappingSpace_forward (sliceMarking Γ) N (prior u) (weak u) f
  refine (congrArg (fun map => map.thenMap restore) mapped).trans ?_
  apply Simplicial.Map.ext
  intro n point
  cases point
  have joins :=
    congrArg (fun word => (post view).apply (n := n) word) (forward_comp N (baseBack u) ((prior u).map f))
  exact joins.trans ((forward_comp N (baseBack u ≫ₛ (prior u).map f) view).trans
    (congrArg (fun edge => (forward N edge).apply (n := n) PUnit.unit)
      ((target (Δ := Δ)).assoc (baseBack u) ((prior u).map f) view)))

variable (A : Family Γ)

private abbrev old := familyRepresentative A
private abbrev new := familyRepresentative (pullFamily A u)

/-- Reindex the original whole-path hammock along the actual selected
    slice square and its written whole-path comparison. -/
def reindexWholePathHammock : Simplicial.Map (maps (wholePathObject (old A))) (maps (wholePathObject (new u A))) :=
  reindex u (reindexWholePathDisplay A u)

/-- Reindex the original paired-endpoint hammock along the actual
    comparison with the moved written endpoint telescope. -/
def reindexEndpointHammock : Simplicial.Map (maps (endpointObject (old A))) (maps (endpointObject (new u A))) :=
  reindex u (reindexEndpointDisplay A u)

theorem reindexWholePathHammock_ends :
    (reindexWholePathHammock u A).thenMap (endpointHammock (new u A)) =
      (endpointHammock (old A)).thenMap (reindexEndpointHammock u A) :=
  reindex_post u (writtenEnds (old A)) (writtenEnds (new u A)) _ _ (reindexWholePathDisplay_ends A u)

theorem reindexWholePathHammock_reflexivity :
    (reindexSectionHammock A u).thenMap (reflexivityHammock (new u A)) =
      (reflexivityHammock (old A)).thenMap (reindexWholePathHammock u A) :=
  reindex_post u (writtenReflexivity (old A)) (writtenReflexivity (new u A)) _ _
    (reindexWholePathDisplay_reflexivity A u)

theorem reindexEndpointHammock_pair :
    (reindexEndpointHammock u A).thenMap (endpointPairHammock (new u A)) =
      (endpointPairHammock (old A)).thenMap (productMap (reindexSectionHammock A u) (reindexSectionHammock A u)) := by
  apply Simplicial.Map.ext
  intro n w
  exact Prod.ext
    (congrArg (fun map => map.apply w) (reindex_post u (endpointLeft (old A)) (endpointLeft (new u A)) _ _
      (reindexEndpointDisplay_left A u)))
    (congrArg (fun map => map.apply w) (reindex_post u (endpointRight (old A)) (endpointRight (new u A)) _ _
      (reindexEndpointDisplay_right A u)))

theorem reindexEndpointHammock_point (a b : Member A) :
    (boundaryHammock A a b).thenMap (reindexEndpointHammock u A) =
      boundaryHammock (pullFamily A u) (pullMember u a) (pullMember u b) :=
  (reindex_point u (writtenBoundary A a b) (reindexEndpointDisplay A u)).trans
    (congrArg (forward (sliceMarking Δ)) (reindexEndpointDisplay_boundary A u a b))

private def retagFibre {X Y : Simplicial} (f : Simplicial.Map X Y)
    {p q : Simplicial.Map Simplicial.Point Y} (same : p = q) :
    Simplicial.Map (fibre f p) (fibre f q) := by
  cases same
  exact Simplicial.Map.identity _

/-- The selected Kan endpoint fibre changes base along the original
    commuting whole path and endpoint hammock square. Both names of
    the new boundary are the original substituted member graph. -/
def reindexEndpointHammockFibre (a b : Member A) :
    Simplicial.Map (EndpointFibre A a b) (EndpointFibre (pullFamily A u) (pullMember u a) (pullMember u b)) :=
  (SignatureSimplicialFibreComparison.map (endpointHammock (old A)) (endpointHammock (new u A))
    (reindexWholePathHammock u A) (reindexEndpointHammock u A)
    (stationary (endpointHammock (old A)) (endpointHammock (new u A))
      (reindexWholePathHammock u A) (reindexEndpointHammock u A) (reindexWholePathHammock_ends u A))
    (boundaryHammock A a b)).thenMap (retagFibre (endpointHammock (new u A)) (reindexEndpointHammock_point u A a b))

end
end SyntacticCwF.HoTTComprehension.Judgmental.Identities
