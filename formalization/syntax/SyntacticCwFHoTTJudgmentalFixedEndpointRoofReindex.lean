import SyntacticCwFHoTTJudgmentalCompletedPathFibreBaseChange

namespace SyntacticCwF.HoTTComprehension.Judgmental.Identities

open NatCubical.Glue.Sections
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor Inverse)
open SignatureSimplicialRealization (Simplicial)
open SignatureCocycleNerveInitiality (mapEndpoints)
open FibrantSlice (terminal toTerminal terminalComparisonInverse)
open FibrantSlice.BaseChange (object map)

noncomputable section

variable {Γ Δ : TelescopeContext} (u : Arrow Δ Γ) (A : Family Γ) (a b : Member A)

local infixr:70 " ≫ₛ " => FibrantSlice.Arrow.thenMap

private abbrev old := writtenEndpointPullback A a b
private abbrev new := writtenEndpointPullback (pullFamily A u) (pullMember u a) (pullMember u b)
private abbrev D := FibrantSlice.category Δ
private abbrev base := FibrantSlice.toTerminal (object u (terminal Γ))

private theorem boundary_before :
    (map u (writtenBoundary A a b)) ≫ₛ reindexEndpointDisplay A u =
      base u ≫ₛ writtenBoundary (pullFamily A u) (pullMember u a) (pullMember u b) := by
  let d := map u (writtenBoundary A a b) ≫ₛ reindexEndpointDisplay A u
  let e := writtenBoundary (pullFamily A u) (pullMember u a) (pullMember u b)
  let undo := terminalComparisonInverse u
  exact ((D (Δ := Δ)).id_then d).symm.trans
    ((congrArg (fun f => f ≫ₛ d) undo.forward_inv.symm).trans
      (((D (Δ := Δ)).assoc (base u) undo.inv d).trans
        (congrArg (FibrantSlice.Arrow.thenMap (base u)) (reindexEndpointDisplay_boundary A u a b))))

private abbrev rightRoute := map u (old A a b).right ≫ₛ reindexWholePathDisplay A u
private abbrev leftRoute := toTerminal (object u (fixedEndpointObject A a b))

private theorem endpointFits :
    leftRoute u A a b ≫ₛ writtenBoundary (pullFamily A u) (pullMember u a) (pullMember u b) =
      rightRoute u A a b ≫ₛ writtenEnds (familyRepresentative (pullFamily A u)) := by
  let d := D (Δ := Δ)
  let F := FibrantSlice.BaseChange.functor u
  let p := old A a b
  let l := map u p.left
  let r := map u p.right
  let w := writtenBoundary A a b
  let n := writtenBoundary (pullFamily A u) (pullMember u a) (pullMember u b)
  let oldEnds := writtenEnds (familyRepresentative A)
  let target := reindexEndpointDisplay A u
  let lift := reindexWholePathDisplay A u
  have left : leftRoute u A a b = l ≫ₛ base u :=
    (FibrantSlice.toTerminal_unique _).symm
  change leftRoute u A a b ≫ₛ n = (r ≫ₛ lift) ≫ₛ writtenEnds _
  exact (congrArg (· ≫ₛ n) left).trans
    ((d.assoc l (base u) n).trans
      ((congrArg (d.thenDo l) (boundary_before u A a b).symm).trans
        ((d.assoc l (map u w) target).symm.trans
          ((congrArg (· ≫ₛ target) (F.map_comp p.left w).symm).trans
            ((congrArg (fun f => F.map f ≫ₛ target) p.square).trans
              ((congrArg (· ≫ₛ target) (F.map_comp p.right oldEnds)).trans
                ((d.assoc r (map u oldEnds) target).trans
                  ((congrArg (d.thenDo r) (reindexWholePathDisplay_ends A u)).trans
                    (d.assoc _ _ _).symm))))))))

/-- The original fixed-endpoint identity display, reindexed directly
    by its universal property at the actual moved endpoint graph. -/
def reindexFixedEndpointDisplay :
    FibrantSlice.Arrow (object u (fixedEndpointObject A a b))
      (fixedEndpointObject (pullFamily A u) (pullMember u a) (pullMember u b)) :=
  (new u A a b).lift (leftRoute u A a b) (rightRoute u A a b) (endpointFits u A a b)

theorem reindexFixedEndpointDisplay_whole :
    reindexFixedEndpointDisplay u A a b ≫ₛ (new u A a b).right = rightRoute u A a b :=
  (new u A a b).lift_right (leftRoute u A a b) (rightRoute u A a b) (endpointFits u A a b)

theorem reindexFixedEndpointDisplay_base :
    reindexFixedEndpointDisplay u A a b ≫ₛ (new u A a b).left = leftRoute u A a b :=
  (new u A a b).lift_left (leftRoute u A a b) (rightRoute u A a b) (endpointFits u A a b)

private abbrev original := HammockRoofWords.sliceAcyclicRoofs (terminal Γ) (fixedEndpointObject A a b)
private abbrev resulting := HammockRoofWords.sliceAcyclicRoofs (terminal Δ)
  (fixedEndpointObject (pullFamily A u) (pullMember u a) (pullMember u b))

/-- Reindex each original identity roof using the exact fixed-endpoint
    square, so its right leg reads the entire original proof after
    reindexing, in addition to saturating the named endpoints. -/
def reindexFixedEndpointRoofs : Functor (original A a b) (resulting u A a b) :=
  mapEndpoints FibrantSlice.Marked FibrantSlice.Marked (FibrantSlice.hypercovers Δ) (FibrantSlice.BaseChange.functor u)
    (fun arrow mark => FibrantSlice.BaseChange.preservesMarked u arrow mark) (base u)
    (reindexFixedEndpointDisplay u A a b)
    ((FibrantSlice.hypercovers Δ).isomorphisms ⟨terminalComparisonInverse u⟩)

def reindexFixedEndpointRoofNerve :
    Simplicial.Map (Simplicial.nerve (original A a b)) (Simplicial.nerve (resulting u A a b)) :=
  Simplicial.nerveMap (reindexFixedEndpointRoofs u A a b)

theorem reindexFixedEndpointRoofs_whole (r : (original A a b).Obj) :
    ((reindexFixedEndpointRoofs u A a b).obj r).right ≫ₛ (new u A a b).right =
      map u (r.right ≫ₛ (old A a b).right) ≫ₛ reindexWholePathDisplay A u := by
  let d := D (Δ := Δ)
  let F := FibrantSlice.BaseChange.functor u
  let proof := (old A a b).right
  let move := reindexWholePathDisplay A u
  exact (d.assoc (map u r.right) (reindexFixedEndpointDisplay u A a b) (new u A a b).right).trans
    ((congrArg (d.thenDo (map u r.right)) (reindexFixedEndpointDisplay_whole u A a b)).trans
      ((d.assoc (map u r.right) (map u proof) move).symm.trans
        (congrArg (· ≫ₛ move) (F.map_comp r.right proof).symm)))

end
end SyntacticCwF.HoTTComprehension.Judgmental.Identities
