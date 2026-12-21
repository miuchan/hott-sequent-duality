import SyntacticCwFHoTTJudgmentalTerminalPathHammockMotion
import SyntacticCwFHoTTJudgmentalEndpointRoofMotionLift
import SyntacticCwFHoTTJudgmentalResolvedFibreDirectComparison
import CubicalSignatureSimplicialMovingSquareFibre

namespace SyntacticCwF.HoTTComprehension.Judgmental.Identities

open NatCubical.Glue.Sections
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialHomotopyCategory.Homotopy (precompose postcompose)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialNamedHomotopyFibre (fibre)
open SignatureSimplicialStrictFibreRectification (originalFactor originalFactor_reads)

noncomputable section

variable {Γ Δ : TelescopeContext} (u : Arrow Δ Γ) (A : Family Γ) (a b : Member A)

private abbrev new := pullFamily A u
private abbrev oldEval := endpointHammock (familyRepresentative A)
private abbrev newEval := endpointHammock (familyRepresentative (new u A))
private abbrev oldPoint := boundaryHammock A a b
private abbrev newPoint := boundaryHammock (new u A) (pullMember u a) (pullMember u b)
private abbrev movedPoint := movedEndpointHammockPoint u A a b

private abbrev backFactor := originalFactor (oldEval A) (newEval u A)
  (reindexWholePathHammockBackward u A) (reindexEndpointHammockBackward u A) (reindexWholePathHammockBackward_ends u A)

private abbrev frontFactor := originalFactor (oldEval A) (newEval u A)
  (reindexWholePathHammock u A) (reindexEndpointHammock u A) (reindexWholePathHammock_ends u A)

private def retype {D X Y : Simplicial} (f : Simplicial.Map X Y) {p q : Simplicial.Map Simplicial.Point Y}
    (same : p = q) (map : Simplicial.Map D (fibre f p)) : Simplicial.Map D (fibre f q) := by
  cases same
  exact map

private def retypeId {X Y : Simplicial} (f : Simplicial.Map X Y) {p q : Simplicial.Map Simplicial.Point Y}
    (same : p = q) : Simplicial.Map (fibre f p) (fibre f q) := by
  cases same
  exact Simplicial.Map.identity _

private theorem retype_eq {D X Y : Simplicial} (f : Simplicial.Map X Y) {p q : Simplicial.Map Simplicial.Point Y}
    (same : p = q) (map : Simplicial.Map D (fibre f p)) :
    (show Simplicial.Map D (fibre f q) from same ▸ map) = retype f same map := by
  cases same
  rfl

private theorem retype_post {D X Y : Simplicial} (f : Simplicial.Map X Y) {p q : Simplicial.Map Simplicial.Point Y}
    (same : p = q) (map : Simplicial.Map D (fibre f p)) :
    retype f same map = map.thenMap (retypeId f same) := by
  cases same
  rfl

private theorem backwardFibre_reads :
    (backFactor u A).onFibre (oldPoint A a b) (movedPoint u A a b) (reindexEndpointHammockBackward_point u A a b) =
      reindexMovedEndpointFibre u A a b :=
  (originalFactor_reads (oldEval A) (newEval u A) (reindexWholePathHammockBackward u A) (reindexEndpointHammockBackward u A)
    (reindexWholePathHammockBackward_ends u A) (oldPoint A a b) (movedPoint u A a b)
    (reindexEndpointHammockBackward_point u A a b)).trans
    (retype_eq (newEval u A) (reindexEndpointHammockBackward_point u A a b) _)

private theorem forwardFibre_reads :
    (frontFactor u A).onFibre (oldPoint A a b) (newPoint u A a b) (reindexEndpointHammock_point u A a b) =
      reindexEndpointHammockFibre u A a b := by
  let q := newPoint u A a b
  let exactPoint := reindexEndpointHammock_point u A a b
  have actual := originalFactor_reads (oldEval A) (newEval u A)
    (reindexWholePathHammock u A) (reindexEndpointHammock u A) (reindexWholePathHammock_ends u A) (oldPoint A a b) q exactPoint
  exact actual.trans ((retype_eq (newEval u A) exactPoint _).trans (retype_post (newEval u A) exactPoint _))

private def retagMotion {D E : Simplicial} {f g f' g' : Simplicial.Map D E} (l : f = f') (r : g = g')
    (h : Simplicial.Homotopy f g) : Simplicial.Homotopy f' g' := by
  cases l
  cases r
  exact h

/-- Backward-terminal reindexing followed by transport of the moved
    boundary gives the forward-terminal reindexing, up to an actual
    simplicial homotopy inside the final named fibre. -/
opaque reindexEndpointHammockFibre_terminal :
    Simplicial.Homotopy ((reindexMovedEndpointFibre u A a b).thenMap (transportMovedEndpoint u A a b))
      (reindexEndpointHammockFibre u A a b) := by
  let h := SignatureSimplicialMovingSquareFibre.compare (oldEval A) (newEval u A)
    (reindexWholePathHammockBackward_ends u A) (reindexWholePathHammock_ends u A)
    (terminalWholePathHammockMotion u A) (terminalEndpointHammockMotion u A)
    (terminalHammockMotion_ends u A) (oldPoint A a b)
    (reindexEndpointHammockBackward_point u A a b) (reindexEndpointHammock_point u A a b)
    (endpointHammockBoundaryMotion u A a b) (terminalHammockMotion_boundary u A a b)
  have left := congrArg (fun m => m.thenMap (transportMovedEndpoint u A a b)) (backwardFibre_reads u A a b)
  exact retagMotion left (forwardFibre_reads u A a b) h

private abbrev reindexRoof := reindexFixedEndpointRoofNerve u A a b
private abbrev read := nativeRealization.functor

private theorem realizeMovingComposite {D E M F : Simplicial}
    (start : Simplicial.Map D E) (moved : Simplicial.Map E M) (transport : Simplicial.Map M F)
    (direct : Simplicial.Map E F) (finish : Simplicial.Map D F)
    (compare : Simplicial.Homotopy (moved.thenMap transport) direct)
    (old : Simplicial.Homotopy ((start.thenMap moved).thenMap transport) finish) :
    read.map (start.thenMap direct) = read.map finish :=
  (nativeRealization.homotopy (precompose compare start)).symm.trans (nativeRealization.homotopy old)

/-- The original identity-section roofs are natural under the same
    forward-terminal base change used for section diagonals and
    literal simplicial paths. -/
theorem identityHammockFibre_natural :
    read.map ((identityHammockFibre A a b).thenMap (reindexEndpointHammockFibre u A a b)) =
      read.map ((reindexRoof u A a b).thenMap
        (identityHammockFibre (new u A) (pullMember u a) (pullMember u b))) :=
  realizeMovingComposite (identityHammockFibre A a b) (reindexMovedEndpointFibre u A a b)
    (transportMovedEndpoint u A a b) (reindexEndpointHammockFibre u A a b) _
    (reindexEndpointHammockFibre_terminal u A a b) (identityHammockFibre_natural_backward u A a b)

private theorem realizeReplaceEndpoints {D E D' E' : Simplicial}
    (first first' : Simplicial.Map D E) (last last' : Simplicial.Map D' E')
    (left : Simplicial.Map D D') (right : Simplicial.Map E E')
    (top : Simplicial.Homotopy first first') (bottom : Simplicial.Homotopy last last')
    (actual : read.map (first'.thenMap right) = read.map (left.thenMap last')) :
    read.map (first.thenMap right) = read.map (left.thenMap last) :=
  (nativeRealization.homotopy (postcompose top right)).trans
    (actual.trans (nativeRealization.homotopy (precompose bottom left)).symm)

/-- The identity roof comparison through the actual weak-roof comma
    resolution has the same forward-terminal naturality. -/
theorem identityResolvedHammockFibre_natural :
    read.map ((identityResolvedHammockFibre A a b).thenMap (reindexEndpointHammockFibre u A a b)) =
      read.map ((reindexRoof u A a b).thenMap
        (identityResolvedHammockFibre (new u A) (pullMember u a) (pullMember u b))) :=
  realizeReplaceEndpoints _ _ _ _ (reindexRoof u A a b) (reindexEndpointHammockFibre u A a b)
    (identityResolvedHammockFibre_original A a b)
    (identityResolvedHammockFibre_original (new u A) (pullMember u a) (pullMember u b))
    (identityHammockFibre_natural u A a b)

end
end SyntacticCwF.HoTTComprehension.Judgmental.Identities
