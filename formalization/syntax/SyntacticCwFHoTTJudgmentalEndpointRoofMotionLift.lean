import SyntacticCwFHoTTJudgmentalBackwardPathHammockBaseChange
import CubicalSignatureSimplicialCommonCapTriangle
import CubicalSignatureSimplicialFibrePointTransport
import CubicalSignatureSimplicialNamedFibreNaturality

namespace SyntacticCwF.HoTTComprehension.Judgmental.Identities

open NatCubical.Glue.Sections
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve
  (OrdinalMap constantTime)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialHomotopyCategory.Homotopy (precompose postcompose)
open SignatureSimplicialNamedHomotopyFibre
  (completed enterFibre fibre fibreKan liftMotion liftedEndpoint pathFactor)
open SignatureSimplicialKanHomotopyCategory (unit)
open SignatureSimplicialHornCompletion (right_kan)

noncomputable section

variable {Γ Δ : TelescopeContext} (u : Arrow Δ Γ) (A : Family Γ) (a b : Member A)

private abbrev new := pullFamily A u
private abbrev move := reindexFixedEndpointRoofNerve u A a b
private abbrev whole := wholeHammock (new u A) (pullMember u a) (pullMember u b)
private abbrev evaluate := endpointHammock (familyRepresentative (new u A))
private abbrev moved := movedEndpointHammockPoint u A a b
private abbrev named := boundaryHammock (new u A) (pullMember u a) (pullMember u b)
private abbrev atNew := precompose (endpointHammockHomotopy (new u A) (pullMember u a) (pullMember u b)) (move u A a b)
private abbrev enter := (move u A a b).thenMap (whole u A a b)
private abbrev triangle := endpointHammockConeTriangle u A a b
private abbrev face := SignatureSimplicialHorn.omitVertex (n := 1)

private def atMoved : Simplicial.Homotopy
    ((enter u A a b).thenMap (evaluate u A)) ((Simplicial.point _).thenMap (moved u A a b)) where
  value roof time := (triangle u A a b).apply (roof, ⟨time.comp (face 2)⟩)
  zero roof := (endpointHammockConeTriangle_motion u A a b roof (constantTime _ false)).trans
    ((atNew u A a b).zero roof)
  one roof := endpointHammockConeTriangle_moved u A a b roof
  natural shape roof time := (triangle u A a b).natural shape (roof, ⟨time.comp (face 2)⟩)

private def liftAsMotion {S X Y : Simplicial} (f : Simplicial.Map X Y)
    (point : Simplicial.Map Simplicial.Point Y) (start : Simplicial.Map S X)
    (h : Simplicial.Homotopy (start.thenMap f) ((Simplicial.point S).thenMap point)) :
    Simplicial.Homotopy (start.thenMap (pathFactor f)) (liftedEndpoint f point start h true) where
  value x time := (liftMotion f point start h).line.apply (x, ⟨time⟩)
  zero x := (liftMotion f point start h).readsCap x
  one _ := rfl
  natural shape x time := (liftMotion f point start h).line.natural shape (x, ⟨time⟩)

private abbrev startLift :=
  liftAsMotion (evaluate u A) (moved u A a b) (enter u A a b) (atMoved u A a b)
private abbrev finishLift :=
  liftAsMotion (evaluate u A) (named u A a b) (enter u A a b) (atNew u A a b)

private def upstairs := SignatureSimplicialCommonCapTriangle.lift
  (startLift u A a b) (finishLift u A a b) ((triangle u A a b).thenMap (unit _))
  (right_kan (completed (evaluate u A)))
  (fun x time => congrArg (fun m => m.apply (x, ⟨time⟩))
    (liftMotion (evaluate u A) (moved u A a b) (enter u A a b) (atMoved u A a b)).project)
  (fun x time =>
    (congrArg (fun m => m.apply (x, ⟨time⟩))
      (liftMotion (evaluate u A) (named u A a b) (enter u A a b) (atNew u A a b)).project).trans
      (congrArg (unit _).apply (endpointHammockConeTriangle_motion u A a b x time).symm))

/-- The two actual chosen lifts of the written endpoint motions have
    a comparison over the moved boundary route in the same completed
    endpoint fibration. Both lifts retain their common whole-path cap. -/
def liftedEndpointRoofMotion := (upstairs u A a b).farEdge

/-- The comparison projects in every degree to exactly the third edge
    of the original roof triangle, followed by Kan completion. -/
theorem liftedEndpointRoofMotion_over {n : Nat} (roof : (Simplicial.nerve
    (HammockRoofWords.sliceAcyclicRoofs (FibrantSlice.terminal Γ) (fixedEndpointObject A a b))).grade n)
    (time : OrdinalMap n 1) :
    (SignatureSimplicialNamedHomotopyFibre.projection (evaluate u A)).apply ((liftedEndpointRoofMotion u A a b).value roof time) =
      (unit _).apply ((triangle u A a b).apply (roof, ⟨time.comp (face 0)⟩)) :=
  (upstairs u A a b).farEdge_over roof time

/-- The upper end is also the actual named fibre lift formed at the
    reindexed family and pulled back along the original roof map,
    up to a homotopy inside that same named Kan fibre. -/
def liftedEndpointRoofMotion_named :
    Simplicial.Homotopy
      ((move u A a b).thenMap (identityHammockFibre (new u A) (pullMember u a) (pullMember u b)))
      (enterFibre (evaluate u A) (named u A a b) (enter u A a b) (atNew u A a b)) :=
  SignatureSimplicialFibreLiftIndependence.enter_precompose (evaluate u A) (named u A a b)
    (whole u A a b) (endpointHammockHomotopy (new u A) (pullMember u a) (pullMember u b)) (move u A a b)

private abbrev takenAtMoved := enterFibre (evaluate u A) (moved u A a b) (enter u A a b) (atMoved u A a b)
private abbrev takenAtNamed := enterFibre (evaluate u A) (named u A a b) (enter u A a b) (atNew u A a b)
private abbrev pointMotion := postcompose (endpointHammockBoundaryMotion u A a b) (unit _)

/-- Transport from the moved boundary to the literal written boundary,
    inside the actual completed endpoint fibration. -/
def transportMovedEndpoint :=
  SignatureSimplicialFibrePointTransport.transport (p := SignatureSimplicialNamedHomotopyFibre.projection (evaluate u A))
    (pointMotion u A a b) (right_kan (completed (evaluate u A)))

/-- The chosen lift of the moved old cone, followed by the actual
    boundary-point transport, agrees up to homotopy in the named Kan
    fibre with lifting the newly written cone on the reindexed roofs. -/
def liftedEndpointRoofMotion_transport :
    Simplicial.Homotopy ((takenAtMoved u A a b).thenMap (transportMovedEndpoint u A a b)) (takenAtNamed u A a b) :=
  SignatureSimplicialFibrePointTransport.compares (pointMotion u A a b)
    (takenAtMoved u A a b) (takenAtNamed u A a b) (liftedEndpointRoofMotion u A a b)
    (fun roof time => (liftedEndpointRoofMotion_over u A a b roof time).trans
      (congrArg (unit _).apply (endpointHammockConeTriangle_boundary u A a b roof time)))
    (right_kan (completed (evaluate u A)))

/-- The comparison also identifies the reindexed original named
    fibre map after transport. Both maps land in the same named Kan fibre. -/
def transportedMovedEndpoint_named :
    Simplicial.Homotopy ((takenAtMoved u A a b).thenMap (transportMovedEndpoint u A a b))
      ((move u A a b).thenMap (identityHammockFibre (new u A) (pullMember u a) (pullMember u b))) :=
  Classical.choice (SignatureSimplicialKanFibrationInversion.zigzagHasHomotopy
    (K := ⟨_, ⟨fibreKan (evaluate u A) (named u A a b)⟩⟩)
    (.trans (.forward (liftedEndpointRoofMotion_transport u A a b)) (.backward (liftedEndpointRoofMotion_named u A a b))))

private abbrev oldEvaluate := endpointHammock (familyRepresentative A)
private abbrev reindexWhole := reindexWholePathHammockBackward u A
private abbrev reindexBoundary := reindexEndpointHammockBackward u A
private abbrev reindexStrict := reindexWholePathHammockBackward_ends u A
private abbrev reindexStationary := SignatureSimplicialStrictFibreNaturality.stationary
  (oldEvaluate A) (evaluate u A) (reindexWhole u A) (reindexBoundary u A) (reindexStrict u A)

private def retagFibreMap {D X Y : Simplicial} (f : Simplicial.Map X Y) {p q : Simplicial.Map Simplicial.Point Y}
    (same : p = q) (read : Simplicial.Map D (fibre f p)) : Simplicial.Map D (fibre f q) := by
  cases same
  exact read

/-- The canonical reindexing into the fibre at the actual backward
    reading of the older boundary vertex. -/
def reindexMovedEndpointFibre :
    Simplicial.Map (EndpointFibre A a b) (fibre (evaluate u A) (moved u A a b)) :=
  retagFibreMap (evaluate u A) (reindexEndpointHammockBackward_point u A a b) (SignatureSimplicialFibreComparison.map
    (oldEvaluate A) (evaluate u A) (reindexWhole u A) (reindexBoundary u A)
    (reindexStationary u A) (boundaryHammock A a b))

private theorem homotopy_ext {D E : Simplicial} {f g : Simplicial.Map D E} {h k : Simplicial.Homotopy f g}
    (reads : ∀ {n : Nat} (x : D.grade n) (time : OrdinalMap n 1), h.value x time = k.value x time) :
    h = k := by
  cases h
  cases k
  have same := funext (fun n => funext (fun x => funext (reads (n := n) x)))
  cases same
  rfl

private def compareNamedCone {D X Y X' Y' : Simplicial}
    {f : Simplicial.Map X Y} {g : Simplicial.Map X' Y'}
    (s : Simplicial.Map X X') (t : Simplicial.Map Y Y') (agrees : s.thenMap g = f.thenMap t)
    (point : Simplicial.Map Simplicial.Point Y) (start : Simplicial.Map D X)
    (motion : Simplicial.Homotopy (start.thenMap f) ((Simplicial.point D).thenMap point))
    (newPoint : Simplicial.Map Simplicial.Point Y') (newStart : Simplicial.Map D X')
    (newMotion : Simplicial.Homotopy (newStart.thenMap g) ((Simplicial.point D).thenMap newPoint))
    (pointReads : point.thenMap t = newPoint) (startReads : start.thenMap s = newStart)
    (reads : ∀ {n : Nat} (x : D.grade n) (time : OrdinalMap n 1), newMotion.value x time = t.apply (motion.value x time)) :
    Simplicial.Homotopy (enterFibre g newPoint newStart newMotion)
      ((enterFibre f point start motion).thenMap
        (retagFibreMap g pointReads (SignatureSimplicialFibreComparison.map f g s t
          (SignatureSimplicialStrictFibreNaturality.stationary f g s t agrees) point))) := by
  cases pointReads
  cases startReads
  have exactMotion : newMotion = SignatureSimplicialNamedFibreNaturality.movedMotion f g s t agrees point start motion :=
    homotopy_ext reads
  cases exactMotion
  exact SignatureSimplicialNamedFibreNaturality.natural f g s t agrees point start motion

private theorem moved_motion_reads {n : Nat}
    (x : (Simplicial.nerve (HammockRoofWords.sliceAcyclicRoofs
      (FibrantSlice.terminal Γ) (fixedEndpointObject A a b))).grade n) (time : OrdinalMap n 1) :
    (atMoved u A a b).value x time =
      (reindexBoundary u A).apply ((endpointHammockHomotopy A a b).value x time) := by
  exact (endpointHammockConeTriangle_old u A a b x time).trans
    ((congrArg (fun m => m.apply ((identityEndpointHomotopy A a b).value x time)) (reindexEndpointRoofs_hammock u A)).trans
      (congrArg (reindexBoundary u A).apply (endpointHammockHomotopy_roofValue A a b x time).symm))

/-- Reindexing the original lift into the moved-boundary fibre agrees
    with lifting the exact reindexed original cone. -/
def reindexMovedEndpointFibre_natural :
    Simplicial.Homotopy (takenAtMoved u A a b)
      ((identityHammockFibre A a b).thenMap (reindexMovedEndpointFibre u A a b)) :=
  compareNamedCone (reindexWhole u A) (reindexBoundary u A) (reindexStrict u A)
    (boundaryHammock A a b) (wholeHammock A a b) (endpointHammockHomotopy A a b)
    (moved u A a b) (enter u A a b) (atMoved u A a b)
    (reindexEndpointHammockBackward_point u A a b) (wholeHammock_reindex_backward u A a b).symm
    (moved_motion_reads u A a b)

/-- Base change of the original fixed-endpoint roof comparison. One
    route reindexes the old fibre using the backward terminal
    isomorphism and transports the moved point along its actual graph
    refinement. The other route reindexes the original roof and then
    takes its actual named fibre map. -/
def identityHammockFibre_natural_backward :
    Simplicial.Homotopy
      (((identityHammockFibre A a b).thenMap (reindexMovedEndpointFibre u A a b)).thenMap (transportMovedEndpoint u A a b))
      ((move u A a b).thenMap (identityHammockFibre (new u A) (pullMember u a) (pullMember u b))) :=
  Classical.choice (SignatureSimplicialKanFibrationInversion.zigzagHasHomotopy
    (K := ⟨_, ⟨fibreKan (evaluate u A) (named u A a b)⟩⟩)
    (.trans (.backward (postcompose (reindexMovedEndpointFibre_natural u A a b) (transportMovedEndpoint u A a b)))
      (.forward (transportedMovedEndpoint_named u A a b))))

end
end SyntacticCwF.HoTTComprehension.Judgmental.Identities
