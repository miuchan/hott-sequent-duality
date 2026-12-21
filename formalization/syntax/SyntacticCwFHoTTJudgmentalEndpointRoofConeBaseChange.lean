import SyntacticCwFHoTTJudgmentalFixedEndpointRoofReindex
import CubicalSignatureSimplicialNerveTriangle

namespace SyntacticCwF.HoTTComprehension.Judgmental.Identities

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Transformation)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection.LocalizedEquivalence
  (compose precomp postcomp)
open SignatureCocycleNerveInitiality (constant mapEndpoints)
open SignatureMarkedRoofTargetChange (post)
open SignatureSimplicialNerveHomotopyWhiskering (congr_value post_value)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialHomotopyCategory.Homotopy (precompose postcompose)
open SyntacticCwF.Hammock.RoofEndpointComma (sectionsToBoundary)
open FibrantSlice (terminal terminalComparisonInverse toTerminal)
open FibrantSlice.BaseChange (object map)
open HammockRoofWords (graphSection sliceAcyclicRoofs sectionToHammock)

noncomputable section

variable {Γ Δ : TelescopeContext} (u : Arrow Δ Γ) (A : Family Γ) (a b : Member A)

private abbrev C := FibrantSlice.category Δ
private abbrev W {B : TelescopeContext} {X Y : FibrantSlice.Object B} := @FibrantSlice.Marked B X Y
private abbrev next := pullFamily A u
private abbrev boundary := writtenBoundary (next u A) (pullMember u a) (pullMember u b)
private abbrev oldLeft : FibrantSlice.Arrow (object u (terminal Γ)) (terminal Δ) := toTerminal _
private abbrev newSquare := writtenEndpointPullback (next u A) (pullMember u a) (pullMember u b)
private abbrev oldRoofs := sliceAcyclicRoofs (terminal Γ) (fixedEndpointObject A a b)
private abbrev ends := writtenEnds (familyRepresentative (next u A))
private abbrev endpointRoofs :=
  sliceAcyclicRoofs (terminal Δ) (endpointObject (familyRepresentative (next u A)))

local infixr:70 " ≫ₛ " => FibrantSlice.Arrow.thenMap

/-- The reindexed old boundary graph, using the unchanged reindexed
    terminal apex and its backward isomorphism as denominator. -/
def movedEndpointGraph :
    Cocycle (D := C (Δ := Δ)) W (terminal Δ) (endpointObject (familyRepresentative (next u A))) :=
  ⟨object u (terminal Γ), oldLeft u, oldLeft u ≫ₛ boundary u A a b,
    (FibrantSlice.hypercovers Δ).isomorphisms ⟨terminalComparisonInverse u⟩⟩

theorem movedEndpointGraph_reads :
    (movedEndpointGraph u A a b).right =
      map u (writtenBoundary A a b) ≫ₛ reindexEndpointDisplay A u := by
  let undo := terminalComparisonInverse u
  let right := map u (writtenBoundary A a b) ≫ₛ reindexEndpointDisplay A u
  exact (congrArg (FibrantSlice.Arrow.thenMap (oldLeft u))
    (reindexEndpointDisplay_boundary A u a b).symm).trans
    (((C (Δ := Δ)).assoc _ _ _).symm.trans
      ((congrArg (· ≫ₛ right) undo.forward_inv).trans ((C (Δ := Δ)).id_then _)))

/-- The actual isomorphism of terminal objects refines the moved
    boundary graph into the literal new graph. -/
def refineEndpointGraph :
    Cocycle.Refinement (D := C (Δ := Δ)) W (movedEndpointGraph u A a b) (graphSection (boundary u A a b)) :=
  ⟨oldLeft u, (C (Δ := Δ)).then_id _, rfl⟩

private abbrev reindexedEnds :=
  ((reindexFixedEndpointRoofs u A a b).comp
    (post (C := C (Δ := Δ)) W (terminal Δ) (newSquare u A a b).right)).comp
    (post (C := C (Δ := Δ)) W (terminal Δ) (ends u A))

private theorem leg_over (r : (oldRoofs A a b).Obj) :
    ((reindexedEnds u A a b).obj r).right =
      ((reindexedEnds u A a b).obj r).left ≫ₛ boundary u A a b := by
  let c := C (Δ := Δ)
  let p := newSquare u A a b
  let q := (reindexFixedEndpointRoofs u A a b).obj r
  change (q.right ≫ₛ p.right) ≫ₛ ends u A = q.left ≫ₛ boundary u A a b
  exact (c.assoc _ _ _).trans ((congrArg (FibrantSlice.Arrow.thenMap q.right) p.square.symm).trans
    ((c.assoc _ _ _).symm.trans
      (congrArg (· ≫ₛ boundary u A a b) (FibrantSlice.toTerminal_unique _ |>.trans
        (FibrantSlice.toTerminal_unique q.left).symm))))

/-- Before moving the boundary graph to the new terminal apex, the
    component of the endpoint route is the reindexed original left leg. -/
def routeToMovedEndpointGraph :
    Transformation (reindexedEnds u A a b)
      (constant (oldRoofs A a b) (endpointRoofs u A) (movedEndpointGraph u A a b)) where
  component roof := ⟨map u roof.left, rfl, ((C (Δ := Δ)).assoc _ _ _).symm.trans (leg_over u A a b roof).symm⟩
  natural move := Cocycle.Refinement.ext (D := C (Δ := Δ)) W
    (((FibrantSlice.BaseChange.functor u).map_comp _ _).symm.trans
      ((congrArg (map u) move.left).trans ((C (Δ := Δ)).then_id _).symm))

private def graphTransition (D : SortCategory) :
    Transformation (constant D (endpointRoofs u A) (movedEndpointGraph u A a b))
      (constant D (endpointRoofs u A) (graphSection (boundary u A a b))) where
  component _ := refineEndpointGraph u A a b
  natural _ := Cocycle.Refinement.ext (D := C (Δ := Δ)) W
    (((C (Δ := Δ)).id_then _).trans ((C (Δ := Δ)).then_id _).symm)

abbrev routeBetweenEndpointGraphs := graphTransition u A a b (oldRoofs A a b)

/-- The direct route into the new written boundary. The component is
    the original left leg of the reindexed roof, in its original slice. -/
def routeToReindexedEndpointGraph :
    Transformation (reindexedEnds u A a b)
      (constant (oldRoofs A a b) (endpointRoofs u A) (graphSection (boundary u A a b))) where
  component roof := ⟨((reindexedEnds u A a b).obj roof).left, (C (Δ := Δ)).then_id _,
    (leg_over u A a b roof).symm⟩
  natural move := Cocycle.Refinement.ext (D := C (Δ := Δ)) W
    (((reindexedEnds u A a b).map move).left.trans ((C (Δ := Δ)).then_id _).symm)

/-- An equality of actual endpoint cone transformations, with the old
    left leg and the terminal comparison composed before nerve realization. -/
theorem endpointRoofCone_comp :
    compose (routeToMovedEndpointGraph u A a b) (routeBetweenEndpointGraphs u A a b) =
      routeToReindexedEndpointGraph u A a b := by
  rfl

private def writtenRoute {B : TelescopeContext} (F : Family B) (x y : Member F) :=
  sectionsToBoundary (C := FibrantSlice.category B) W (terminal B)
    (writtenEnds (familyRepresentative F)) (writtenBoundary F x y)
    (FibrantSlice.marked_identity _) (writtenEndpointPullback F x y)
    (fun first later => (FibrantSlice.toTerminal_unique first).trans (FibrantSlice.toTerminal_unique later).symm)

private theorem writtenRoute_value {B : TelescopeContext} (F : Family B) (x y : Member F)
    (roof : (oldRoofs F x y).Obj) :
    ((writtenRoute F x y).component roof).value = roof.left :=
  ((FibrantSlice.category B).then_id _).symm.trans ((writtenRoute F x y).component roof).left

private theorem transformation_heq {D E : SortCategory} {F G F' G' : Functor D E}
    {first : Transformation F G} {later : Transformation F' G'}
    (source : F = F') (target : G = G')
    (components : ∀ x, HEq (first.component x) (later.component x)) : HEq first later := by
  cases source
  cases target
  have same := funext (fun x => eq_of_heq (components x))
  cases first
  cases later
  cases same
  rfl

/-- The direct reindexed route is the actual written cone, restricted
    along the original fixed-endpoint roof reindexing functor. -/
theorem routeToReindexedEndpointGraph_written :
    routeToReindexedEndpointGraph u A a b =
      precomp (reindexFixedEndpointRoofs u A a b)
        (writtenRoute (next u A) (pullMember u a) (pullMember u b)) := by
  apply eq_of_heq (transformation_heq rfl rfl (fun roof => heq_of_eq ?_))
  exact Cocycle.Refinement.ext (D := C (Δ := Δ)) W
    (writtenRoute_value (next u A) (pullMember u a) (pullMember u b)
      ((reindexFixedEndpointRoofs u A a b).obj roof)).symm

/-- Reindex the original endpoint roofs using the backward terminal comparison. -/
def reindexEndpointRoofs :=
  mapEndpoints (C := FibrantSlice.category Γ) (D := C (Δ := Δ)) W W
    (FibrantSlice.hypercovers Δ) (FibrantSlice.BaseChange.functor u)
    (fun f mark => FibrantSlice.BaseChange.preservesMarked u f mark) (oldLeft u)
    (reindexEndpointDisplay A u) ((FibrantSlice.hypercovers Δ).isomorphisms ⟨terminalComparisonInverse u⟩)

private abbrev oldProof := (writtenEndpointPullback A a b).right
private abbrev oldEnds := writtenEnds (familyRepresentative A)
private abbrev oldEvaluated :=
  (post (C := FibrantSlice.category Γ) W (terminal Γ) (oldProof A a b)).comp
    (post (C := FibrantSlice.category Γ) W (terminal Γ) (oldEnds A))

private theorem roof_ext {S X Y : FibrantSlice.Object Δ}
    {l l' : FibrantSlice.Arrow S X} {r r' : FibrantSlice.Arrow S Y} {c : W l} {c' : W l'}
    (left : l = l') (right : r = r') :
    (Cocycle.mk (D := C (Δ := Δ)) S l r c : Cocycle (D := C (Δ := Δ)) W X Y) =
      Cocycle.mk S l' r' c' := by
  cases left
  cases right
  rfl

private theorem refinement_heq {X Y : FibrantSlice.Object Δ}
    {a b a' b' : Cocycle (D := C (Δ := Δ)) W X Y}
    {f : Cocycle.Refinement (D := C (Δ := Δ)) W a b} {g : Cocycle.Refinement (D := C (Δ := Δ)) W a' b'}
    (source : a = a') (target : b = b') (value : HEq f.value g.value) : HEq f g := by
  cases source
  cases target
  exact heq_of_eq (Cocycle.Refinement.ext (D := C (Δ := Δ)) W (eq_of_heq value))

private theorem identity_value_heq {X Y : FibrantSlice.Object Δ}
    {a b : Cocycle (D := C (Δ := Δ)) W X Y} (same : a = b) :
    HEq ((C (Δ := Δ)).id a.apex) ((C (Δ := Δ)).id b.apex) := by
  cases same
  rfl

private theorem evaluated_obj (roof : (oldRoofs A a b).Obj) :
    (reindexedEnds u A a b).obj roof = ((oldEvaluated A a b).comp (reindexEndpointRoofs u A)).obj roof := by
  let c := C (Δ := Δ)
  let e := FibrantSlice.BaseChange.functor u
  let f := roof.right ≫ₛ oldProof A a b
  let moveWhole := reindexWholePathDisplay A u
  let newEnds := ends u A
  let moveEnds := reindexEndpointDisplay A u
  apply roof_ext rfl
  change ((((reindexFixedEndpointRoofs u A a b).obj roof).right ≫ₛ (newSquare u A a b).right) ≫ₛ newEnds) =
    e.map (f ≫ₛ oldEnds A) ≫ₛ moveEnds
  calc
    _ = (e.map f ≫ₛ moveWhole) ≫ₛ newEnds :=
      congrArg (· ≫ₛ newEnds) (reindexFixedEndpointRoofs_whole u A a b roof)
    _ = e.map f ≫ₛ moveWhole ≫ₛ newEnds := c.assoc _ _ _
    _ = e.map f ≫ₛ e.map (oldEnds A) ≫ₛ moveEnds :=
      congrArg (FibrantSlice.Arrow.thenMap (e.map f)) (reindexWholePathDisplay_ends A u).symm
    _ = (e.map f ≫ₛ e.map (oldEnds A)) ≫ₛ moveEnds := (c.assoc _ _ _).symm
    _ = _ := congrArg (· ≫ₛ moveEnds) (e.map_comp _ _).symm

private theorem evaluated_reindex :
    reindexedEnds u A a b = (oldEvaluated A a b).comp (reindexEndpointRoofs u A) := by
  apply Functor.ext_pointwise (evaluated_obj u A a b)
  intro first last f
  exact refinement_heq (evaluated_obj u A a b first) (evaluated_obj u A a b last) HEq.rfl

private theorem graph_reindex :
    movedEndpointGraph u A a b =
      (reindexEndpointRoofs u A).obj (graphSection (writtenBoundary A a b)) := by
  apply roof_ext _ (movedEndpointGraph_reads u A a b)
  let d := C (Δ := Δ)
  let F := FibrantSlice.BaseChange.functor u
  exact (d.id_then (oldLeft u)).symm.trans (congrArg (· ≫ₛ oldLeft u) (F.map_id _).symm)

private theorem boundary_constant_reindex :
    constant (oldRoofs A a b) (endpointRoofs u A) (movedEndpointGraph u A a b) =
      (constant (oldRoofs A a b) _ (graphSection (writtenBoundary A a b))).comp (reindexEndpointRoofs u A) := by
  apply Functor.ext_pointwise (fun _ => graph_reindex u A a b)
  intro x y _
  have ident := (reindexEndpointRoofs u A).map_id (graphSection (writtenBoundary A a b))
  exact refinement_heq (graph_reindex u A a b) (graph_reindex u A a b)
    (HEq.trans (identity_value_heq (graph_reindex u A a b))
      (heq_of_eq (congrArg Cocycle.Refinement.value ident).symm))

private theorem moved_component (roof : (oldRoofs A a b).Obj) :
    HEq ((routeToMovedEndpointGraph u A a b).component roof)
      ((postcomp (writtenRoute A a b) (reindexEndpointRoofs u A)).component roof) :=
  refinement_heq (evaluated_obj u A a b roof) (graph_reindex u A a b)
    (heq_of_eq (congrArg (map u) (writtenRoute_value A a b roof).symm))

/-- The first side of the cone triangle is the reindexing of the
    actual written route, including its component on each old apex. -/
theorem routeToMovedEndpointGraph_written :
    HEq (routeToMovedEndpointGraph u A a b) (postcomp (writtenRoute A a b) (reindexEndpointRoofs u A)) :=
  transformation_heq (evaluated_reindex u A a b) (boundary_constant_reindex u A a b) (moved_component u A a b)

/-- The endpoint cone comparison extends over the entire standard
    2-simplex of roofs. Its long edge uses the reindexed written cone
    by `endpointRoofCone_comp` and `routeToReindexedEndpointGraph_written`. -/
def endpointRoofConeTriangle :=
  SignatureSimplicialNerveTriangle.triangle
    (routeToMovedEndpointGraph u A a b) (routeBetweenEndpointGraphs u A a b)

/-- Read the original two columns of all three routes and their
    common simplicial triangle in the full endpoint hammock. -/
def endpointHammockConeTriangle :=
  (endpointRoofConeTriangle u A a b).thenMap (sectionToHammock (endpointObject (familyRepresentative (next u A))))

private abbrev entrance := sectionToHammock (endpointObject (familyRepresentative (next u A)))
private abbrev face := SignatureSimplicialHorn.omitVertex (n := 1)

/-- The first edge reads the original written endpoint homotopy after
    reindexing its whole roof and boundary graph. -/
theorem endpointHammockConeTriangle_old {n : Nat} (x : Nerve.Simplex (oldRoofs A a b) n)
    (time : Nerve.OrdinalMap n 1) :
    (endpointHammockConeTriangle u A a b).apply (x, ⟨time.comp (face 2)⟩) =
      (entrance u A).apply
        (Nerve.map (reindexEndpointRoofs u A) ((identityEndpointHomotopy A a b).value x time)) := by
  let first := routeToMovedEndpointGraph u A a b
  let later := routeBetweenEndpointGraphs u A a b
  apply congrArg (entrance u A).apply
  exact (SignatureSimplicialNerveTriangle.first_edge first later x time).trans
    ((congr_value first _ (evaluated_reindex u A a b) (boundary_constant_reindex u A a b) (moved_component u A a b)
      x time).trans (post_value (writtenRoute A a b) (reindexEndpointRoofs u A) x time))

/-- The long edge reads the new written endpoint homotopy on the
    actual reindexed fixed-endpoint roof simplex. -/
theorem endpointHammockConeTriangle_new {n : Nat} (x : Nerve.Simplex (oldRoofs A a b) n)
    (time : Nerve.OrdinalMap n 1) :
    (endpointHammockConeTriangle u A a b).apply (x, ⟨time.comp (face 1)⟩) =
      (entrance u A).apply ((identityEndpointHomotopy (next u A) (pullMember u a) (pullMember u b)).value
        (Nerve.map (reindexFixedEndpointRoofs u A a b) x) time) := by
  apply congrArg (entrance u A).apply
  exact (SignatureSimplicialNerveTriangle.composite_edge
    (routeToMovedEndpointGraph u A a b) (routeBetweenEndpointGraphs u A a b) x time).trans
    (congrArg (fun route => (Nerve.transformationHomotopy route).value x time)
      ((endpointRoofCone_comp u A a b).trans (routeToReindexedEndpointGraph_written u A a b)))

/-- The exact moved endpoint vertex uses the old reindexed terminal
    object as the apex of its roof. -/
def movedEndpointHammockPoint :=
  (Simplicial.vertex (D := endpointRoofs u A) (movedEndpointGraph u A a b)).thenMap (entrance u A)

theorem endpointHammockConeTriangle_moved {n : Nat} (x : Nerve.Simplex (oldRoofs A a b) n) :
    (endpointHammockConeTriangle u A a b).apply (x, ⟨(Nerve.constantTime n true).comp (face 2)⟩) =
      (movedEndpointHammockPoint u A a b).apply PUnit.unit := by
  apply congrArg (entrance u A).apply
  let first := routeToMovedEndpointGraph u A a b
  let later := routeBetweenEndpointGraphs u A a b
  exact (SignatureSimplicialNerveTriangle.first_edge first later x (Nerve.constantTime n true)).trans
    ((Nerve.transformationHomotopy first).atOne x)

private theorem homotopy_transport_value {D E : Simplicial} {f g f' g' : Simplicial.Map D E}
    (left : f = f') (right : g = g') (motion : Simplicial.Homotopy f g) {n : Nat}
    (x : D.grade n) (t : Nerve.OrdinalMap n 1) :
    (show Simplicial.Homotopy f' g' from left ▸ right ▸ motion).value x t = motion.value x t := by
  cases left
  cases right
  rfl

private theorem homotopy_transport_end_value {D E : Simplicial} {f g g' : Simplicial.Map D E}
    (right : g = g') (motion : Simplicial.Homotopy f g) {n : Nat} (x : D.grade n) (t : Nerve.OrdinalMap n 1) :
    (show Simplicial.Homotopy f g' from right ▸ motion).value x t = motion.value x t := by
  cases right
  rfl

/-- The long edge is the actual hammock endpoint motion used for
    the named Kan fibre, in every degree and at every time. -/
theorem endpointHammockHomotopy_roofValue {B : TelescopeContext} (F : Family B) (x y : Member F)
    {n : Nat} (roof : Nerve.Simplex (oldRoofs F x y) n) (time : Nerve.OrdinalMap n 1) :
    (endpointHammockHomotopy F x y).value roof time =
      (sectionToHammock (endpointObject (familyRepresentative F))).apply
        ((identityEndpointHomotopy F x y).value roof time) := by
  unfold endpointHammockHomotopy
  dsimp only
  erw [homotopy_transport_value]
  rfl

theorem endpointHammockConeTriangle_motion {n : Nat} (x : Nerve.Simplex (oldRoofs A a b) n)
    (time : Nerve.OrdinalMap n 1) :
    (endpointHammockConeTriangle u A a b).apply (x, ⟨time.comp (face 1)⟩) =
      (endpointHammockHomotopy (next u A) (pullMember u a) (pullMember u b)).value
        ((reindexFixedEndpointRoofNerve u A a b).apply x) time := by
  exact (endpointHammockConeTriangle_new u A a b x time).trans
    (endpointHammockHomotopy_roofValue (next u A) (pullMember u a) (pullMember u b)
      ((reindexFixedEndpointRoofNerve u A a b).apply x) time).symm

private abbrev terminalNerve := Simplicial.nerve (Nerve.ordinal 0)
private abbrev terminalName : Simplicial.Map Simplicial.Point terminalNerve := Simplicial.vertex 0

/-- The terminal comparison moves the exact reindexed old boundary
    point to the exact new written boundary point. -/
def endpointHammockBoundaryMotion :
    Simplicial.Homotopy (movedEndpointHammockPoint u A a b)
      (boundaryHammock (next u A) (pullMember u a) (pullMember u b)) := by
  let h := postcompose (precompose (Simplicial.nerveHomotopy (Nerve.transformationHomotopy
    (graphTransition u A a b (Nerve.ordinal 0)))) terminalName) (entrance u A)
  have lower : ((terminalName.thenMap (Simplicial.nerveMap
      (constant (Nerve.ordinal 0) (endpointRoofs u A) (movedEndpointGraph u A a b)))).thenMap (entrance u A)) =
      movedEndpointHammockPoint u A a b := rfl
  have upper : ((terminalName.thenMap (Simplicial.nerveMap
      (constant (Nerve.ordinal 0) (endpointRoofs u A) (graphSection (boundary u A a b))))).thenMap (entrance u A)) =
      boundaryHammock (next u A) (pullMember u a) (pullMember u b) := HammockRoofWords.graphSection_reads _
  exact lower ▸ upper ▸ h

theorem endpointHammockConeTriangle_boundary {n : Nat} (x : Nerve.Simplex (oldRoofs A a b) n)
    (time : Nerve.OrdinalMap n 1) :
    (endpointHammockConeTriangle u A a b).apply (x, ⟨time.comp (face 0)⟩) =
      (endpointHammockBoundaryMotion u A a b).value PUnit.unit time := by
  unfold endpointHammockBoundaryMotion
  dsimp only
  erw [homotopy_transport_end_value]
  apply congrArg (entrance u A).apply
  have route : precomp (constant (oldRoofs A a b) (Nerve.ordinal 0) 0)
      (graphTransition u A a b (Nerve.ordinal 0)) = routeBetweenEndpointGraphs u A a b := rfl
  exact (SignatureSimplicialNerveTriangle.later_edge
    (routeToMovedEndpointGraph u A a b) (routeBetweenEndpointGraphs u A a b) x time).trans
    (congrArg (fun h => (Nerve.transformationHomotopy h).value x time) route.symm)

end
end SyntacticCwF.HoTTComprehension.Judgmental.Identities
