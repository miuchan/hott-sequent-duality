import CubicalSignatureSubdivisionBoundaryAnchor
import CubicalSignatureNativeRelativeReedyRoofRendering

namespace NatCubical.Glue.Sections.SignatureSubdivisionBoundaryCatalogue

open PrincipalMatching (SortCategory)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles renaming category → roofCategory
open SignatureNativeReedyBoundaryCompletion (boundaryFirst before_boundary)
open SignatureNativeReedyRoofBoundaryKan (complete)
open SignatureNativeRelativeReedyReplacement (predecessorShape)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase)
open SignatureSubdivisionBoundaryAnchor (Flag inverseShape category OnBoundary closed largest largest_boundary route reaches_boundary)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownBoundaryAnchor (Cone Route)
open BrownOutgoingMatchingKan (Assoc Factor)
open RoofLocalization (Functor)

universe u m

noncomputable section

section Routes

variable {J : SortCategory.{m,m}} {shape : BrownDiagramMatching.Shape J}

private theorem route_unique (unique : ∀ {i j : shape.Node}, Subsingleton (shape.Edge i j))
    {a i : shape.Node} (first next : Route shape a i) : first = next := by
  cases first with
  | here =>
    cases next with
    | here => rfl
    | there e => exact False.elim (Nat.lt_irrefl _ (shape.descends e))
  | there f =>
    cases next with
    | here => exact False.elim (Nat.lt_irrefl _ (shape.descends f))
    | there g => exact congrArg Route.there (Subsingleton.elim (h := unique) f g)

private def follow {a i j : shape.Node} (route : Route shape a i) (further : shape.Edge i j) : Route shape a j :=
  match route with
  | .here => .there further
  | .there before => .there (shape.compose before further)

private theorem follow_reads {a i j : shape.Node} (route : Route shape a i) (further : shape.Edge i j) :
    (follow route further).arrow = J.thenDo route.arrow (shape.arrow further) := by
  cases route with
  | here => exact (J.id_then _).symm
  | there first => exact shape.arrow_compose first further

private def anchoredCone (unique : ∀ {i j : shape.Node}, Subsingleton (shape.Edge i j))
    {cut : Nat} (a : shape.Node) (hit : shape.rank a < cut)
    (ways : ∀ i, shape.rank i < cut → Route shape a i) : Cone shape cut where
  anchor := a
  present := hit
  route := ways
  identity := congrArg Route.arrow (route_unique unique (ways a hit) Route.here)
  natural further first next := (follow_reads (ways _ first) further).symm.trans
    (congrArg Route.arrow (route_unique unique (follow (ways _ first) further) (ways _ next)))

end Routes

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}
  {V : Type (u+1)} (precedes : V → V → Prop) (boundary : V → Bool)
  (diagram : Functor (category precedes) (roofCategory arity cell X Y))

/-- Keep the original flags, proper subflags and factorization triangles
    while reading their actual geometric roofs through the given functor. -/
def roofShape : BrownDiagramMatching.Shape (roofCategory arity cell X Y) where
  Node := Flag precedes
  sort := diagram.obj
  rank := (inverseShape precedes).rank
  Edge := (inverseShape precedes).Edge
  arrow e := diagram.map ((inverseShape precedes).arrow e)
  compose := (inverseShape precedes).compose
  arrow_compose first next := (congrArg diagram.map ((inverseShape precedes).arrow_compose first next)).trans
    (diagram.map_comp ((inverseShape precedes).arrow first) ((inverseShape precedes).arrow next))
  descends := (inverseShape precedes).descends

private instance flagBoundary : DecidablePred (OnBoundary (precedes := precedes) boundary) :=
  fun flag => List.decidableBAll (fun face => boundary face = true) flag.vertices

private theorem boundary_closed {i j : Flag precedes} (edge : (roofShape arity cell precedes diagram).Edge i j)
    (fixed : OnBoundary boundary i) : OnBoundary boundary j :=
  closed boundary ((inverseShape precedes).arrow edge) fixed

variable (cut : Nat) (boundaryBound : ∀ i : Flag precedes, OnBoundary boundary i → i.vertices.length < cut)

/-- The specified forward-closed subcomplex appears in the exact kept
    rank interval of the original relative Reedy replacement. -/
def shape : BrownDiagramMatching.Shape (roofCategory arity cell X Y) :=
  boundaryFirst (roofShape arity cell precedes diagram) (OnBoundary boundary)
    (@boundary_closed K P arity cell X Y V precedes boundary diagram) cut boundaryBound

theorem boundary_iff (i : Flag precedes) : (shape arity cell precedes boundary diagram cut boundaryBound).rank i < cut ↔ OnBoundary boundary i :=
  before_boundary (roofShape arity cell precedes diagram) (OnBoundary boundary)
    (@boundary_closed K P arity cell X Y V precedes boundary diagram) cut boundaryBound i

private theorem flag_eq {a b : Flag precedes} (same : a.vertices = b.vertices) : a = b := by
  cases a
  cases b
  cases same
  rfl

private abbrev index := shape arity cell precedes boundary diagram cut boundaryBound

private theorem edge_unique {i j : (index arity cell precedes boundary diagram cut boundaryBound).Node}
    (left right : (index arity cell precedes boundary diagram cut boundaryBound).Edge i j) : left = right :=
  @Subsingleton.elim (ULift.{u+1,0} (PLift (j.vertices.Sublist i.vertices ∧ j.vertices.length < i.vertices.length)))
    inferInstance left right

theorem assoc : Assoc (shape arity cell precedes boundary diagram cut boundaryBound) := by
  intro _ _ _ _ first next last
  exact edge_unique arity cell precedes boundary diagram cut boundaryBound _ _

variable (extra : Nat) (i : (index arity cell precedes boundary diagram cut boundaryBound).Node)
  (here : (index arity cell precedes boundary diagram cut boundaryBound).rank i < cut+extra)

private abbrev filled := complete arity cell (index arity cell precedes boundary diagram cut boundaryBound) cut extra
private abbrev outgoing := predecessorShape (filled arity cell precedes boundary diagram cut boundaryBound extra)
  (assoc arity cell precedes boundary diagram cut boundaryBound) (Nat.le_of_lt here)

include here in
private theorem outgoing_unique {a b : (outgoing arity cell precedes boundary diagram cut boundaryBound extra i here).Node}
    (first next : (outgoing arity cell precedes boundary diagram cut boundaryBound extra i here).Edge a b) : first = next := by
  rcases first with ⟨f, reads⟩
  rcases next with ⟨g, nextReads⟩
  cases edge_unique arity cell precedes boundary diagram cut boundaryBound f g
  rfl

variable (interior : cut ≤ (index arity cell precedes boundary diagram cut boundaryBound).rank i)
  (nonempty : i.vertices.filter boundary ≠ [])

include interior in
private theorem largest_proper : (largest boundary i nonempty).vertices.length < i.vertices.length := by
  have sub : (largest boundary i nonempty).vertices.Sublist i.vertices := List.filter_sublist
  apply Nat.lt_of_le_of_ne sub.length_le
  intro same
  have fixed := (List.filter_eq_self.mp (sub.eq_of_length same))
  exact (Nat.not_lt_of_ge interior) ((boundary_iff arity cell precedes boundary diagram cut boundaryBound i).mpr fixed)

private abbrev anchor : (outgoing arity cell precedes boundary diagram cut boundaryBound extra i here).Node :=
  ⟨largest boundary i nonempty,
    ⟨⟨List.filter_sublist, largest_proper arity cell precedes boundary diagram cut boundaryBound i interior nonempty⟩⟩⟩

private theorem anchor_present : (outgoing arity cell precedes boundary diagram cut boundaryBound extra i here).rank
    (anchor arity cell precedes boundary diagram cut boundaryBound extra i here interior nonempty) < cut :=
  (boundary_iff arity cell precedes boundary diagram cut boundaryBound _).mpr (largest_boundary boundary i nonempty)

private def ways (slot : (outgoing arity cell precedes boundary diagram cut boundaryBound extra i here).Node)
    (hit : (outgoing arity cell precedes boundary diagram cut boundaryBound extra i here).rank slot < cut) :
    Route (outgoing arity cell precedes boundary diagram cut boundaryBound extra i here)
      (anchor arity cell precedes boundary diagram cut boundaryBound extra i here interior nonempty) slot := by
  rcases slot with ⟨j, edge⟩
  let b := largest boundary i nonempty
  let chosen := anchor arity cell precedes boundary diagram cut boundaryBound extra i here interior nonempty
  by_cases same : j = b
  · subst j
    have exactSlot : chosen = ⟨b, edge⟩ := by
      have step : chosen.2 = edge := edge_unique arity cell precedes boundary diagram cut boundaryBound _ _
      exact Sigma.ext rfl (heq_of_eq step)
    exact exactSlot ▸ Route.here
  · have fixed := (boundary_iff arity cell precedes boundary diagram cut boundaryBound j).mp hit
    let sub := (route boundary nonempty ((inverseShape precedes).arrow edge) fixed).down.down
    have proper : j.vertices.length < b.vertices.length := Nat.lt_of_le_of_ne sub.length_le
      (fun eq => same (flag_eq precedes (sub.eq_of_length eq)))
    let step : (index arity cell precedes boundary diagram cut boundaryBound).Edge b j := ⟨⟨sub, proper⟩⟩
    let factor : (outgoing arity cell precedes boundary diagram cut boundaryBound extra i here).Edge chosen ⟨j, edge⟩ :=
      ⟨step, edge_unique arity cell precedes boundary diagram cut boundaryBound _ _⟩
    exact Route.there factor

/-- The actual predecessor matching diagram has one coherent boundary
    cone whenever the interior flag meets the specified subcomplex. -/
def boundaryCone : Cone (outgoing arity cell precedes boundary diagram cut boundaryBound extra i here) cut :=
  anchoredCone (fun {_ _} => ⟨outgoing_unique arity cell precedes boundary diagram cut boundaryBound extra i here⟩)
    (anchor arity cell precedes boundary diagram cut boundaryBound extra i here interior nonempty)
    (anchor_present arity cell precedes boundary diagram cut boundaryBound extra i here interior nonempty)
    (ways arity cell precedes boundary diagram cut boundaryBound extra i here interior nonempty)

/-- The anchor is literally the maximal boundary subflag of the root. -/
theorem anchor_flag :
    (boundaryCone arity cell precedes boundary diagram cut boundaryBound extra i here interior nonempty).anchor.1 =
      largest boundary i nonempty := rfl

/-- For every interior flag, discharge the real relative roof boundary
    test. A nonempty boundary subflag gives the one actual anchor; an
    empty subflag excludes every reached boundary object. -/
def coverage : BoundaryCase arity cell (index arity cell precedes boundary diagram cut boundaryBound)
    (assoc arity cell precedes boundary diagram cut boundaryBound) cut extra i here :=
  if met : i.vertices.filter boundary ≠ [] then
    .anchored (boundaryCone arity cell precedes boundary diagram cut boundaryBound extra i here interior met)
  else .absent (fun {j} edge hit => met (reaches_boundary boundary ((inverseShape precedes).arrow edge)
    ((boundary_iff arity cell precedes boundary diagram cut boundaryBound j).mp hit)))

/-- An original length bound gives an explicit bound after the boundary
    regrading. -/
theorem rank_bound (lengthBound : ∀ j : Flag precedes, j.vertices.length < extra) (j : Flag precedes) :
    (index arity cell precedes boundary diagram cut boundaryBound).rank j < cut + extra := by
  change (if OnBoundary boundary j then j.vertices.length else cut + j.vertices.length) < cut+extra
  by_cases fixed : OnBoundary boundary j
  · rw [ite_eq_left fixed]
    exact Nat.lt_of_lt_of_le (boundaryBound j fixed) (Nat.le_add_right cut extra)
  · rw [ite_eq_right fixed]
    exact Nat.add_lt_add_left (lengthBound j) cut

end
end NatCubical.Glue.Sections.SignatureSubdivisionBoundaryCatalogue
