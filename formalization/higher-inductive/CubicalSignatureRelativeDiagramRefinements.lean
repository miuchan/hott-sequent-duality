import CubicalSignatureFiniteDiagramRefinements

namespace NatCubical.Glue.Sections.SignatureRelativeDiagramRefinements

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (HypercoverSystem)
open RoofLocalization (Functor Inverse Transformation)
open SignatureFiniteDiagramRefinements (FiniteOutgoing Outgoing)
open RoofNerves

universe u v w x

variable {D : SortCategory.{u,v}} {J : SortCategory.{w,x}}

/-- An explicit isomorphism used to identify an already prescribed object
    with its replacement. -/
private structure Chart (target : D.Obj) where
  source : D.Obj
  forward : D.Hom source target
  iso : Inverse forward

section Transport

local infixr:70 " ≫ " => D.thenDo
variable {first next : Functor J D} (change : Transformation first next)
  (boundary : J.Obj → Prop) [DecidablePred boundary]
  (inverted : ∀ i, boundary i → Inverse (change.component i))

private def chart (i : J.Obj) : Chart (first.obj i) :=
  if h : boundary i then
    ⟨next.obj i, (inverted i h).inv, ⟨change.component i, (inverted i h).inv_forward, (inverted i h).forward_inv⟩⟩
  else
    ⟨first.obj i, D.id (first.obj i), ⟨D.id _, D.id_then _, D.id_then _⟩⟩

local notation "C(" i ")" => chart change boundary inverted i

private theorem chart_at (i : J.Obj) (atBoundary : boundary i) :
    C(i) =
      ⟨next.obj i, (inverted i atBoundary).inv,
        ⟨change.component i, (inverted i atBoundary).inv_forward, (inverted i atBoundary).forward_inv⟩⟩ := by
  unfold chart
  exact dite_eq_left atBoundary

private def transportMap {i j : J.Obj} (edge : J.Hom i j) : D.Hom C(i).source C(j).source :=
  C(i).forward ≫ (first.map edge ≫ C(j).iso.inv)

private theorem reads {i j : J.Obj} (edge : J.Hom i j) :
    transportMap change boundary inverted edge ≫ C(j).forward = C(i).forward ≫ first.map edge := by
  unfold transportMap
  rw [D.assoc, D.assoc, C(j).iso.inv_forward, D.then_id]

def relative : Functor J D where
  obj i := C(i).source
  map := transportMap change boundary inverted
  map_id i := by
    unfold transportMap
    rw [first.map_id, D.id_then, C(i).iso.forward_inv]
  map_comp {i j k} firstEdge nextEdge := by
    apply Inverse.cancel_right C(k).iso
    let start := transportMap change boundary inverted firstEdge
    let finish := transportMap change boundary inverted nextEdge
    have firstRead := reads change boundary inverted firstEdge
    have nextRead := reads change boundary inverted nextEdge
    calc
      transportMap change boundary inverted (J.thenDo firstEdge nextEdge) ≫ C(k).forward =
          C(i).forward ≫ first.map (J.thenDo firstEdge nextEdge) := reads change boundary inverted _
      _ = C(i).forward ≫ (first.map firstEdge ≫ first.map nextEdge) := congrArg (D.thenDo C(i).forward) (first.map_comp _ _)
      _ = (C(i).forward ≫ first.map firstEdge) ≫ first.map nextEdge := (D.assoc _ _ _).symm
      _ = (start ≫ C(j).forward) ≫ first.map nextEdge :=
        congrArg (fun arrow => arrow ≫ first.map nextEdge) firstRead.symm
      _ = start ≫ (C(j).forward ≫ first.map nextEdge) := D.assoc _ _ _
      _ = start ≫ (finish ≫ C(k).forward) := congrArg (D.thenDo start) nextRead.symm
      _ = (start ≫ finish) ≫ C(k).forward := (D.assoc _ _ _).symm

private def relativeComponent (i : J.Obj) :
    D.Hom ((relative change boundary inverted).obj i) (next.obj i) :=
  C(i).forward ≫ change.component i

def comparison : Transformation (relative change boundary inverted) next where
  component := relativeComponent change boundary inverted
  natural {i j} edge := by
    change transportMap change boundary inverted edge ≫ (C(j).forward ≫ change.component j) =
      (C(i).forward ≫ change.component i) ≫ next.map edge
    rw [← D.assoc, reads, D.assoc, change.natural, ← D.assoc]

private def toRefined : Transformation (relative change boundary inverted) first where
  component i := C(i).forward
  natural := reads change boundary inverted

theorem object_at (i : J.Obj) (atBoundary : boundary i) :
    (relative change boundary inverted).obj i = next.obj i :=
  congrArg Chart.source (chart_at change boundary inverted i atBoundary)

theorem component_at (i : J.Obj) (atBoundary : boundary i) :
    HEq ((comparison change boundary inverted).component i) (D.id (next.obj i)) := by
  have chartRead {C' : Chart (first.obj i)} (same : C' =
      ⟨next.obj i, (inverted i atBoundary).inv,
        ⟨change.component i, (inverted i atBoundary).inv_forward, (inverted i atBoundary).forward_inv⟩⟩) :
      HEq (C'.forward ≫ change.component i) (D.id (next.obj i)) := by
    cases same
    exact heq_of_eq (inverted i atBoundary).inv_forward
  exact chartRead (chart_at change boundary inverted i atBoundary)

theorem map_at {i j : J.Obj} (edge : J.Hom i j) (firstOn : boundary i) (nextOn : boundary j) :
    HEq ((relative change boundary inverted).map edge) (next.map edge) := by
  have mapRead {Cᵢ : Chart (first.obj i)} {Cⱼ : Chart (first.obj j)}
      (sameFirst : Cᵢ = ⟨next.obj i, (inverted i firstOn).inv,
        ⟨change.component i, (inverted i firstOn).inv_forward, (inverted i firstOn).forward_inv⟩⟩)
      (sameNext : Cⱼ = ⟨next.obj j, (inverted j nextOn).inv,
        ⟨change.component j, (inverted j nextOn).inv_forward, (inverted j nextOn).forward_inv⟩⟩) :
      HEq (Cᵢ.forward ≫ (first.map edge ≫ Cⱼ.iso.inv)) (next.map edge) := by
    cases sameFirst
    cases sameNext
    apply heq_of_eq
    change (inverted i firstOn).inv ≫ (first.map edge ≫ change.component j) = next.map edge
    rw [change.natural, ← D.assoc, (inverted i firstOn).inv_forward, D.id_then]
  exact mapRead (chart_at change boundary inverted i firstOn) (chart_at change boundary inverted j nextOn)

private theorem functors_equal {A : SortCategory} {F G : Functor A D}
    (vertices : F.obj = G.obj)
    (edges : ∀ {a b : A.Obj} (f : A.Hom a b), HEq (F.map f) (G.map f)) : F = G := by
  cases F with
  | mk verticesF edgesF identitiesF compsF =>
    cases G with
    | mk verticesG edgesG identitiesG compsG =>
      cases vertices
      have same : @edgesF = @edgesG := by
        funext a b edge
        exact eq_of_heq (edges edge)
      cases same
      rfl

/-- The restriction to any diagram in the prescribed boundary
    agrees with the original functor on objects and maps. -/
theorem restriction_eq {A : SortCategory} (shape : Functor A J) (inside : ∀ a, boundary (shape.obj a)) :
    shape.comp (relative change boundary inverted) = shape.comp next :=
  functors_equal (funext fun a => object_at change boundary inverted (shape.obj a) (inside a))
    (fun {a b} edge => map_at change boundary inverted (shape.map edge) (inside a) (inside b))

theorem marked_component (W : ∀ {A B : D.Obj}, D.Hom A B → Prop)
    (system : HypercoverSystem W) (marked : ∀ i, W (change.component i)) (i : J.Obj) :
    W ((comparison change boundary inverted).component i) :=
  system.composition (system.isomorphisms ⟨C(i).iso⟩) (marked i)

abbrev homotopy := Nerve.transformationHomotopy (comparison change boundary inverted)

end Transport

section Finite

variable (W : ∀ {A B : D.Obj}, D.Hom A B → Prop) (system : HypercoverSystem W) (number : FiniteOutgoing J)
  (diagram : Functor J D) (sources : J.Obj → D.Obj)
  (cover : ∀ i, D.Hom (sources i) (diagram.obj i)) (marked : ∀ i, W (cover i))
  (boundary : J.Obj → Prop) [DecidablePred boundary]
  (closed : ∀ {i j}, J.Hom i j → boundary i → boundary j)
  (inverted : ∀ i, boundary i → Inverse (cover i))

private abbrev comparisonAt := SignatureFiniteDiagramRefinements.comparison W system number diagram sources cover marked

private def inverseAt (i : J.Obj) (atBoundary : boundary i) :
    Inverse ((comparisonAt W system number diagram sources cover marked).component i) :=
  SignatureFiniteDiagramRefinements.inverseAt W system number diagram sources cover marked i
    (fun key => inverted key.1 (closed key.2 atBoundary))

/-- Fix a forward-closed boundary exactly when its given covers are
    invertible. Every original edge is allowed in the other part. -/
abbrev relativeFinite := relative (comparisonAt W system number diagram sources cover marked) boundary
  (inverseAt W system number diagram sources cover marked boundary (@closed) inverted)

abbrev relativeComparison := comparison (comparisonAt W system number diagram sources cover marked) boundary
  (inverseAt W system number diagram sources cover marked boundary (@closed) inverted)

abbrev relativeObjectAt := object_at (comparisonAt W system number diagram sources cover marked) boundary
  (inverseAt W system number diagram sources cover marked boundary (@closed) inverted)

abbrev relativeMapAt := @map_at _ _ _ _ (comparisonAt W system number diagram sources cover marked) boundary _
  (inverseAt W system number diagram sources cover marked boundary (@closed) inverted)

abbrev relativeComponentAt := component_at (comparisonAt W system number diagram sources cover marked) boundary
  (inverseAt W system number diagram sources cover marked boundary (@closed) inverted)

abbrev relativeRestriction {A : SortCategory} (shape : Functor A J) :=
  restriction_eq (comparisonAt W system number diagram sources cover marked) boundary
    (inverseAt W system number diagram sources cover marked boundary (@closed) inverted) shape

abbrev relativeMarked := marked_component (comparisonAt W system number diagram sources cover marked) boundary
  (inverseAt W system number diagram sources cover marked boundary (@closed) inverted) W system
  (SignatureFiniteDiagramRefinements.projection_marked W system number diagram sources cover marked)

private abbrev carried := toRefined (comparisonAt W system number diagram sources cover marked) boundary
  (inverseAt W system number diagram sources cover marked boundary (@closed) inverted)

/-- Read a prescribed target cover after fixing the boundary exactly. -/
def relativeBranch {i j : J.Obj} (edge : J.Hom i j) :
    D.Hom ((relativeFinite W system number diagram sources cover marked boundary (@closed) inverted).obj i) (sources j) :=
  D.thenDo ((carried W system number diagram sources cover marked boundary (@closed) inverted).component i)
    (SignatureFiniteDiagramRefinements.branch W system number diagram sources cover marked edge)

theorem relativeBranch_triangle {i j : J.Obj} (edge : J.Hom i j) :
    D.thenDo (relativeBranch W system number diagram sources cover marked boundary (@closed) inverted edge) (cover j) =
    D.thenDo ((relativeComparison W system number diagram sources cover marked boundary (@closed) inverted).component i)
      (diagram.map edge) := by
  let c := carried W system number diagram sources cover marked boundary (@closed) inverted
  let branch := SignatureFiniteDiagramRefinements.branch W system number diagram sources cover marked edge
  have square := SignatureFiniteDiagramRefinements.branch_square W system number diagram sources cover marked edge
  exact (D.assoc (c.component i) branch (cover j)).trans
    ((congrArg (D.thenDo (c.component i)) square).trans (D.assoc _ _ _).symm)

theorem relativeBranch_compose {i j k : J.Obj} (first : J.Hom i j) (next : J.Hom j k) :
    D.thenDo ((relativeFinite W system number diagram sources cover marked boundary (@closed) inverted).map first)
      (relativeBranch W system number diagram sources cover marked boundary (@closed) inverted next) =
    relativeBranch W system number diagram sources cover marked boundary (@closed) inverted (J.thenDo first next) := by
  let c := carried W system number diagram sources cover marked boundary (@closed) inverted
  let branch := @SignatureFiniteDiagramRefinements.branch D J W system number diagram sources cover marked
  have compatible := SignatureFiniteDiagramRefinements.action_branch W system number diagram sources cover marked first next
  exact (D.assoc _ (c.component j) (branch next)).symm.trans
    ((congrArg (fun map => D.thenDo map (branch next)) (c.natural first)).trans
      ((D.assoc (c.component i) _ (branch next)).trans (congrArg (D.thenDo (c.component i)) compatible)))

end Finite
end NatCubical.Glue.Sections.SignatureRelativeDiagramRefinements
