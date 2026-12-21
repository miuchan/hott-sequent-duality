import CubicalSignatureBrownDiagramMatching

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownBoundaryAnchor

open PrincipalMatching (SortCategory Diagram DiagramMap)

universe u

variable {J : SortCategory.{u,u}} (shape : BrownDiagramMatching.Shape J)

/-- The arrow from an anchor is its identity or an actual proper edge. -/
inductive Route (anchor : shape.Node) : shape.Node → Type u
  | here : Route anchor anchor
  | there {i : shape.Node} : shape.Edge anchor i → Route anchor i

namespace Route

variable {shape} {anchor i : shape.Node} (route : Route shape anchor i)

/-- Read the actual arrow of the original strict diagram. -/
def arrow : J.Hom (shape.sort anchor) (shape.sort i) :=
  match route with
  | .here => J.id _
  | .there edge => shape.arrow edge

end Route

/-- Every node of the fixed boundary is reached by the same anchor,
    with all actual fixed refinement triangles retained. -/
structure Cone (cut : Nat) where
  anchor : shape.Node
  present : shape.rank anchor < cut
  route : ∀ i, shape.rank i < cut → Route shape anchor i
  identity : (route anchor present).arrow = J.id (shape.sort anchor)
  natural : ∀ {i j : shape.Node} (edge : shape.Edge i j) (first : shape.rank i < cut) (next : shape.rank j < cut),
    J.thenDo (route i first).arrow (shape.arrow edge) = (route j next).arrow

variable {shape} {cut : Nat} (cone : Cone shape cut) (X : Diagram.{u,u,u} J)

/-- The sole anchor value determines the actual boundary coordinate. -/
abbrev atNode {d : Nat} (value : (X.carrier (shape.sort cone.anchor)).At d) (i : shape.Node) (here : shape.rank i < cut) :=
  (X.arrow (cone.route i here).arrow).apply value

theorem at_anchor {d : Nat} (value : (X.carrier (shape.sort cone.anchor)).At d) :
    atNode cone X value cone.anchor cone.present = value :=
  (congrArg (fun arrow => (X.arrow arrow).apply value) cone.identity).trans (X.identity value)

theorem at_edge {i j : shape.Node} (edge : shape.Edge i j) (first : shape.rank i < cut) (next : shape.rank j < cut)
    {d : Nat} (value : (X.carrier (shape.sort cone.anchor)).At d) :
    (X.arrow (shape.arrow edge)).apply (atNode cone X value i first) = atNode cone X value j next :=
  (X.compose (cone.route i first).arrow (shape.arrow edge) value).trans
    (congrArg (fun arrow => (X.arrow arrow).apply value) (cone.natural edge first next))

/-- A compatible boundary table evaluates exactly along every routed
    edge, so projection to the single anchor reflects the entire table. -/
theorem read_at {d : Nat} (table : ∀ i, shape.rank i < cut → (X.carrier (shape.sort i)).At d)
    (compatible : ∀ {i j : shape.Node} (edge : shape.Edge i j) (first : shape.rank i < cut) (next : shape.rank j < cut),
      (X.arrow (shape.arrow edge)).apply (table i first) = table j next)
    (i : shape.Node) (here : shape.rank i < cut) :
    atNode cone X (table cone.anchor cone.present) i here = table i here := by
  let path := cone.route i here
  change (X.arrow path.arrow).apply (table cone.anchor cone.present) = table i here
  cases path with
  | here => exact X.identity _
  | there edge => exact compatible edge cone.present here

variable (Y : Diagram.{u,u,u} J) (f : DiagramMap X Y)

/-- The anchor's profile equation implies every prescribed boundary
    profile equation, by strict naturality and the literal cone routes. -/
theorem read_profile {d : Nat} (profile : ∀ i, shape.rank i < cut → (Y.carrier (shape.sort i)).At d)
    (compatible : ∀ {i j : shape.Node} (edge : shape.Edge i j) (first : shape.rank i < cut) (next : shape.rank j < cut),
      (Y.arrow (shape.arrow edge)).apply (profile i first) = profile j next)
    (value : (X.carrier (shape.sort cone.anchor)).At d)
    (reads : (f.component (shape.sort cone.anchor)).apply value = profile cone.anchor cone.present)
    (i : shape.Node) (here : shape.rank i < cut) :
    (f.component (shape.sort i)).apply (atNode cone X value i here) = profile i here :=
  (f.commutes (cone.route i here).arrow value).symm.trans
    ((congrArg (Y.arrow (cone.route i here).arrow).apply reads).trans
      (read_at cone Y profile (@compatible) i here))

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownBoundaryAnchor
