import CubicalSignatureScopedInverseLift
import CubicalSignatureBrownRelativeLimitKan
import CubicalSignatureBrownBoundaryAnchor

namespace NatCubical.Glue.Sections.SignatureRootedScopedRequest

open BoundSides (CubeSub)
open PrincipalMatching (SortCategory Diagram DiagramMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDiagramMatching (Shape)
open BrownBoundaryAnchor (Route)
open BrownMappingPaths (pathDiagram)
open BrownRelativeLimitKan (lower requests)
open SignatureScopedInverseLift (Scope Request Table solve solve_compare)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {J : SortCategory.{u,u}} (shape : Shape J)

def follow {i j k : shape.Node} (route : Route shape i j) (edge : shape.Edge j k) : Route shape i k :=
  match route with
  | .here => .there edge
  | .there first => .there (shape.compose first edge)

theorem follow_reads {i j k : shape.Node} (route : Route shape i j) (edge : shape.Edge j k) :
    (follow shape route edge).arrow = J.thenDo route.arrow (shape.arrow edge) := by
  cases route with
  | here => exact (J.id_then _).symm
  | there first => exact shape.arrow_compose first edge

/-- The original root together with every actual proper successor. -/
def below (i : shape.Node) : Scope shape where
  holds j := Nonempty (Route shape i j)
  closed edge seen := seen.elim fun route => ⟨follow shape route edge⟩

abbrev enters (i : shape.Node) : (below shape i).holds i := ⟨Route.here⟩

theorem restrict {i j : shape.Node} (edge : shape.Edge i j) (a : shape.Node) :
    (below shape j).holds a → (below shape i).holds a :=
  fun ⟨route⟩ => ⟨match route with
    | .here => .there edge
    | .there next => .there (shape.compose edge next)⟩

variable (thin : ∀ {i j : shape.Node}, Subsingleton (shape.Edge i j))

include thin in
theorem route_eq {i j : shape.Node} (first next : Route shape i j) : first = next := by
  cases first with
  | here =>
    cases next with
    | here => rfl
    | there edge => exact (Nat.lt_irrefl _ (shape.descends edge)).elim
  | there edge =>
    cases next with
    | here => exact (Nat.lt_irrefl _ (shape.descends edge)).elim
    | there later => exact congrArg Route.there (@Subsingleton.elim _ thin edge later)

def arrow {i j : shape.Node} (there : (below shape i).holds j) : J.Hom (shape.sort i) (shape.sort j) :=
  (Classical.choice there).arrow

include thin in
theorem arrow_here (i : shape.Node) : arrow shape (enters shape i) = J.id (shape.sort i) :=
  congrArg Route.arrow (route_eq shape (@thin) _ Route.here)

include thin in
theorem arrow_next {i j k : shape.Node} (edge : shape.Edge j k) (here : (below shape i).holds j) (there : (below shape i).holds k) :
    J.thenDo (arrow shape here) (shape.arrow edge) = arrow shape there :=
  (follow_reads shape (Classical.choice here) edge).symm.trans
    (congrArg Route.arrow (route_eq shape (@thin) _ _))

include thin in
theorem arrow_restrict {i j k : shape.Node} (edge : shape.Edge i j) (there : (below shape j).holds k) :
    J.thenDo (shape.arrow edge) (arrow shape there) = arrow shape (restrict shape edge k there) := by
  let orig : Route shape j k := Classical.choice there
  change J.thenDo (shape.arrow edge) orig.arrow = arrow shape (restrict shape edge k there)
  cases orig with
  | here => exact (J.then_id _).trans (congrArg Route.arrow (route_eq shape (@thin) (Route.there edge) _))
  | there next =>
    exact (shape.arrow_compose edge next).symm.trans
      (congrArg Route.arrow (route_eq shape (@thin) (Route.there (shape.compose edge next)) _))

variable {X Y : Diagram.{u,u,u} J} (f : DiagramMap X Y) (i : shape.Node) {cof : Cofibrations} {d : Nat}
  (extent : Extent d) (ok : cof.allows extent)
  (seed : ((requests f).carrier (shape.sort i)).At d)
  (wall : Partial ((pathDiagram X).carrier (shape.sort i)) extent)
  (read : CubeLifting.OnCube ((lower f).component (shape.sort i)) seed wall)

/-- Extend the actual whole lower-path request at one root to its
    entire principal inverse diagram by all original refinements. -/
def request : Request (lower f) (below shape i) cof d where
  extent := extent
  allowed := ok
  base _ there := ((requests f).arrow (arrow shape there)).apply seed
  steps edge here there := ((requests f).compose (arrow shape here) (shape.arrow edge) seed).trans
    (congrArg (fun ar => ((requests f).arrow ar).apply seed) (arrow_next shape (@thin) edge here there))
  wall _ there := CubeLifting.mapPartial ((pathDiagram X).arrow (arrow shape there)) wall
  over _ there := fun _ active => ((lower f).commutes (arrow shape there) (wall.value _ active)).symm.trans
    ((congrArg ((requests f).arrow (arrow shape there)).apply (read _ active)).trans (((requests f).arrow (arrow shape there)).natural seed _).symm)
  wall_steps {_ _} edge here there {_} _sub active := ((pathDiagram X).compose (arrow shape here) (shape.arrow edge) (wall.value _ active)).trans
    (congrArg (fun ar => ((pathDiagram X).arrow ar).apply (wall.value _ active)) (arrow_next shape (@thin) edge here there))

section Along

variable {j : shape.Node} (edge : shape.Edge i j)

abbrev nextSeed := ((requests f).arrow (shape.arrow edge)).apply seed
abbrev nextWall := CubeLifting.mapPartial ((pathDiagram X).arrow (shape.arrow edge)) wall

include read in
theorem nextRead : CubeLifting.OnCube ((lower f).component (shape.sort j)) (nextSeed shape f i seed edge) (nextWall shape i extent wall edge) :=
  fun sub active => ((lower f).commutes (shape.arrow edge) (wall.value sub active)).symm.trans
    ((congrArg ((requests f).arrow (shape.arrow edge)).apply (read sub active)).trans
      (((requests f).arrow (shape.arrow edge)).natural seed sub).symm)

private theorem face_identity : extent.pull (CubeSub.identity : CubeSub d d) = extent :=
  Extent.ext_holds fun next => Iff.of_eq (congrArg extent.holds (cube_left_identity next))

private theorem same_wall {e : Nat} {one two : CubeSub d e} (eq : one = two) (first : extent.holds one) (next : extent.holds two) :
    wall.value one first = wall.value two next := by
  cases eq
  rfl

/-- The root request restricted along a proper arrow is exactly the
    request formed directly at that successor. -/
theorem changeRoot : SignatureScopedInverseLift.Comparison
    (p := request shape (@thin) f i extent ok seed wall read)
    (request shape (@thin) f j extent ok (nextSeed shape f i seed edge) (nextWall shape i extent wall edge)
      (nextRead shape f i extent seed wall read edge)) CubeSub.identity where
  included := restrict shape edge
  extent := face_identity extent
  base k seen :=
    (((requests f).carrier (shape.sort k)).identity _).trans
      ((congrArg (fun ar => ((requests f).arrow ar).apply seed) (arrow_restrict shape (@thin) edge seen)).symm.trans
        (((requests f).compose (shape.arrow edge) (arrow shape seen) seed).symm))
  wall a there := Partial.values_heq (face_identity extent) fun {_} sub before after =>
    (congrArg ((pathDiagram X).arrow (arrow shape (restrict shape edge a there))).apply
      (same_wall shape i extent wall (cube_left_identity sub) before after)).trans
      ((congrArg (fun ar => ((pathDiagram X).arrow ar).apply (wall.value sub after)) (arrow_restrict shape (@thin) edge there)).symm.trans
        (((pathDiagram X).compose (shape.arrow edge) (arrow shape there) (wall.value sub after)).symm))

end Along

section Fill

local notation "Request" => request shape (@thin) f i extent ok seed wall read

private theorem base_here : (Request).base i (enters shape i) = seed :=
  (congrArg (fun move => ((requests f).arrow move).apply seed) (arrow_here shape (@thin) i)).trans
    ((requests f).identity seed)

private theorem wall_here {e : Nat} (sub : CubeSub d e) (active : extent.holds sub) :
    ((Request).wall i (enters shape i)).value sub active = wall.value sub active :=
  (congrArg (fun move => ((pathDiagram X).arrow move).apply (wall.value sub active)) (arrow_here shape (@thin) i)).trans
    ((pathDiagram X).identity (wall.value sub active))

variable {cut : Nat}
  (localLift : ∀ a, cut ≤ shape.rank a → UniformFillers (over := BrownDiagramMatching.relativeMatching shape (lower f) a) cof)
  (initial : Table (request shape (@thin) f i extent ok seed wall read) cut) (extra : Nat) (present : shape.rank i < cut+extra)

/-- Solve the original root path request by choosing all reachable
    paths at once with the specified boundary values held fixed. -/
def fillRoot : CubeLifting.Fill ((lower f).component (shape.sort i)) seed wall :=
  let root := (solve initial localLift extra).point i (enters shape i) present
  ⟨root.value, root.over.trans (base_here shape (@thin) f i extent ok seed wall read),
    fun sub active => (root.wall sub active).trans (wall_here shape (@thin) f i extent ok seed wall read sub active)⟩

variable {j : shape.Node} (edge : shape.Edge i j)

local notation "Child" => request shape (@thin) f j extent ok (nextSeed shape f i seed edge)
  (nextWall shape i extent wall edge) (nextRead shape f i extent seed wall read edge)
local notation "Compare" => changeRoot shape (@thin) f i extent ok seed wall read edge

variable (childInitial : Table (request shape (@thin) f j extent ok (nextSeed shape f i seed edge)
  (nextWall shape i extent wall edge) (nextRead shape f i extent seed wall read edge)) cut)
  (compatible : ∀ a (there : (below shape j).holds a) (hit : shape.rank a < cut),
    (initial.point a ((changeRoot shape (@thin) f i extent ok seed wall read edge).included a there) hit).value =
      (childInitial.point a there hit).value)

include compatible in
/-- Following a refinement of the input box gives the exact same path
    as the root construction at that successor when the held boundary
    paths have the same restrictions. -/
theorem fillRoot_descends :
    ((pathDiagram X).arrow (shape.arrow edge)).apply (fillRoot shape (@thin) f i extent ok seed wall read localLift initial extra present).value =
      (fillRoot shape (@thin) f j extent ok (nextSeed shape f i seed edge) (nextWall shape i extent wall edge)
        (nextRead shape f i extent seed wall read edge) localLift childInitial extra (Nat.lt_trans (shape.descends edge) present)).value := by
  let there := enters shape j
  let earlier := Nat.lt_trans (shape.descends edge) present
  let points := solve initial localLift extra
  let value := (points.point j ((Compare).included j there) earlier).value
  exact (points.natural edge (enters shape i) ((Compare).included j there) present earlier).trans
    ((((pathDiagram X).carrier (shape.sort j)).identity value).symm.trans
      (solve_compare initial localLift Child CubeSub.identity Compare childInitial
        (fun a ha proof => (((pathDiagram X).carrier (shape.sort a)).identity _).trans (compatible a ha proof)) extra j there earlier))

end Fill

end
end NatCubical.Glue.Sections.SignatureRootedScopedRequest
