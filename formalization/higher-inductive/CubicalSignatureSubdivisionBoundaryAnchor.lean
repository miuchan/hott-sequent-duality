import CubicalSignatureBrownDiagramMatching

namespace NatCubical.Glue.Sections.SignatureSubdivisionBoundaryAnchor

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDiagramMatching (Shape)

universe u

variable {V : Type u} (precedes : V → V → Prop)

/-- A simplex of the subdivision is a nonempty flag of faces. -/
structure Flag where
  vertices : List V
  nonempty : vertices ≠ []
  chain : vertices.Pairwise precedes

/-- Arrows in the inverse face poset select a subflag. -/
def category : SortCategory.{u,u} where
  Obj := Flag precedes
  Hom a b := ULift (PLift (b.vertices.Sublist a.vertices))
  id _ := ⟨⟨List.Sublist.refl _⟩⟩
  thenDo first next := ⟨⟨next.down.down.trans first.down.down⟩⟩
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

def inverseShape : Shape (category precedes) where
  Node := Flag precedes
  sort := id
  rank flag := flag.vertices.length
  Edge a b := ULift (PLift (b.vertices.Sublist a.vertices ∧ b.vertices.length < a.vertices.length))
  arrow edge := ⟨⟨edge.down.down.1⟩⟩
  compose first next := ⟨⟨next.down.down.1.trans first.down.down.1, Nat.lt_trans next.down.down.2 first.down.down.2⟩⟩
  arrow_compose _ _ := rfl
  descends edge := edge.down.down.2

variable {precedes}
  (boundary : V → Bool)

abbrev OnBoundary (flag : Flag precedes) : Prop := ∀ face ∈ flag.vertices, boundary face

theorem closed {first next : Flag precedes} (move : (category precedes).Hom first next)
    (fixed : OnBoundary boundary first) : OnBoundary boundary next :=
  fun face found => fixed face (move.down.down.subset found)

/-- The full subcomplex on the specified vertices meets each flag in
    one maximal subflag, if it meets the flag at all. -/
def largest (flag : Flag precedes) (existsFace : flag.vertices.filter boundary ≠ []) : Flag precedes where
  vertices := flag.vertices.filter boundary
  nonempty := existsFace
  chain := flag.chain.sublist List.filter_sublist

theorem largest_boundary (flag : Flag precedes) (existsFace : flag.vertices.filter boundary ≠ []) :
    OnBoundary boundary (largest boundary flag existsFace) :=
  fun _ found => (List.mem_filter.mp found).2

abbrev toLargest (flag : Flag precedes) (existsFace : flag.vertices.filter boundary ≠ []) :
    (category precedes).Hom flag (largest boundary flag existsFace) := ⟨⟨List.filter_sublist⟩⟩

def route {flag other : Flag precedes} (existsFace : flag.vertices.filter boundary ≠ [])
    (move : (category precedes).Hom flag other) (fixed : OnBoundary boundary other) :
    (category precedes).Hom (largest boundary flag existsFace) other :=
  ⟨⟨(List.filter_eq_self.mpr fixed) ▸ (move.down.down.filter boundary)⟩⟩

theorem route_exact {flag other : Flag precedes} (existsFace : flag.vertices.filter boundary ≠ [])
    (move : (category precedes).Hom flag other) (fixed : OnBoundary boundary other) :
    (category precedes).thenDo (toLargest boundary flag existsFace) (route boundary existsFace move fixed) = move := rfl

theorem route_composes {flag other next : Flag precedes} (existsFace : flag.vertices.filter boundary ≠ [])
    (move : (category precedes).Hom flag other) (fixed : OnBoundary boundary other)
    (further : (category precedes).Hom other next) :
    (category precedes).thenDo (route boundary existsFace move fixed) further =
      route boundary existsFace ((category precedes).thenDo move further) (closed boundary further fixed) := rfl

theorem reaches_boundary {flag other : Flag precedes} (move : (category precedes).Hom flag other)
    (fixed : OnBoundary boundary other) : flag.vertices.filter boundary ≠ [] := by
  intro missing
  have sub := move.down.down.filter boundary
  rw [List.filter_eq_self.mpr fixed, missing] at sub
  exact other.nonempty (List.eq_nil_of_sublist_nil sub)

end NatCubical.Glue.Sections.SignatureSubdivisionBoundaryAnchor
