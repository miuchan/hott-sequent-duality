import CubicalSignatureNativeRelativeReedyRoofRendering
import CubicalSignatureNativeRelativeRoofRenderingMaps

namespace NatCubical.Glue.Sections.SignatureNativeRelativeReedyRoofDiagram

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles (category)
open SignatureNativeReedyRoofBoundaryKan (start complete projects)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase atNode entry)
open SignatureNativeRelativeRoofRenderingMaps (Move prefixMove prefix_rawFamily)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open SignatureNativeRelativeReedyReplacement (Entry freeRelative)
open SignatureNativeSmallAttachmentRoofConnector (Marks)
open SignatureNativeRoofExteriorProfiles (carriers profiles requests)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownOutgoingMatchingKan (Assoc)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}
  (shape : BrownDiagramMatching.Shape (category arity cell X Y)) (assoc : Assoc shape) (cut extra : Nat)
  (boundaryLeft : ∀ j, shape.rank j < cut →
    (shape.sort j).left.display.value.Preserves (shape.sort j).apex.family.kan X.family.kan)
  (boundaryRight : ∀ j, shape.rank j < cut →
    (shape.sort j).right.display.value.Preserves (shape.sort j).apex.family.kan Y.family.kan)
  (boundaryEdges : ∀ {j k : shape.Node} (edge : shape.Edge j k), shape.rank j < cut →
    (shape.arrow edge).value.display.value.Preserves (shape.sort j).apex.family.kan (shape.sort k).apex.family.kan)
  (smallArity : ∀ old : P.models.Obj, Small.{u} (arity.space old))
  (smallSlots : ∀ j, SmallAt.{u} (Σ k, shape.Edge j k))
  (bound : ∀ i, shape.rank i < cut+extra)
  (coverage : ∀ i, cut ≤ shape.rank i → BoundaryCase arity cell shape assoc cut extra i (bound i))

private abbrev raw := complete arity cell shape cut extra

abbrev rendering (i : shape.Node) :=
  atNode arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i

abbrev roof (i : shape.Node) :=
  SignatureNativeRelativeReedyRoofRendering.roof arity cell shape assoc cut extra
    boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i

/-- The original roof refines its actual relative completion at every vertex. -/
abbrev lower (i : shape.Node) :=
  SignatureNativeRelativeRoofRendering.refinement arity cell (entry arity cell shape cut extra bound i).unit
    (entry arity cell shape cut extra bound i).index
    (rendering arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i)

variable {i j : shape.Node} (edge : shape.Edge i j)

abbrev rawMove := prefixMove arity cell (raw arity cell shape cut extra) edge (bound i) (bound j)

/-- Render the actual relative completion arrow with both strict exterior triangles. -/
def map : (category arity cell X Y).Hom
    (roof arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i)
    (roof arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage j) :=
  SignatureNativeRelativeRoofRenderingMaps.map arity cell
    (rendering arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i)
    (rendering arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage j)
    (shape.arrow edge) (rawMove arity cell shape cut extra bound edge)

theorem map_decode :
    (map arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage edge).value.value.thenMap
      (rendering arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage j).chart.decode.value =
    (rendering arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i).chart.decode.value.thenMap
      ((raw arity cell shape cut extra).move edge (bound i) (bound j)) :=
  SignatureNativeRelativeRoofRenderingMaps.map_decode arity cell
    (rendering arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i)
    (rendering arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage j)
    (shape.arrow edge) (rawMove arity cell shape cut extra bound edge)

theorem map_preserves :
    (map arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage edge).value.display.value.Preserves
      (roof arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i).apex.family.kan
      (roof arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage j).apex.family.kan :=
  SignatureNativeRelativeRoofRenderingMaps.map_preserves arity cell
    (rendering arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i)
    (rendering arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage j)
    (shape.arrow edge) (rawMove arity cell shape cut extra bound edge)
    ((prefix_rawFamily arity cell (raw arity cell shape cut extra) edge (bound i) (bound j)).symm ▸
      SignatureNativeReedyRoofBoundaryKan.preserves arity cell shape cut boundaryLeft boundaryRight (@boundaryEdges) extra edge (bound i) (bound j))

theorem lower_natural :
    (category arity cell X Y).thenDo
      (lower arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i)
      (map arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage edge) =
    (category arity cell X Y).thenDo (shape.arrow edge)
      (lower arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage j) :=
  SignatureNativeRelativeRoofRenderingMaps.refinement_natural arity cell
    (rendering arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i)
    (rendering arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage j)
    (shape.arrow edge) (rawMove arity cell shape cut extra bound edge)

theorem left_preserves (i : shape.Node) :
    (roof arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i).left.display.value.Preserves
      (roof arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i).apex.family.kan
      X.family.kan :=
  SignatureNativeRelativeRoofRendering.left_preserves arity cell
    (rendering arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i).chart
    (entry arity cell shape cut extra bound i).unit (entry arity cell shape cut extra bound i).index
    (projects arity cell shape cut boundaryLeft boundaryRight (@boundaryEdges) extra i (bound i))

theorem right_preserves (i : shape.Node) :
    (roof arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i).right.display.value.Preserves
      (roof arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i).apex.family.kan
      Y.family.kan :=
  SignatureNativeRelativeRoofRendering.right_preserves arity cell
    (rendering arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i).chart
    (entry arity cell shape cut extra bound i).unit (entry arity cell shape cut extra bound i).index
    (projects arity cell shape cut boundaryLeft boundaryRight (@boundaryEdges) extra i (bound i))

section Composition

variable {k : shape.Node} (next : shape.Edge j k)

private theorem compose_of {overall : (category arity cell X Y).Hom (shape.sort i) (shape.sort k)}
    (f : Move arity cell overall (entry arity cell shape cut extra bound i).over (entry arity cell shape cut extra bound k).over
      (entry arity cell shape cut extra bound i).unit (entry arity cell shape cut extra bound k).unit)
    (refines : overall = (category arity cell X Y).thenDo (shape.arrow edge) (shape.arrow next))
    (reads : f.value = (rawMove arity cell shape cut extra bound edge).value.thenMap (rawMove arity cell shape cut extra bound next).value) :
    SignatureNativeRelativeRoofRenderingMaps.map arity cell
      (rendering arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i)
      (rendering arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage k) overall f =
    (category arity cell X Y).thenDo
      (map arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage edge)
      (map arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage next) := by
  cases refines
  exact SignatureNativeRelativeRoofRenderingMaps.map_comp arity cell
    (rendering arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i)
    (rendering arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage j)
    (rendering arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage k)
    (shape.arrow edge) (shape.arrow next) (rawMove arity cell shape cut extra bound edge) (rawMove arity cell shape cut extra bound next) f reads

theorem map_comp :
    map arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage (shape.compose edge next) =
    (category arity cell X Y).thenDo
      (map arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage edge)
      (map arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage next) :=
  compose_of arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage edge next
    (rawMove arity cell shape cut extra bound (shape.compose edge next)) (shape.arrow_compose edge next)
    ((raw arity cell shape cut extra).comp edge next (bound i) (bound j) (bound k)).symm

end Composition

/-- The relative completion is a strict inverse diagram with the original ranks and edge labels. -/
def completedShape : BrownDiagramMatching.Shape (category arity cell X Y) where
  Node := shape.Node
  sort := roof arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage
  rank := shape.rank
  Edge := shape.Edge
  arrow := map arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage
  compose := shape.compose
  arrow_compose first next := map_comp arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
    smallArity smallSlots bound coverage first next
  descends := shape.descends

theorem kept_roof (i : shape.Node) (hit : shape.rank i < cut) :
    (completedShape arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage).sort i =
    shape.sort i :=
  SignatureNativeRelativeReedyRoofRendering.kept_roof arity cell shape assoc cut extra
    boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i hit

section Kept

open OperationalHypercovers (Cocycle)

private theorem entry_unit_read {i : shape.Node}
    {before after : Entry shape (carriers arity cell X Y) (profiles arity cell X Y) (requests arity cell X Y) i}
    (same : before = after) : HEq before.unit after.unit := by
  cases same
  rfl

private theorem compose_identity_read {A B C : Context.{u}} {first : Map A B} {next : Map B C}
    (middle : B = A) (target : C = A) (one : HEq first (Map.identityMap A))
    (two : HEq next (Map.identityMap A)) : HEq (first.thenMap next) (Map.identityMap A) := by
  cases middle
  cases target
  cases eq_of_heq one
  cases eq_of_heq two
  rfl

private theorem identity_read {R S : (category arity cell X Y).Obj} (same : S = R)
    (f : (category arity cell X Y).Hom R S)
    (over : HEq f.value.old (P.models.id R.apex.old))
    (value : HEq f.value.value (Map.identityMap R.apex.total)) : HEq f ((category arity cell X Y).id R) := by
  cases same
  exact heq_of_eq (Cocycle.Refinement.ext (@Marks K P arity cell) (Arrow.ext (eq_of_heq over) (eq_of_heq value)))

/-- At a retained boundary roof, the comparison from the original is the identity. -/
theorem kept_lower (i : shape.Node) (hit : shape.rank i < cut) :
    HEq (lower arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i)
      ((category arity cell X Y).id (shape.sort i)) := by
  let same := kept_roof arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i hit
  let finished := entry arity cell shape cut extra bound i
  let initial := (start arity cell shape cut).entry i hit
  have rawRead : finished = initial := SignatureNativeReedyBoundaryCompletion.boundary_entry freeRelative (start arity cell shape cut) extra i hit
  have valueRead : finished.total = (shape.sort i).apex.total :=
    congrArg SignatureNativeRelativeReedyReplacement.Entry.total rawRead
  have reifiedRead : (roof arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i).apex.total =
      (shape.sort i).apex.total :=
    congrArg (fun r : (category arity cell X Y).Obj => r.apex.total) same
  exact identity_read arity cell same
    (lower arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i)
    HEq.rfl (compose_identity_read valueRead reifiedRead (entry_unit_read arity cell shape rawRead)
      (SignatureNativeRelativeReedyRoofRendering.kept_encode arity cell shape assoc cut extra
        boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i hit))

private theorem natural_identity {R S R' S' : (category arity cell X Y).Obj} (source : R' = R) (target : S' = S)
    (f : (category arity cell X Y).Hom R S) (g : (category arity cell X Y).Hom R' S')
    (atSource : (category arity cell X Y).Hom R R') (atTarget : (category arity cell X Y).Hom S S')
    (startId : HEq atSource ((category arity cell X Y).id R)) (endId : HEq atTarget ((category arity cell X Y).id S))
    (natural : (category arity cell X Y).thenDo atSource g = (category arity cell X Y).thenDo f atTarget) : HEq g f := by
  cases source
  cases target
  rw [eq_of_heq startId, eq_of_heq endId, (category arity cell X Y).id_then, (category arity cell X Y).then_id] at natural
  exact heq_of_eq natural

abbrev entryUnitRead := @entry_unit_read
abbrev composeIdentityRead := @compose_identity_read
abbrev refinementIdentityRead := @identity_read
abbrev naturalIdentity := @natural_identity

/-- Relative completion fixes every arrow whose source belongs to the kept boundary. -/
theorem kept_arrow (hit : shape.rank i < cut) :
    HEq ((completedShape arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage).arrow edge)
      (shape.arrow edge) :=
  let next := Nat.lt_trans (shape.descends edge) hit
  natural_identity arity cell
    (kept_roof arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i hit)
    (kept_roof arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage j next)
    (shape.arrow edge)
    (map arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage edge)
    (lower arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i)
    (lower arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage j)
    (kept_lower arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i hit)
    (kept_lower arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage j next)
    (lower_natural arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage edge)

end Kept

end
end NatCubical.Glue.Sections.SignatureNativeRelativeReedyRoofDiagram
