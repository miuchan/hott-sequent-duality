import CubicalSignatureNativeReedyRoofWithAnchor
import CubicalSignatureNativeReedyRoofWithoutBoundary
import CubicalSignatureNativeRelativeRoofRendering

namespace NatCubical.Glue.Sections.SignatureNativeRelativeReedyRoofRendering

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles (category profiles carriers requests index)
open SignatureNativeReedyRoofBoundaryKan (start complete chosen keeps_chosen)
open SignatureNativeRelativeReedyReplacement (Entry freeRelative predecessorShape)
open SignatureNativeRelativeRoofRendering (Rendering original original_roof reified roofOf)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownOutgoingMatchingKan (Assoc)
open BrownBoundaryAnchor (Cone)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}
  (shape : BrownDiagramMatching.Shape (category arity cell X Y)) (assoc : Assoc shape) (cut extra : Nat)

private abbrev raw := complete arity cell shape cut extra

/-- An interior vertex either has no reached boundary or has one
    marked boundary anchor from which all reached boundary arrows factor. -/
inductive BoundaryCase (i : shape.Node) (here : shape.rank i < cut+extra) where
  | absent (none : ∀ {j}, shape.Edge i j → ¬ shape.rank j < cut)
  | anchored (cone : Cone (predecessorShape (raw arity cell shape cut extra) assoc (Nat.le_of_lt here)) cut)

variable (boundaryLeft : ∀ j, shape.rank j < cut →
  (shape.sort j).left.display.value.Preserves (shape.sort j).apex.family.kan X.family.kan)
  (boundaryRight : ∀ j, shape.rank j < cut →
    (shape.sort j).right.display.value.Preserves (shape.sort j).apex.family.kan Y.family.kan)
  (boundaryEdges : ∀ {j k : shape.Node} (edge : shape.Edge j k), shape.rank j < cut →
    (shape.arrow edge).value.display.value.Preserves (shape.sort j).apex.family.kan (shape.sort k).apex.family.kan)
  (smallArity : ∀ old : P.models.Obj, Small.{u} (arity.space old))
  (smallSlots : ∀ j, SmallAt.{u} (Σ k, shape.Edge j k))
  (bound : ∀ i, shape.rank i < cut+extra)
  (coverage : ∀ i, cut ≤ shape.rank i → BoundaryCase arity cell shape assoc cut extra i (bound i))

abbrev entry (i : shape.Node) := (raw arity cell shape cut extra).entry i (bound i)

abbrev operation (i : shape.Node) := chosen arity cell shape cut boundaryLeft boundaryRight (@boundaryEdges) extra i (bound i)

private def keptChart {i : shape.Node} (hit : shape.rank i < cut)
    {value : Entry shape (carriers arity cell X Y) (profiles arity cell X Y) (requests arity cell X Y) i}
    (same : value = (start arity cell shape cut).entry i hit)
    (kan : Kan Cofibrations.original (value.over.thenMap (index arity cell (shape.sort i))))
    (op : HEq kan (shape.sort i).apex.family.kan) :
    Rendering arity cell (shape.sort i) value.over kan value.unit value.index := by
  subst value
  cases op
  exact original arity cell (shape.sort i)

private theorem keptChart_roof {i : shape.Node} (hit : shape.rank i < cut)
    {value : Entry shape (carriers arity cell X Y) (profiles arity cell X Y) (requests arity cell X Y) i}
    (same : value = (start arity cell shape cut).entry i hit)
    (kan : Kan Cofibrations.original (value.over.thenMap (index arity cell (shape.sort i))))
    (op : HEq kan (shape.sort i).apex.family.kan) :
    roofOf arity cell value.unit value.index (keptChart arity cell shape cut hit same kan op) = shape.sort i := by
  subst value
  cases op
  exact original_roof arity cell (shape.sort i)

private theorem keptChart_encode {i : shape.Node} (hit : shape.rank i < cut)
    {value : Entry shape (carriers arity cell X Y) (profiles arity cell X Y) (requests arity cell X Y) i}
    (same : value = (start arity cell shape cut).entry i hit)
    (kan : Kan Cofibrations.original (value.over.thenMap (index arity cell (shape.sort i))))
    (op : HEq kan (shape.sort i).apex.family.kan) :
    HEq (keptChart arity cell shape cut hit same kan op).chart.encode.value
      (Map.identityMap (shape.sort i).apex.total) := by
  subst value
  cases op
  rfl

private theorem keptChart_decode {i : shape.Node} (hit : shape.rank i < cut)
    {value : Entry shape (carriers arity cell X Y) (profiles arity cell X Y) (requests arity cell X Y) i}
    (same : value = (start arity cell shape cut).entry i hit)
    (kan : Kan Cofibrations.original (value.over.thenMap (index arity cell (shape.sort i))))
    (op : HEq kan (shape.sort i).apex.family.kan) :
    HEq (keptChart arity cell shape cut hit same kan op).chart.decode.value
      (Map.identityMap (shape.sort i).apex.total) := by
  subst value
  cases op
  rfl

abbrev keptRendering := @keptChart
abbrev keptRendering_roof := @keptChart_roof
abbrev keptRendering_encode := @keptChart_encode
abbrev keptRendering_decode := @keptChart_decode

private abbrev fixed i (hit : shape.rank i < cut) := keptChart arity cell shape cut hit
  (SignatureNativeReedyBoundaryCompletion.boundary_entry freeRelative (start arity cell shape cut) extra i hit)
  (operation arity cell shape cut extra boundaryLeft boundaryRight (@boundaryEdges) bound i)
  (keeps_chosen arity cell shape cut boundaryLeft boundaryRight (@boundaryEdges) extra i hit (bound i))

/-- Use the original native roof at a kept vertex and a small marked
    reification of the completed carrier at every interior vertex. -/
def atNode (i : shape.Node) :
    Rendering arity cell (shape.sort i) (entry arity cell shape cut extra bound i).over
      (operation arity cell shape cut extra boundaryLeft boundaryRight (@boundaryEdges) bound i)
      (entry arity cell shape cut extra bound i).unit (entry arity cell shape cut extra bound i).index :=
  if hit : shape.rank i < cut then fixed arity cell shape cut extra boundaryLeft boundaryRight (@boundaryEdges) bound i hit
  else
    match coverage i (Nat.le_of_not_gt hit) with
    | .absent noBoundary => reified arity cell (shape.sort i)
      (SignatureNativeReedyRoofWithoutBoundary.data arity cell shape cut extra assoc i (bound i) (Nat.le_of_not_gt hit)
        (@noBoundary) boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots)
    | .anchored cone => reified arity cell (shape.sort i)
      (SignatureNativeReedyRoofWithAnchor.data arity cell shape assoc cut extra (bound i) (Nat.le_of_not_gt hit) cone
        boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots)

abbrev roof (i : shape.Node) := roofOf arity cell (entry arity cell shape cut extra bound i).unit
  (entry arity cell shape cut extra bound i).index
  (atNode arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i)

theorem kept_roof (i : shape.Node) (hit : shape.rank i < cut) :
    roof arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i =
      shape.sort i := by
  unfold roof atNode
  rw [dite_eq_left hit]
  exact keptChart_roof arity cell shape cut hit _ _ _

theorem kept_encode (i : shape.Node) (hit : shape.rank i < cut) :
    HEq (atNode arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots
      bound coverage i).chart.encode.value (Map.identityMap (shape.sort i).apex.total) := by
  unfold atNode
  rw [dite_eq_left hit]
  exact keptChart_encode arity cell shape cut hit _ _ _

theorem kept_decode (i : shape.Node) (hit : shape.rank i < cut) :
    HEq (atNode arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots
      bound coverage i).chart.decode.value (Map.identityMap (shape.sort i).apex.total) := by
  unfold atNode
  rw [dite_eq_left hit]
  exact keptChart_decode arity cell shape cut hit _ _ _

end
end NatCubical.Glue.Sections.SignatureNativeRelativeReedyRoofRendering
