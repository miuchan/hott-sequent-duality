import CubicalSignatureNativeRelativeReedyRoofDiagram
import CubicalSignatureNativeReedyRoofMatchingCharts

namespace NatCubical.Glue.Sections.SignatureNativeRelativeReedyRoofMatching

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles (category requests)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase atNode operation)
open SignatureNativeRelativeReedyRoofDiagram (completedShape map_comp)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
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
  (smallSlots : ∀ j, SmallAt.{u} (Σ k, shape.Edge j k)) (bound : ∀ i, shape.rank i < cut+extra)
  (coverage : ∀ i, cut ≤ shape.rank i → BoundaryCase arity cell shape assoc cut extra i (bound i))

local notation "S" => completedShape arity cell shape assoc cut extra
  boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage

private def geometry : SignatureNativeReedyRoofMatchingCharts.Geometry arity cell shape cut extra bound where
  operation := operation arity cell shape cut extra boundaryLeft boundaryRight (@boundaryEdges) bound
  render := atNode arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage
  comp first next := map_comp arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
    smallArity smallSlots bound coverage first next

/-- The actual matching Kan operation of the completed diagram, retaining
    the full exterior profile. -/
def intrinsicKan (i : shape.Node) (interior : cut ≤ shape.rank i) : Kan Cofibrations.original
    (BrownDiagramMatching.relativeMatching S (requests arity cell X Y) i) :=
  SignatureNativeReedyRoofMatchingCharts.intrinsicKan arity cell shape cut extra bound
    (geometry arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage)
    i interior

end
end NatCubical.Glue.Sections.SignatureNativeRelativeReedyRoofMatching
