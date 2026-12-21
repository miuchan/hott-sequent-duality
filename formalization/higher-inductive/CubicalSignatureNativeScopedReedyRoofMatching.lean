import CubicalSignatureNativeScopedReedyRoofDiagram
import CubicalSignatureNativeReedyRoofMatchingCharts

namespace NatCubical.Glue.Sections.SignatureNativeScopedReedyRoofMatching

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles (category requests)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase)
open SignatureNativeScopedReedyRoofRendering (operation atNode)
open SignatureNativeScopedReedyRoofDiagram (completedShape map_comp)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownOutgoingMatchingKan (Assoc)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}
  (shape : BrownDiagramMatching.Shape (category arity cell X Y)) (assoc : Assoc shape) (cut extra : Nat)
  (thin : ∀ {j k : shape.Node}, Subsingleton (shape.Edge j k))
  (bound : ∀ i, shape.rank i < cut+extra)
  (coverage : ∀ i, cut ≤ shape.rank i → BoundaryCase arity cell shape assoc cut extra i (bound i))
  (smallArity : ∀ old : P.models.Obj, Small.{u} (arity.space old))
  (smallSlots : ∀ j, SmallAt.{u} (Σ k, shape.Edge j k))

local notation "S" => completedShape arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots

private def geometry : SignatureNativeReedyRoofMatchingCharts.Geometry arity cell shape cut extra bound where
  operation := operation arity cell shape assoc cut extra (@thin) bound coverage
  render := atNode arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots
  comp first next := map_comp arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots first next

/-- The scoped completion has an actual relative matching Kan operation
    at each interior vertex, for the original arbitrary retained arrows. -/
def intrinsicKan (i : shape.Node) (interior : cut ≤ shape.rank i) : Kan Cofibrations.original
    (BrownDiagramMatching.relativeMatching S (requests arity cell X Y) i) :=
  SignatureNativeReedyRoofMatchingCharts.intrinsicKan arity cell shape cut extra bound
    (geometry arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots) i interior

end
end NatCubical.Glue.Sections.SignatureNativeScopedReedyRoofMatching
