import CubicalSignatureNativeScopedReedyRoofComposition

namespace NatCubical.Glue.Sections.SignatureNativeScopedReedyRoofExteriorPreservation

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles (category)
open SignatureNativeReedyRoofBoundaryKan (complete)
open SignatureNativeReedyScopedRoofOperations (parameterKan)
open SignatureNativeReedyAugmentedProfile (Case)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase)
open SignatureNativeScopedReedyRoofRendering (entry operation atNode)
open SignatureNativeScopedReedyRoofDiagram (roof)
open SignatureNativeScopedReedyRoofComposition (projects)
open SignatureNativeRelativeRoofRendering (rawProfile)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownOutgoingMatchingKan (Assoc)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}
  (shape : BrownDiagramMatching.Shape (category arity cell X Y)) (assoc : Assoc shape) (cut extra : Nat)
  (thin : ∀ {i j : shape.Node}, Subsingleton (shape.Edge i j))
  (bound : ∀ i, shape.rank i < cut+extra)
  (coverage : ∀ i, cut ≤ shape.rank i → BoundaryCase arity cell shape assoc cut extra i (bound i))

local notation "Raw" => complete arity cell shape cut extra
local notation "Entry" => entry arity cell shape cut extra bound
local notation "Chosen" => operation arity cell shape assoc cut extra (@thin) bound coverage
local notation "Kind" => SignatureNativeReedyRoofAugmentedProfile.kind arity cell shape assoc cut extra bound coverage

variable {i : shape.Node}
  (missing : ∀ {j : shape.Node}, shape.Edge i j → ¬ shape.rank j < cut)

private theorem preserves_if_absent (state : Case Raw assoc bound cut i) (same : state = .absent (@missing))
    (preserves : (SignatureNativeReedyRoofAugmentedProfile.augmentCase arity cell shape assoc cut extra bound i state).Preserves (Chosen i)
      (parameterKan arity cell shape assoc cut extra bound i state)) :
    (rawProfile arity cell (roof := shape.sort i) (Entry i).over).Preserves (Chosen i)
      (SignatureNativeRoofExteriorProfiles.kan arity cell (shape.sort i)) := by
  subst state
  exact preserves

/-- With no reached boundary, the actual chosen augmented parameter is
    the original paired exterior profile with its two pointwise operations. -/
theorem paired_preserves (none : Kind i = .absent (@missing)) :
    (rawProfile arity cell (roof := shape.sort i) (Entry i).over).Preserves (Chosen i)
      (SignatureNativeRoofExteriorProfiles.kan arity cell (shape.sort i)) :=
  preserves_if_absent arity cell shape assoc cut extra (@thin) bound coverage (@missing) (Kind i) none
    (projects arity cell shape assoc cut extra (@thin) bound coverage i)

variable (smallArity : ∀ old : P.models.Obj, Small.{u} (arity.space old))
  (smallSlots : ∀ j, SmallAt.{u} (Σ k, shape.Edge j k))

local notation "Rendered" => roof arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots i
local notation "Chart" => atNode arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots i

theorem left_preserves (none : Kind i = .absent (@missing)) :
    (Rendered).left.display.value.Preserves (Rendered).apex.family.kan X.family.kan :=
  SignatureNativeRelativeRoofRendering.left_preserves arity cell (Chart).chart (Entry i).unit (Entry i).index
    (paired_preserves arity cell shape assoc cut extra (@thin) bound coverage (@missing) none)

theorem right_preserves (none : Kind i = .absent (@missing)) :
    (Rendered).right.display.value.Preserves (Rendered).apex.family.kan Y.family.kan :=
  SignatureNativeRelativeRoofRendering.right_preserves arity cell (Chart).chart (Entry i).unit (Entry i).index
    (paired_preserves arity cell shape assoc cut extra (@thin) bound coverage (@missing) none)

end
end NatCubical.Glue.Sections.SignatureNativeScopedReedyRoofExteriorPreservation
