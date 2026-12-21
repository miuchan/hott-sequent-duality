import CubicalSignatureNativeTorusScopedAnchoredSeed

namespace NatCubical.Glue.Sections.SignatureNativeTorusScopedAnchorRequest

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles (category)
open SignatureNativeReedyRoofBoundaryKan (complete)
open SignatureNativeRelativeReedyReplacement (predecessorShape)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase)
open SignatureNativeScopedReedyRoofRendering (atNode roof)
open SignatureNativeTorusScopedAnchoredSeed (refinement refinement_value anchorFamily)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownOutgoingMatchingKan (Assoc)
open BrownBoundaryAnchor (Cone)

set_option quotPrecheck false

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
  {i : shape.Node} (cone : Cone (predecessorShape (complete arity cell shape cut extra) assoc (Nat.le_of_lt (bound i))) cut)

local notation "Completed" => roof arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots i
local notation "Render" => atNode arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots i
local notation "Refine" => refinement arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots cone
local notation "Anchor" => anchorFamily arity cell shape assoc cut extra bound cone

/-- Mapping the literal reified box to an original anchor equals first
    decoding it and then applying the actual raw augmented projection. -/
theorem decoded_anchor_box {d : Nat} (box : Box (Completed).apex.project d) :
    (Refine).value.display.value.mapBox box = (Anchor).mapBox ((Render).chart.decode.mapBox box) := by
  have same : (Refine).value.display.value = (Render).chart.decode.thenFamily Anchor :=
    FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point)
      (refinement_value arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots cone)
  exact (congrArg (fun move => move.mapBox box) same).trans
    (FamilyMap.mapBox_then (Render).chart.decode Anchor box).symm

section Project

local notation "Raw" => complete arity cell shape cut extra
local notation "AnchorParameter" => SignatureNativeReedyScopedRoofOperations.parameter arity cell shape assoc cut extra bound i (.anchored cone)
local notation "Input" => SignatureNativeReedyRoofAugmentedProfile.inputOver arity cell shape cut extra bound i

/-- Decode a displayed request and insert it into the explicit anchored
    parameter over its unchanged input arity. -/
def augmentAt : FamilyMap Input AnchorParameter (Map.identityMap _) :=
  ⟨SignatureNativeReedyAugmentedProfile.augment Raw assoc bound cut i (.anchored cone), fun point =>
    congrArg (fun map => map.apply point)
      (SignatureNativeReedyScopedRoofOperations.chosen_reads arity cell shape assoc cut extra bound i (.anchored cone))⟩

abbrev anchorCoordinate := (SignatureNativeReedyOriginalAnchorChart.family arity cell shape assoc cut extra bound cone).thenFamily
  (SignatureNativeRoofProfileBaseChange.toAnchor arity cell (shape.arrow cone.anchor.2))

abbrev parameterBox {d : Nat} (box : Box (Completed).apex.project d) :=
  (augmentAt arity cell shape assoc cut extra bound cone).mapBox ((Render).chart.decode.mapBox box)

/-- The original anchor coordinate of this Q request is the literal
    image of the displayed box under the original anchored refinement. -/
theorem anchor_box {d : Nat} (box : Box (Completed).apex.project d) :
    (anchorCoordinate arity cell shape assoc cut extra bound cone).mapBox
      (parameterBox arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots cone box) =
    (Refine).value.display.value.mapBox box :=
  (FamilyMap.mapBox_then (augmentAt arity cell shape assoc cut extra bound cone)
    (anchorCoordinate arity cell shape assoc cut extra bound cone) ((Render).chart.decode.mapBox box)).trans
    (decoded_anchor_box arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots cone box).symm

end Project

end
end NatCubical.Glue.Sections.SignatureNativeTorusScopedAnchorRequest
