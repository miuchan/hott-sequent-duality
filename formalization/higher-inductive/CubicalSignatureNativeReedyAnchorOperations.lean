import CubicalSignatureNativeReedyRoofBoundaryKan
import CubicalSignatureNativeReedyAnchorExtraction
import CubicalSignatureNativePointwiseKanPullback

namespace NatCubical.Glue.Sections.SignatureNativeReedyAnchorOperations

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles (category)
open SignatureNativeReedyRoofBoundaryKan (complete indices chosen projects preserves)
open SignatureNativeRelativeReedyReplacement (predecessorShape)
open SignatureNativeReedyProfiledFilling (profileEdge inputOver forget)
open SignatureNativeReedyAnchorExtraction (projection)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownOutgoingMatchingKan (Assoc)
open BrownBoundaryAnchor (Cone)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}
  (shape : BrownDiagramMatching.Shape (category arity cell X Y)) (assoc : Assoc shape) (cut extra : Nat)
  {i : shape.Node} (here : shape.rank i < cut+extra)
  (cone : Cone (predecessorShape (complete arity cell shape cut extra) assoc (Nat.le_of_lt here)) cut)

private abbrev reached := Nat.lt_trans (shape.descends cone.anchor.2) here
private abbrev raw := complete arity cell shape cut extra
private abbrev view := indices arity cell (X := X) (Y := Y)

local notation "Raw" => raw arity cell shape cut extra
local notation "View" => view arity cell (X := X) (Y := Y)
local notation "AtAnchor" => reached arity cell shape assoc cut extra here cone

private abbrev step := profileEdge View cone.anchor.2
private abbrev anchorProject := forget View Raw AtAnchor

local notation "Step" => step arity cell shape assoc cut extra here cone
local notation "Anchor" => anchorProject arity cell shape assoc cut extra here cone

def toAnchor : FamilyMap (inputOver View Raw here) (SignatureNativePointwiseKanPullback.over Step Anchor) (Map.identityMap _) :=
  ⟨projection Raw assoc here cut cone, fun _ => rfl⟩

variable (left : ∀ j, shape.rank j < cut →
  (shape.sort j).left.display.value.Preserves (shape.sort j).apex.family.kan X.family.kan)
  (right : ∀ j, shape.rank j < cut →
    (shape.sort j).right.display.value.Preserves (shape.sort j).apex.family.kan Y.family.kan)
  (edgeKan : ∀ {j k : shape.Node} (edge : shape.Edge j k), shape.rank j < cut →
    (shape.arrow edge).value.display.value.Preserves (shape.sort j).apex.family.kan (shape.sort k).apex.family.kan)

local notation "Kof" => SignatureNativeRoofExteriorProfiles.kan arity cell

/-- The actual anchored parameter of the completed diagram uses the
    prescribed profile operation and the retained anchor operation. -/
def chosenAnchor : Kan Cofibrations.original (SignatureNativePointwiseKanPullback.over Step Anchor) :=
  SignatureNativePointwiseKanPullback.chosen Step Anchor (Kof (shape.sort i))
    (chosen arity cell shape cut left right (@edgeKan) extra cone.anchor.1 AtAnchor)
    (Kof (shape.sort cone.anchor.1))
    (SignatureNativeRoofExteriorProfiles.move_preserves arity cell (shape.arrow cone.anchor.2))
    (projects arity cell shape cut left right (@edgeKan) extra cone.anchor.1 AtAnchor)

/-- The completed input operation projects to this whole anchored
    operation, including the actual retained boundary value. -/
theorem toAnchor_preserves : (toAnchor arity cell shape assoc cut extra here cone).Preserves
    (chosen arity cell shape cut left right (@edgeKan) extra i here)
    (chosenAnchor arity cell shape assoc cut extra here cone left right (@edgeKan)) :=
  SignatureNativePointwiseKanPullback.jointly_preserves Step Anchor (Kof (shape.sort i))
    (chosen arity cell shape cut left right (@edgeKan) extra cone.anchor.1 AtAnchor)
    (Kof (shape.sort cone.anchor.1))
    (SignatureNativeRoofExteriorProfiles.move_preserves arity cell (shape.arrow cone.anchor.2))
    (projects arity cell shape cut left right (@edgeKan) extra cone.anchor.1 AtAnchor)
    (chosen arity cell shape cut left right (@edgeKan) extra i here) (toAnchor arity cell shape assoc cut extra here cone)
    (projects arity cell shape cut left right (@edgeKan) extra i here)
    (preserves arity cell shape cut left right (@edgeKan) extra cone.anchor.2 here AtAnchor)

end
end NatCubical.Glue.Sections.SignatureNativeReedyAnchorOperations
