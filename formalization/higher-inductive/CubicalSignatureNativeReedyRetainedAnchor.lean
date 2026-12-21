import CubicalSignatureNativeReedyAnchorBaseChange
import CubicalSignatureNativeReedyRoofWithAnchor
import CubicalSignatureNativeRelativeRoofRawMark

namespace NatCubical.Glue.Sections.SignatureNativeReedyRetainedAnchor

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles (category carriers profiles requests index move_left move_right)
open SignatureNativeReedyRoofBoundaryKan (start complete)
open SignatureNativeReedyAnchorBaseChange (choice choice_seed)
open SignatureNativeRelativeReedyReplacement (freeRelative predecessorShape)
open SignatureNativeRelativeRoofRendering (roofOf rawLeft rawRight)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open SignatureNativeFullGuardedJSmallness (displayedSmall)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownOutgoingMatchingKan (Assoc)
open BrownBoundaryAnchor (Cone)
open OperationalHypercovers (Cocycle)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}
  (shape : BrownDiagramMatching.Shape (category arity cell X Y)) (assoc : Assoc shape) (cut extra : Nat)
  {i : shape.Node} (here : shape.rank i < cut+extra) (interior : cut ≤ shape.rank i)
  (cone : Cone (predecessorShape (complete arity cell shape cut extra) assoc (Nat.le_of_lt here)) cut)
  (smallArity : ∀ old : P.models.Obj, Small.{u} (arity.space old))
  (smallSlots : ∀ j, SmallAt.{u} (Σ k, shape.Edge j k))

private abbrev entry := (complete arity cell shape cut extra).entry i here
private abbrev chosen := choice arity cell shape assoc cut extra here interior cone
private abbrev smallSource (j : shape.Node) := displayedSmall (shape.sort j).apex.family.family (smallArity (shape.sort j).apex.old)

include smallArity smallSlots in
private theorem size : Small.{u} (entry arity cell shape cut extra here).total :=
  SignatureNativeReedyBoundaryCompletion.small (start arity cell shape cut)
    (smallSource arity cell shape smallArity)
    (fun j => SignatureNativeRoofExteriorProfiles.small arity cell (shape.sort j) smallArity)
    smallSlots (fun j _ => smallSource arity cell shape smallArity j) extra i here

local notation "Now" => entry arity cell shape cut extra here
local notation "Choice" => chosen arity cell shape assoc cut extra here interior cone

/-- An actual completed named roof over arbitrary strict boundary
    arrows. Its chosen operation is read from one retained anchor. -/
def rendering := SignatureNativeRelativeRoofRawMark.rendering arity cell (Now).over (Choice).kan
  (size arity cell shape cut extra here smallArity smallSlots) (Now).unit (Now).index
  (SignatureNativeReedyRoofWithAnchor.leftKan arity cell shape assoc cut extra here interior cone)
  (@SignatureNativeReedyBoundaryCompletion.original_unitsLift (category arity cell X Y) shape
    (carriers arity cell X Y) (profiles arity cell X Y) (requests arity cell X Y) freeRelative cut extra i here)

local notation "Render" => rendering arity cell shape assoc cut extra here interior cone smallArity smallSlots

abbrev roof := roofOf arity cell (Now).unit (Now).index Render

local notation "Completed" => roof arity cell shape assoc cut extra here interior cone smallArity smallSlots

private abbrev oldEdge := (shape.arrow cone.anchor.2).value

/-- The actual retained-anchor refinement keeps the entire original
    name and old prefix arrow. Its display map preserves chosen Kan. -/
def anchorArrow : Arrow (Completed).apex (shape.sort cone.anchor.1).apex where
  display := ⟨(oldEdge arity cell shape assoc cut extra here cone).old, (Render).chart.decode.thenFamily (Choice).anchor⟩
  reads := (congrArg (fun map => (((shape.sort i).apex.name.value.thenMap (Now).unit).thenMap map).thenMap
    (Choice).anchor.value) (Render).chart.encode_decode).trans
    ((congrArg (shape.sort i).apex.name.value.thenMap (choice_seed arity cell shape assoc cut extra here interior cone)).trans
      (oldEdge arity cell shape assoc cut extra here cone).reads)

theorem anchor_preserves : (anchorArrow arity cell shape assoc cut extra here interior cone smallArity smallSlots).display.value.Preserves
    (Completed).apex.family.kan (shape.sort cone.anchor.1).apex.family.kan :=
  FamilyMap.Preserves.thenFamily (Render).chart.decode_preserves (Choice).preserves

local notation "Anchor" => anchorArrow arity cell shape assoc cut extra here interior cone smallArity smallSlots

private theorem anchor_left : (Anchor).thenDo (shape.sort cone.anchor.1).left = (Completed).left :=
  Arrow.ext (congrArg (fun arrow : Arrow (shape.sort i).apex X => arrow.old) (shape.arrow cone.anchor.2).left)
    ((congrArg (fun map => ((Render).chart.decode.value.thenMap map).thenMap
      (SignatureNativeRoofExteriorProfiles.left arity cell (shape.sort cone.anchor.1)).value) (Choice).reads).trans
      (congrArg ((Render).chart.decode.value.thenMap (Now).over).thenMap
        (move_left arity cell (shape.arrow cone.anchor.2))))

private theorem anchor_right : (Anchor).thenDo (shape.sort cone.anchor.1).right = (Completed).right :=
  Arrow.ext (congrArg (fun arrow : Arrow (shape.sort i).apex Y => arrow.old) (shape.arrow cone.anchor.2).right)
    ((congrArg (fun map => ((Render).chart.decode.value.thenMap map).thenMap
      (SignatureNativeRoofExteriorProfiles.right arity cell (shape.sort cone.anchor.1)).value) (Choice).reads).trans
      (congrArg ((Render).chart.decode.value.thenMap (Now).over).thenMap
        (move_right arity cell (shape.arrow cone.anchor.2))))

/-- The actual arrow to the original anchor is a strict roof
    refinement even when the anchor's original arrows are arbitrary. -/
def refinement : (category arity cell X Y).Hom Completed (shape.sort cone.anchor.1) :=
  ⟨Anchor, anchor_left arity cell shape assoc cut extra here interior cone smallArity smallSlots,
    anchor_right arity cell shape assoc cut extra here interior cone smallArity smallSlots⟩

end
end NatCubical.Glue.Sections.SignatureNativeReedyRetainedAnchor
