import CubicalSignatureNativeReedyScopedRoofOperations
import CubicalSignatureNativeRelativeRoofRawMark

namespace NatCubical.Glue.Sections.SignatureNativeScopedReedyRoofRendering

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles (category carriers profiles requests index leftRequest)
open SignatureNativeReedyRoofBoundaryKan (start complete)
open SignatureNativeRelativeReedyReplacement (freeRelative)
open SignatureNativeRelativeReedyRoofRendering
  (BoundaryCase keptRendering keptRendering_roof keptRendering_encode keptRendering_decode)
open SignatureNativeRelativeRoofRendering (Rendering roofOf)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open SignatureNativeFullGuardedJSmallness (displayedSmall)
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

abbrev entry (i : shape.Node) := (complete arity cell shape cut extra).entry i (bound i)

local notation "Now" => entry arity cell shape cut extra bound
local notation "Kind" => SignatureNativeReedyRoofAugmentedProfile.kind arity cell shape assoc cut extra bound coverage

private theorem keptEntry (i : shape.Node) (hit : shape.rank i < cut) :
    Now i = (start arity cell shape cut).entry i hit :=
  SignatureNativeReedyBoundaryCompletion.boundary_entry freeRelative (start arity cell shape cut) extra i hit

private abbrev oldKan (i : shape.Node) (hit : shape.rank i < cut) :=
  SignatureNativeReedyScopedRoofOperations.keptKan arity cell shape cut hit
    (keptEntry arity cell shape cut extra bound i hit)

abbrev scopedKan (i : shape.Node) (interior : cut ≤ shape.rank i) :=
  SignatureNativeReedyScopedRoofOperations.chosen arity cell shape assoc cut extra bound i (Kind i) (@thin) interior

private abbrev scopedReads (i : shape.Node) :=
  SignatureNativeReedyScopedRoofOperations.chosen_reads arity cell shape assoc cut extra bound i (Kind i)

/-- Use the original chosen operation on the retained boundary and the scoped
    operation on the actual augmented parameter elsewhere. -/
def operation (i : shape.Node) : Kan Cofibrations.original ((Now i).over.thenMap (index arity cell (shape.sort i))) :=
  if hit : shape.rank i < cut then oldKan arity cell shape cut extra bound i hit
  else scopedReads arity cell shape assoc cut extra bound coverage i ▸
    scopedKan arity cell shape assoc cut extra (@thin) bound coverage i (Nat.le_of_not_gt hit)

theorem operation_kept (i : shape.Node) (hit : shape.rank i < cut) :
    HEq (operation arity cell shape assoc cut extra (@thin) bound coverage i) (shape.sort i).apex.family.kan := by
  unfold operation
  rw [dite_eq_left hit]
  exact SignatureNativeReedyScopedRoofOperations.transportKept_heq arity cell shape cut hit
    (keptEntry arity cell shape cut extra bound i hit)

theorem operation_interior (i : shape.Node) (interior : cut ≤ shape.rank i) :
    HEq (operation arity cell shape assoc cut extra (@thin) bound coverage i)
      (scopedKan arity cell shape assoc cut extra (@thin) bound coverage i interior) := by
  unfold operation
  rw [dite_eq_right (Nat.not_lt_of_ge interior)]
  exact eqRec_heq _ _

private def leftKan (i : shape.Node) (interior : cut ≤ shape.rank i) :
    Kan Cofibrations.original ((Now i).over.thenMap (leftRequest arity cell (shape.sort i))) :=
  match coverage i interior with
  | .absent noneReach => DependentSum.composedKan
      (SignatureNativeRoofExteriorProfiles.leftRequestKan arity cell (shape.sort i))
      (SignatureNativeReedyRoofWithoutBoundary.overProfileKan arity cell shape cut extra assoc i (bound i) interior
        (@noneReach))
  | .anchored cone => SignatureNativeReedyRoofWithAnchor.leftKan arity cell shape assoc cut extra (bound i) interior cone

variable (smallArity : ∀ old : P.models.Obj, Small.{u} (arity.space old))
  (smallSlots : ∀ j, SmallAt.{u} (Σ k, shape.Edge j k))

include smallArity smallSlots in
theorem carrier_small (i : shape.Node) : Small.{u} (Now i).total :=
  let smallSource j := displayedSmall (shape.sort j).apex.family.family (smallArity (shape.sort j).apex.old)
  SignatureNativeReedyBoundaryCompletion.small (start arity cell shape cut) smallSource
    (fun j => SignatureNativeRoofExteriorProfiles.small arity cell (shape.sort j) smallArity)
    smallSlots (fun j _ => smallSource j) extra i (bound i)

local notation "Chosen" => operation arity cell shape assoc cut extra (@thin) bound coverage

/-- Reify the full completed marked roof. Retained vertices use the original
    chart, with their original name, arrows, and chosen operation. -/
def atNode (i : shape.Node) :
    Rendering arity cell (shape.sort i) (Now i).over (Chosen i) (Now i).unit (Now i).index :=
  if hit : shape.rank i < cut then
    keptRendering arity cell shape cut hit (keptEntry arity cell shape cut extra bound i hit) (Chosen i)
      (operation_kept arity cell shape assoc cut extra (@thin) bound coverage i hit)
  else SignatureNativeRelativeRoofRawMark.rendering arity cell (Now i).over (Chosen i)
    (carrier_small arity cell shape cut extra bound smallArity smallSlots i) (Now i).unit (Now i).index
    (leftKan arity cell shape assoc cut extra bound coverage i (Nat.le_of_not_gt hit))
    (@SignatureNativeReedyBoundaryCompletion.original_unitsLift (category arity cell X Y) shape
      (carriers arity cell X Y) (profiles arity cell X Y) (requests arity cell X Y) freeRelative cut extra i (bound i))

local notation "Render" => atNode arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots

abbrev roof (i : shape.Node) := roofOf arity cell (Now i).unit (Now i).index (Render i)

theorem kept_roof (i : shape.Node) (hit : shape.rank i < cut) :
    roof arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots i = shape.sort i := by
  unfold roof atNode
  rw [dite_eq_left hit]
  exact keptRendering_roof arity cell shape cut hit _ _ _

theorem kept_encode (i : shape.Node) (hit : shape.rank i < cut) :
    HEq (Render i).chart.encode.value (Map.identityMap (shape.sort i).apex.total) := by
  unfold atNode
  rw [dite_eq_left hit]
  exact keptRendering_encode arity cell shape cut hit _ _ _

theorem kept_decode (i : shape.Node) (hit : shape.rank i < cut) :
    HEq (Render i).chart.decode.value (Map.identityMap (shape.sort i).apex.total) := by
  unfold atNode
  rw [dite_eq_left hit]
  exact keptRendering_decode arity cell shape cut hit _ _ _

end
end NatCubical.Glue.Sections.SignatureNativeScopedReedyRoofRendering
