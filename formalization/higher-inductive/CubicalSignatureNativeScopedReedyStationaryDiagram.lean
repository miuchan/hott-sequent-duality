import CubicalSignatureNativeScopedReedyStationaryVertex
import CubicalSignatureNativeScopedReedyRoofDiagram
import CubicalSignatureNativeRelativeReedyStationaryDiagram

namespace NatCubical.Glue.Sections.SignatureNativeScopedReedyStationaryDiagram

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles (category)
open SignatureNativeReedyRoofBoundaryKan (complete)
open SignatureNativeRelativeRoofRenderingMaps (Move)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase)
open SignatureNativeScopedReedyRoofRendering (entry)
open SignatureNativeReedyRoofAugmentedProfile (moveFamily augment_move)
open SignatureNativeScopedReedyStationaryVertex (vertex project_reads)
open SignatureNativeRelativeStationaryRoof (sourceProject)
open SignatureNativeRelativeStationaryMaps (Motion)
open SignatureNativeRelativeStationaryDiagram (MotionData)
open SignatureNativeRelativeReedyStationaryDiagram (Lines conjugationRead refinementRead naturalIdentityRead)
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
  (lines : Lines arity cell shape assoc cut extra bound coverage)

local notation "Raw" => complete arity cell shape cut extra
local notation "Now" => entry arity cell shape cut extra bound

abbrev node (i : shape.Node) := vertex arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots
  i (lines.line i) (lines.starts i)

local notation "V" => node arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots lines

private theorem projection_eq (i : shape.Node) : sourceProject arity cell (V i).over (V i).profile = (Now i).over :=
  project_reads arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots i (lines.line i) (lines.starts i)

variable {i j : shape.Node} (edge : shape.Edge i j)

private def rawEdge : Move arity cell (shape.arrow edge)
    (sourceProject arity cell (V i).over (V i).profile)
    (sourceProject arity cell (V j).over (V j).profile) (V i).seed (V j).seed where
  value := (Raw).move edge (bound i) (bound j)
  pair := (congrArg ((Raw).move edge (bound i) (bound j)).thenMap
    (projection_eq arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots lines j)).trans
    (((Raw).over edge (bound i) (bound j)).trans
      (congrArg (fun map => map.thenMap (SignatureNativeRoofExteriorProfiles.move arity cell (shape.arrow edge)))
        (projection_eq arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots lines i)).symm)
  seed := (Raw).natural edge (bound i) (bound j)

/-- The augmented refinement uses the original raw arrow and the strict
    naturality of the entire line. It does not require preservation of
    arbitrary boxes by that arrow. -/
def motion : Motion (V i) (V j) where
  original := shape.arrow edge
  raw := rawEdge arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots lines edge
  indices := moveFamily arity cell shape assoc cut extra bound coverage edge
  along := ⟨(Raw).move edge (bound i) (bound j), fun point =>
    (congrArg (fun map => map.apply point) (augment_move arity cell shape assoc cut extra bound coverage edge)).symm⟩
  reads := rfl
  natural point := lines.natural edge point

/-- The full common and two endpoint roof diagrams, with marked evaluations
    and their strict naturality, for the scoped choice of operations. -/
def diagram : MotionData arity cell shape where
  vertex := V
  move := fun edge => motion arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots lines edge
  old_comp {i _ k} first next := congrArg (fun f : (category arity cell X Y).Hom (shape.sort i) (shape.sort k) => f.value.old)
    (shape.arrow_compose first next)
  raw_comp {i j k} first next := ((Raw).comp first next (bound i) (bound j) (bound k)).symm

local notation "D" => diagram arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots lines
local notation "Finished" => SignatureNativeScopedReedyRoofDiagram.completedShape arity cell shape assoc cut extra
  (@thin) bound coverage smallArity smallSlots

theorem lower_roof (i : shape.Node) : ((D).endpoints false).sort i = (Finished).sort i :=
  SignatureNativeScopedReedyStationaryVertex.lower arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots
    i (lines.line i) (lines.starts i)

theorem lower_arrow : HEq (((D).endpoints false).arrow edge) ((Finished).arrow edge) := by
  let same := lower_roof arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots lines
  let total := fun r : (category arity cell X Y).Obj => r.apex.total
  exact refinementRead arity cell (same i) (same j) HEq.rfl
    (conjugationRead (congrArg total (same i)) (congrArg total (same j))
      ((Raw).move edge (bound i) (bound j))
      (SignatureNativeScopedReedyStationaryVertex.decode_reads arity cell shape assoc cut extra (@thin) bound coverage
        smallArity smallSlots i (lines.line i) (lines.starts i))
      (SignatureNativeScopedReedyStationaryVertex.encode_reads arity cell shape assoc cut extra (@thin) bound coverage
        smallArity smallSlots j (lines.line j) (lines.starts j)))

theorem kept_common (i : shape.Node) (hit : shape.rank i < cut) : (D).common.sort i = shape.sort i :=
  SignatureNativeScopedReedyStationaryVertex.kept_common arity cell shape assoc cut extra (@thin) bound coverage
    smallArity smallSlots i (lines.line i) (lines.starts i) hit

theorem kept_end (i : shape.Node) (hit : shape.rank i < cut) (side : Bool) : ((D).endpoints side).sort i = shape.sort i :=
  SignatureNativeScopedReedyStationaryVertex.kept_end arity cell shape assoc cut extra (@thin) bound coverage
    smallArity smallSlots i (lines.line i) (lines.starts i) hit side

theorem kept_evaluation (i : shape.Node) (hit : shape.rank i < cut) (side : Bool) :
    HEq ((D).evaluation side i) ((category arity cell X Y).id (shape.sort i)) :=
  SignatureNativeScopedReedyStationaryVertex.kept_evaluation arity cell shape assoc cut extra (@thin) bound coverage
    smallArity smallSlots i (lines.line i) (lines.starts i) hit side

theorem kept_end_arrow (hit : shape.rank i < cut) (side : Bool) :
    HEq (((D).endpoints side).arrow edge) (shape.arrow edge) :=
  let ends := kept_end arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots lines
  let next := Nat.lt_trans (shape.descends edge) hit
  (refinementRead arity cell ((ends i hit side).trans (ends i hit false).symm)
    ((ends j next side).trans (ends j next false).symm) HEq.rfl HEq.rfl).trans
      ((lower_arrow arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots lines edge).trans
        (SignatureNativeScopedReedyRoofDiagram.kept_arrow arity cell shape assoc cut extra
          (@thin) bound coverage smallArity smallSlots edge hit))

/-- The marked comparison fixes the actual boundary arrows on the common
    roof diagram and both endpoint diagrams. -/
theorem kept_common_arrow (hit : shape.rank i < cut) : HEq ((D).common.arrow edge) (shape.arrow edge) :=
  let shared := kept_common arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots lines
  let ends := kept_end arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots lines
  let compare := kept_evaluation arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots lines
  let next := Nat.lt_trans (shape.descends edge) hit
  (naturalIdentityRead (shared i hit) (shared j next) (ends i hit false) (ends j next false)
    (compare i hit false) (compare j next false) ((D).evaluation_natural edge false)).trans
      (kept_end_arrow arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots lines edge hit false)

end
end NatCubical.Glue.Sections.SignatureNativeScopedReedyStationaryDiagram
