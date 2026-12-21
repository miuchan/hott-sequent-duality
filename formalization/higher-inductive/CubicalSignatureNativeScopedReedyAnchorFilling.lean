import CubicalSignatureNativeReedyScopedAnchorKan
import CubicalSignatureNativeScopedReedyRoofComposition

namespace NatCubical.Glue.Sections.SignatureNativeScopedReedyAnchorFilling

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles (category index move carriers profiles requests)
open SignatureNativeReedyRoofBoundaryKan (complete start)
open SignatureNativeRelativeReedyReplacement (Entry predecessorShape freeRelative)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase)
open SignatureNativeReedyAugmentedProfile (Case forget change)
open SignatureNativeReedyAugmentedBoundaryReads (originalAnchor originalAnchor_square)
open SignatureNativeReedyScopedRoofOperations (parameter parameterKan)
open SignatureNativeReedyScopedAnchorKan (anchored_parameterKan)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownOutgoingMatchingKan (Assoc)
open BrownBoundaryAnchor (Cone)

set_option quotPrecheck false

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}
  (shape : BrownDiagramMatching.Shape (category arity cell X Y)) (assoc : Assoc shape) (cut extra : Nat)
  (bound : ∀ i, shape.rank i < cut + extra)

local notation "Raw" => complete arity cell shape cut extra
local notation "Scope" => Case Raw assoc bound cut
local notation "Project" => parameter arity cell shape assoc cut extra bound
local notation "Chosen" => parameterKan arity cell shape assoc cut extra bound

variable {i j : shape.Node} (edge : shape.Edge i j)

private theorem inputChange (source : Scope i) (target : Scope j) :
    (change Raw assoc bound cut source target edge).thenMap (Project j target) =
      (Project i source).thenMap (arity.change (shape.arrow edge).value.old) := by
  have indices : (move arity cell (shape.arrow edge)).thenMap (index arity cell (shape.sort j)) =
      (index arity cell (shape.sort i)).thenMap (arity.change (shape.arrow edge).value.old) :=
    Map.equal_of_apply_eq fun point =>
      (SignatureNativeSmallAttachmentRoofConnector.pairChange arity cell (shape.sort i) (shape.sort j) (shape.arrow edge)).over point
  exact (congrArg (fun map => map.thenMap (index arity cell (shape.sort j)))
    (SignatureNativeReedyAugmentedProfile.change_forget Raw assoc bound cut source target edge)).trans
    (congrArg (forget Raw assoc bound cut i source).thenMap indices)

/-- An explicit pair of scope cases gives the literal augmented map
    over the original arity of the roof refinement. -/
def moveAt (source : Scope i) (target : Scope j) : FamilyMap (Project i source) (Project j target)
    (arity.change (shape.arrow edge).value.old) :=
  ⟨change Raw assoc bound cut source target edge, fun point =>
    congrArg (fun map => map.apply point) (inputChange arity cell shape assoc cut extra bound edge source target)⟩

local notation "Move" => moveAt arity cell shape assoc cut extra bound edge

variable (first : Cone (predecessorShape (complete arity cell shape cut extra) assoc (Nat.le_of_lt (bound i))) cut)
  (next : Cone (predecessorShape (complete arity cell shape cut extra) assoc (Nat.le_of_lt (bound j))) cut)

local notation "Original" => originalAnchor Raw assoc bound cut first next edge
local notation "First" => shape.arrow first.anchor.2
local notation "Next" => shape.arrow next.anchor.2
local notation "ChartI" => SignatureNativeReedyOriginalAnchorChart.family arity cell shape assoc cut extra bound first
local notation "ChartJ" => SignatureNativeReedyOriginalAnchorChart.family arity cell shape assoc cut extra bound next
local notation "LiftI" => SignatureNativeReedyOriginalAnchorChart.lift arity cell shape assoc cut extra bound first
local notation "LiftJ" => SignatureNativeReedyOriginalAnchorChart.lift arity cell shape assoc cut extra bound next
local notation "Canon" => SignatureNativeRoofAnchoredChange.change arity cell (shape.arrow edge) First Next Original
  (originalAnchor_square Raw assoc bound cut first next edge)
local notation "AnchorProjection" => (ChartI).thenFamily (SignatureNativeRoofProfileBaseChange.toAnchor arity cell First)

/-- The literal scoped J box needs only the original held anchor's
    selected full-filler response. Its two chart transports preserve
    exactly the operations used in the scoped solver. -/
theorem anchored_filling {d : Nat} (box : Box (Project i (.anchored first)) d)
    (ok : Cofibrations.original.allows box.extent)
    (original : (Original).value.value.apply ((shape.sort first.anchor.1).apex.family.kan.cchmFilling.fill
          ((AnchorProjection).mapBox box) ok) =
      (shape.sort next.anchor.1).apex.family.kan.cchmFilling.fill
        ((Original).value.display.value.mapBox ((AnchorProjection).mapBox box)) ok) :
    (Move (.anchored first) (.anchored next)).value.apply ((Chosen i (.anchored first)).cchmFilling.fill box ok) =
      (Chosen j (.anchored next)).cchmFilling.fill ((Move (.anchored first) (.anchored next)).mapBox box) ok := by
  rw [anchored_parameterKan arity cell shape assoc cut extra bound first,
    anchored_parameterKan arity cell shape assoc cut extra bound next]
  let source := SignatureNativeRoofProfileBaseChange.chosen arity cell First
  let target := SignatureNativeRoofProfileBaseChange.chosen arity cell Next
  let actual := Move (.anchored first) (.anchored next)
  let scopedBox := (ChartI).mapBox box
  have projected : (AnchorProjection).mapBox box =
      (SignatureNativeRoofProfileBaseChange.toAnchor arity cell First).mapBox scopedBox :=
    (FamilyMap.mapBox_then (ChartI) (SignatureNativeRoofProfileBaseChange.toAnchor arity cell First) box).symm
  have same : (Original).value.value.apply ((shape.sort first.anchor.1).apex.family.kan.cchmFilling.fill
        ((SignatureNativeRoofProfileBaseChange.toAnchor arity cell First).mapBox scopedBox) ok) =
      (shape.sort next.anchor.1).apex.family.kan.cchmFilling.fill
        ((Original).value.display.value.mapBox ((SignatureNativeRoofProfileBaseChange.toAnchor arity cell First).mapBox scopedBox)) ok := by
    exact (congrArg (Original).value.value.apply
      ((shape.sort first.anchor.1).apex.family.kan.cchmFilling.fill_equal projected.symm ok ok)).trans
      (original.trans ((shape.sort next.anchor.1).apex.family.kan.cchmFilling.fill_equal
        (congrArg (Original).value.display.value.mapBox projected) ok ok))
  exact SignatureNativeRoofAnchoredChange.filling_at (ChartI) (ChartJ) actual (Canon) rfl
    (SignatureNativeReedyOriginalAnchorChart.change_reads arity cell shape assoc cut extra bound first next edge)
    (LiftI) (LiftJ) source target box ok
    (SignatureNativeRoofAnchoredChange.change_filling arity cell (shape.arrow edge) First Next Original
      (originalAnchor_square Raw assoc bound cut first next edge) scopedBox ok same)

section ToKept

variable (hit : shape.rank j < cut)

local notation "Retained" => (start arity cell shape cut).entry j hit
private abbrev keptOver {k : shape.Node}
    (row : Entry shape (carriers arity cell X Y) (profiles arity cell X Y) (requests arity cell X Y) k) :=
  row.over.thenMap (index arity cell (shape.sort k))

private theorem exactTarget : (Raw).entry j (bound j) = Retained :=
  SignatureNativeReedyBoundaryCompletion.boundary_entry freeRelative (start arity cell shape cut) extra j hit

private def keptFamilyOf {row : Entry shape (carriers arity cell X Y) (profiles arity cell X Y) (requests arity cell X Y) j}
    (same : row = Retained) :
    FamilyMap (keptOver arity cell shape row) (shape.sort j).apex.project (Map.identityMap _) := by
  cases same
  exact FamilyMap.identityFamily (shape.sort j).apex.project

private def keptLiftOf {row : Entry shape (carriers arity cell X Y) (profiles arity cell X Y) (requests arity cell X Y) j}
    (same : row = Retained) : (keptFamilyOf arity cell shape cut hit same).Lift := by
  cases same
  exact {
    lift := fun _ cube _ => cube
    lift_parameter := fun _ _ reads => reads
    lift_value := fun _ _ _ => rfl
    ext := fun _ equal => equal }

private theorem keptChoice {row : Entry shape (carriers arity cell X Y) (profiles arity cell X Y) (requests arity cell X Y) j}
    (same : row = Retained) : SignatureNativeReedyScopedRoofOperations.keptKan arity cell shape cut hit same =
      (keptLiftOf arity cell shape cut hit same).liftKan (shape.sort j).apex.family.kan := by
  cases same
  apply FamilyMap.Lift.liftKan_unique
  exact FamilyMap.identity_preserves (shape.sort j).apex.family.kan

private theorem keptComparison {Z : Context.{u}}
    {row : Entry shape (carriers arity cell X Y) (profiles arity cell X Y) (requests arity cell X Y) j}
    (same : row = Retained) {before : Map Z row.total} {after : Map Z (shape.sort j).apex.total}
    (reads : HEq before after) : before.thenMap (keptFamilyOf arity cell shape cut hit same).value = after := by
  cases same
  cases reads
  rfl

local notation "KeptArrow" => SignatureNativeReedyOriginalAnchorChart.originalToKept arity cell shape assoc cut extra bound first edge hit
local notation "KeptTriangle" => SignatureNativeReedyOriginalAnchorChart.originalToKept_triangle arity cell shape assoc cut extra bound first edge hit
local notation "CanonKept" => SignatureNativeRoofExteriorScopedTransfer.toKept arity cell First (shape.arrow edge) KeptArrow KeptTriangle

/-- The literal kept target reads the scoped full filler along the
    original anchor route and its original selected response. -/
theorem kept_filling {d : Nat} (box : Box (Project i (.anchored first)) d)
    (ok : Cofibrations.original.allows box.extent)
    (original : (KeptArrow).value.value.apply ((shape.sort first.anchor.1).apex.family.kan.cchmFilling.fill
          ((AnchorProjection).mapBox box) ok) =
      (shape.sort j).apex.family.kan.cchmFilling.fill
        ((KeptArrow).value.display.value.mapBox ((AnchorProjection).mapBox box)) ok) :
    (Move (.anchored first) (.kept hit)).value.apply ((Chosen i (.anchored first)).cchmFilling.fill box ok) =
      (Chosen j (.kept hit)).cchmFilling.fill ((Move (.anchored first) (.kept hit)).mapBox box) ok := by
  rw [anchored_parameterKan arity cell shape assoc cut extra bound first]
  let eq := exactTarget arity cell shape cut extra bound hit
  let chosen := (shape.sort j).apex.family.kan
  let after := keptFamilyOf arity cell shape cut hit eq
  let liftAfter := keptLiftOf arity cell shape cut hit eq
  have known := keptChoice arity cell shape cut hit eq
  change (Move (.anchored first) (.kept hit)).value.apply
      ((SignatureNativeReedyOriginalAnchorChart.kan arity cell shape assoc cut extra bound first).cchmFilling.fill box ok) =
      (SignatureNativeReedyScopedRoofOperations.keptKan arity cell shape cut hit eq).cchmFilling.fill
        ((Move (.anchored first) (.kept hit)).mapBox box) ok
  rw [known]
  let actual := Move (.anchored first) (.kept hit)
  let source := SignatureNativeRoofProfileBaseChange.chosen arity cell First
  let scopedBox := (ChartI).mapBox box
  have projected : (AnchorProjection).mapBox box =
      (SignatureNativeRoofProfileBaseChange.toAnchor arity cell First).mapBox scopedBox :=
    (FamilyMap.mapBox_then (ChartI) (SignatureNativeRoofProfileBaseChange.toAnchor arity cell First) box).symm
  have same := (congrArg (KeptArrow).value.value.apply
      ((shape.sort first.anchor.1).apex.family.kan.cchmFilling.fill_equal projected.symm ok ok)).trans
      (original.trans (chosen.cchmFilling.fill_equal
        (congrArg (KeptArrow).value.display.value.mapBox projected) ok ok))
  exact SignatureNativeRoofAnchoredChange.filling_at (ChartI) after actual (CanonKept) rfl
    (keptComparison arity cell shape cut hit eq
      (SignatureNativeReedyOriginalAnchorChart.kept_reads arity cell shape assoc cut extra bound first edge hit))
    (LiftI) liftAfter source chosen box ok
    (SignatureNativeRoofExteriorScopedTransfer.toKept_filling arity cell First (shape.arrow edge) scopedBox ok
      KeptArrow KeptTriangle same)

end ToKept

end
end NatCubical.Glue.Sections.SignatureNativeScopedReedyAnchorFilling
