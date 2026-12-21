import CubicalSignatureNativeReedyAugmentedProfile
import CubicalSignatureNativeReedyAnchorOperations
import CubicalSignatureNativeRelativeReedyRoofRendering

namespace NatCubical.Glue.Sections.SignatureNativeReedyRoofAugmentedProfile

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles (category Profile requests index)
open SignatureNativeReedyRoofBoundaryKan (start complete chosen projects)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase)
open SignatureNativeReedyAugmentedProfile (Case space forget augment_forget change_forget change_comp augment_change)
open SignatureNativeRelativeReedyReplacement (freeRelative predecessorShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownOutgoingMatchingKan (Assoc)
open BrownBoundaryAnchor (Cone)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}
  (shape : BrownDiagramMatching.Shape (category arity cell X Y)) (assoc : Assoc shape) (cut extra : Nat)
  (bound : ∀ i, shape.rank i < cut+extra)
  (coverage : ∀ i, cut ≤ shape.rank i → BoundaryCase arity cell shape assoc cut extra i (bound i))

private abbrev raw := complete arity cell shape cut extra
private abbrev entry (i : shape.Node) := (raw arity cell shape cut extra).entry i (bound i)

local notation "Raw" => raw arity cell shape cut extra

/-- At the prescribed boundary retain exactly its actual original
    carrier; elsewhere retain the actual prescribed boundary anchor. -/
def kind (i : shape.Node) : Case Raw assoc bound cut i :=
  if kept : shape.rank i < cut then .kept kept
  else match coverage i (Nat.le_of_not_gt kept) with
    | .absent noneReach => .absent (@noneReach)
    | .anchored cone => .anchored cone

local notation "Kind" => kind arity cell shape assoc cut extra bound coverage

abbrev Q (i : shape.Node) := space Raw assoc bound cut i (Kind i)

/-- Recover the original paired profile from the augmented parameter. -/
abbrev toProfile (i : shape.Node) := forget Raw assoc bound cut i (Kind i)

/-- Recover the actual original input arity from its augmented parameter. -/
abbrev toInput (i : shape.Node) := (toProfile arity cell shape assoc cut extra bound coverage i).thenMap
  (index arity cell (shape.sort i))

/-- The actual two exterior coordinate maps on the augmented parameters. -/
abbrev left (i : shape.Node) := (toProfile arity cell shape assoc cut extra bound coverage i).thenMap
  (SignatureNativeRoofExteriorProfiles.left arity cell (shape.sort i)).value

abbrev right (i : shape.Node) := (toProfile arity cell shape assoc cut extra bound coverage i).thenMap
  (SignatureNativeRoofExteriorProfiles.right arity cell (shape.sort i)).value

abbrev inputOver (i : shape.Node) := (entry arity cell shape cut extra bound i).over.thenMap
  (index arity cell (shape.sort i))

/-- The actual completed carrier maps over its original arity into the
    augmented parameter. -/
def augment (i : shape.Node) : FamilyMap (inputOver arity cell shape cut extra bound i)
    (toInput arity cell shape assoc cut extra bound coverage i) (Map.identityMap _) :=
  ⟨SignatureNativeReedyAugmentedProfile.augment Raw assoc bound cut i (Kind i), fun point =>
    congrArg (fun map : Map (entry arity cell shape cut extra bound i).total (Profile arity cell (shape.sort i)) =>
      (index arity cell (shape.sort i)).apply (map.apply point))
      (augment_forget Raw assoc bound cut i (Kind i))⟩

/-- Actual changes of augmented parameters preserve strict composition. -/
abbrev move {i j : shape.Node} (edge : shape.Edge i j) := SignatureNativeReedyAugmentedProfile.change Raw assoc bound cut (Kind i) (Kind j) edge

theorem move_comp {i j k : shape.Node} (first : shape.Edge i j) (next : shape.Edge j k) :
    (move arity cell shape assoc cut extra bound coverage first).thenMap (move arity cell shape assoc cut extra bound coverage next) =
      move arity cell shape assoc cut extra bound coverage (shape.compose first next) :=
  change_comp Raw assoc bound cut (Kind i) (Kind j) (Kind k) first next

theorem move_profile {i j : shape.Node} (edge : shape.Edge i j) :
    (move arity cell shape assoc cut extra bound coverage edge).thenMap (toProfile arity cell shape assoc cut extra bound coverage j) =
      (toProfile arity cell shape assoc cut extra bound coverage i).thenMap (SignatureNativeRoofExteriorProfiles.move arity cell (shape.arrow edge)) :=
  change_forget Raw assoc bound cut (Kind i) (Kind j) edge

theorem move_input {i j : shape.Node} (edge : shape.Edge i j) :
    (move arity cell shape assoc cut extra bound coverage edge).thenMap (toInput arity cell shape assoc cut extra bound coverage j) =
      (toInput arity cell shape assoc cut extra bound coverage i).thenMap (arity.change (shape.arrow edge).value.old) := by
  have exactIndex : (SignatureNativeRoofExteriorProfiles.move arity cell (shape.arrow edge)).thenMap (index arity cell (shape.sort j)) =
      (index arity cell (shape.sort i)).thenMap (arity.change (shape.arrow edge).value.old) :=
    Map.equal_of_apply_eq fun point => (SignatureNativeSmallAttachmentRoofConnector.pairChange arity cell
      (shape.sort i) (shape.sort j) (shape.arrow edge)).over point
  exact (congrArg (fun map => map.thenMap (index arity cell (shape.sort j)))
    (move_profile arity cell shape assoc cut extra bound coverage edge)).trans
      (congrArg (toProfile arity cell shape assoc cut extra bound coverage i).thenMap exactIndex)

/-- A change of augmented parameter is an actual map over the original
    change of input arity. -/
def moveFamily {i j : shape.Node} (edge : shape.Edge i j) : FamilyMap
    (toInput arity cell shape assoc cut extra bound coverage i) (toInput arity cell shape assoc cut extra bound coverage j)
    (arity.change (shape.arrow edge).value.old) :=
  ⟨move arity cell shape assoc cut extra bound coverage edge,
    fun point => congrArg (fun map => map.apply point) (move_input arity cell shape assoc cut extra bound coverage edge)⟩

theorem move_left {i j : shape.Node} (edge : shape.Edge i j) :
    (move arity cell shape assoc cut extra bound coverage edge).thenMap (left arity cell shape assoc cut extra bound coverage j) =
      left arity cell shape assoc cut extra bound coverage i :=
  (congrArg (fun map => map.thenMap (SignatureNativeRoofExteriorProfiles.left arity cell (shape.sort j)).value)
    (move_profile arity cell shape assoc cut extra bound coverage edge)).trans
      (congrArg (toProfile arity cell shape assoc cut extra bound coverage i).thenMap
        (SignatureNativeRoofExteriorProfiles.move_left arity cell (shape.arrow edge)))

theorem move_right {i j : shape.Node} (edge : shape.Edge i j) :
    (move arity cell shape assoc cut extra bound coverage edge).thenMap (right arity cell shape assoc cut extra bound coverage j) =
      right arity cell shape assoc cut extra bound coverage i :=
  (congrArg (fun map => map.thenMap (SignatureNativeRoofExteriorProfiles.right arity cell (shape.sort j)).value)
    (move_profile arity cell shape assoc cut extra bound coverage edge)).trans
      (congrArg (toProfile arity cell shape assoc cut extra bound coverage i).thenMap
        (SignatureNativeRoofExteriorProfiles.move_right arity cell (shape.arrow edge)))

theorem augment_move {i j : shape.Node} (edge : shape.Edge i j) :
    (augment arity cell shape assoc cut extra bound coverage i).value.thenMap (move arity cell shape assoc cut extra bound coverage edge) =
      ((Raw).move edge (bound i) (bound j)).thenMap (augment arity cell shape assoc cut extra bound coverage j).value :=
  augment_change Raw assoc bound cut (Kind i) (Kind j) edge

theorem kept (i : shape.Node) (hit : shape.rank i < cut) : Kind i = .kept hit := by
  unfold kind
  rw [dite_eq_left hit]

/-- At a kept vertex the entire actual carrier is the augmented parameter. -/
theorem kept_space (i : shape.Node) (hit : shape.rank i < cut) :
    Q arity cell shape assoc cut extra bound coverage i = (entry arity cell shape cut extra bound i).total :=
  congrArg (space Raw assoc bound cut i) (kept arity cell shape assoc cut extra bound coverage i hit)

private theorem augment_heq (i : shape.Node) {first next : Case Raw assoc bound cut i} (same : first = next) :
    HEq (SignatureNativeReedyAugmentedProfile.augment Raw assoc bound cut i first)
      (SignatureNativeReedyAugmentedProfile.augment Raw assoc bound cut i next) := by
  cases same
  rfl

theorem kept_map (i : shape.Node) (hit : shape.rank i < cut) :
    HEq (augment arity cell shape assoc cut extra bound coverage i).value (Map.identityMap (entry arity cell shape cut extra bound i).total) :=
  augment_heq arity cell shape assoc cut extra bound i (kept arity cell shape assoc cut extra bound coverage i hit)

private abbrev operations := SignatureNativeReedyBoundaryCompletion.interiorKan freeRelative (start arity cell shape cut) extra

/-- Each actual augmentation is Kan over its whole new parameter.
    Off the boundary this is the absent or anchored matching argument. -/
def augment_relativeKan (i : shape.Node) : Kan Cofibrations.original (augment arity cell shape assoc cut extra bound coverage i).value := by
  change Kan Cofibrations.original (SignatureNativeReedyAugmentedProfile.augment Raw assoc bound cut i (Kind i))
  unfold kind
  by_cases hit : shape.rank i < cut
  · rw [dite_eq_left hit]
    exact (UniformFillers.identity (entry arity cell shape cut extra bound i).total Cofibrations.original).kan
  · rw [dite_eq_right hit]
    cases coverage i (Nat.le_of_not_gt hit) with
    | absent missing =>
      exact SignatureNativeReedyRoofWithoutBoundary.overProfileKan arity cell shape cut extra assoc i (bound i)
        (Nat.le_of_not_gt hit) (@missing)
    | anchored cone =>
      exact SignatureNativeReedyAnchorExtraction.kan Raw assoc (bound i) cut cone
        (operations arity cell shape cut extra i (bound i) (Nat.le_of_not_gt hit)) extra
        (fun slot => Nat.lt_trans (shape.descends slot.2) (bound i)) (operations arity cell shape cut extra)

variable (keepLeft : ∀ j, shape.rank j < cut →
  (shape.sort j).left.display.value.Preserves (shape.sort j).apex.family.kan X.family.kan)
  (keepRight : ∀ j, shape.rank j < cut →
    (shape.sort j).right.display.value.Preserves (shape.sort j).apex.family.kan Y.family.kan)
  (keepEdges : ∀ {j k : shape.Node} (edge : shape.Edge j k), shape.rank j < cut →
    (shape.arrow edge).value.display.value.Preserves (shape.sort j).apex.family.kan (shape.sort k).apex.family.kan)

/-- The prescribed input operation on each augmented parameter: the
    old whole operation at a kept vertex, the exterior operation without
    an anchor, and the paired pointwise operation with an anchor. -/
def kanAt (i : shape.Node) (state : Case Raw assoc bound cut i) :
    Kan Cofibrations.original ((forget Raw assoc bound cut i state).thenMap (index arity cell (shape.sort i))) :=
  match state with
  | .kept _ => chosen arity cell shape cut keepLeft keepRight (@keepEdges) extra i (bound i)
  | .absent _ => SignatureNativeRoofExteriorProfiles.kan arity cell (shape.sort i)
  | .anchored cone => SignatureNativeReedyAnchorOperations.chosenAnchor arity cell shape assoc cut extra (bound i) cone
      keepLeft keepRight (@keepEdges)

abbrev kan (i : shape.Node) := kanAt arity cell shape assoc cut extra bound keepLeft keepRight (@keepEdges) i (Kind i)

private def augmentAt (i : shape.Node) (state : Case Raw assoc bound cut i) : FamilyMap
    (inputOver arity cell shape cut extra bound i) ((forget Raw assoc bound cut i state).thenMap (index arity cell (shape.sort i))) (Map.identityMap _) :=
  ⟨SignatureNativeReedyAugmentedProfile.augment Raw assoc bound cut i state, fun point =>
    congrArg (fun map : Map (entry arity cell shape cut extra bound i).total (Profile arity cell (shape.sort i)) =>
      (index arity cell (shape.sort i)).apply (map.apply point)) (augment_forget Raw assoc bound cut i state)⟩

abbrev augmentCase := @augmentAt

private theorem augmentAt_preserves (i : shape.Node) (state : Case Raw assoc bound cut i) :
    (augmentAt arity cell shape assoc cut extra bound i state).Preserves
      (chosen arity cell shape cut keepLeft keepRight (@keepEdges) extra i (bound i))
      (kanAt arity cell shape assoc cut extra bound keepLeft keepRight (@keepEdges) i state) := by
  cases state with
  | kept _ => exact FamilyMap.identity_preserves (chosen arity cell shape cut keepLeft keepRight (@keepEdges) extra i (bound i))
  | absent _ => exact projects arity cell shape cut keepLeft keepRight (@keepEdges) extra i (bound i)
  | anchored cone =>
    exact SignatureNativeReedyAnchorOperations.toAnchor_preserves arity cell shape assoc cut extra (bound i) cone
      keepLeft keepRight (@keepEdges)

/-- The original raw operation projects exactly to the chosen augmented
    operation over the original arity. -/
theorem augment_preserves (i : shape.Node) : (augment arity cell shape assoc cut extra bound coverage i).Preserves
    (chosen arity cell shape cut keepLeft keepRight (@keepEdges) extra i (bound i))
    (kan arity cell shape assoc cut extra bound coverage keepLeft keepRight (@keepEdges) i) :=
  augmentAt_preserves arity cell shape assoc cut extra bound keepLeft keepRight (@keepEdges) i (Kind i)

private theorem input_heq (i : shape.Node) {first next : Case Raw assoc bound cut i} (same : first = next) :
    HEq ((forget Raw assoc bound cut i first).thenMap (index arity cell (shape.sort i)))
      ((forget Raw assoc bound cut i next).thenMap (index arity cell (shape.sort i))) := by
  cases same
  rfl

/-- The kept augmented parameter has the exact original input projection. -/
theorem kept_input (i : shape.Node) (hit : shape.rank i < cut) :
    HEq (toInput arity cell shape assoc cut extra bound coverage i) (inputOver arity cell shape cut extra bound i) :=
  input_heq arity cell shape assoc cut extra bound i (kept arity cell shape assoc cut extra bound coverage i hit)

private theorem kan_heq (i : shape.Node) {first next : Case Raw assoc bound cut i} (same : first = next) :
    HEq (kanAt arity cell shape assoc cut extra bound keepLeft keepRight (@keepEdges) i first)
      (kanAt arity cell shape assoc cut extra bound keepLeft keepRight (@keepEdges) i next) := by
  cases same
  rfl

/-- A kept augmented parameter uses literally the original displayed Kan operation. -/
theorem kept_kan (i : shape.Node) (hit : shape.rank i < cut) :
    HEq (kan arity cell shape assoc cut extra bound coverage keepLeft keepRight (@keepEdges) i)
      (shape.sort i).apex.family.kan :=
  (kan_heq arity cell shape assoc cut extra bound keepLeft keepRight (@keepEdges) i
    (kept arity cell shape assoc cut extra bound coverage i hit)).trans
      (SignatureNativeReedyRoofBoundaryKan.keeps_chosen arity cell shape cut keepLeft keepRight (@keepEdges) extra i hit (bound i))

end
end NatCubical.Glue.Sections.SignatureNativeReedyRoofAugmentedProfile
