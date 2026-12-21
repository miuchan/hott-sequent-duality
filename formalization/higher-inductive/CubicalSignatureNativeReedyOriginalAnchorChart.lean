import CubicalSignatureNativeReedyAugmentedBoundaryReads
import CubicalSignatureNativeReedyRoofBoundaryKan
import CubicalSignatureNativeRoofExteriorScopedTransfer

namespace NatCubical.Glue.Sections.SignatureNativeReedyOriginalAnchorChart

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeRoofExteriorProfiles (category Profile index move request carriers profiles requests)
open SignatureNativeRelativeReedyReplacement (Entry predecessorShape predecessorValues freeRelative)
open SignatureNativeReedyRoofBoundaryKan (start complete)
open SignatureNativeReedyAugmentedProfile (space forget change)
open SignatureNativeReedyAugmentedBoundaryReads (anchorCoordinate anchorRoute originalRoute originalRoute_composes originalAnchor originalAnchor_square)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownOutgoingMatchingKan (Assoc)
open BrownBoundaryAnchor (Cone Route)
open CubicalMaps (Iso)

set_option autoImplicit false
set_option quotPrecheck false

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}
  (shape : BrownDiagramMatching.Shape (category arity cell X Y)) (assoc : Assoc shape) (cut extra : Nat)
  (bound : ∀ i, shape.rank i < cut+extra)

local notation "Raw" => complete arity cell shape cut extra

private theorem exact_entry (i : shape.Node) (hit : shape.rank i < cut) :
    (Raw).entry i (bound i) = (start arity cell shape cut).entry i hit :=
  SignatureNativeReedyBoundaryCompletion.boundary_entry freeRelative (start arity cell shape cut) extra i hit

private def equalIso {E F : Context.{u}} (same : E = F) : Iso E F := by
  cases same
  exact ⟨Map.identityMap E, Map.identityMap E, fun _ => rfl, fun _ => rfl⟩

variable {i : shape.Node} (cone : Cone (predecessorShape (complete arity cell shape cut extra) assoc (Nat.le_of_lt (bound i))) cut)

abbrev parameter := (forget Raw assoc bound cut i (.anchored cone)).thenMap (index arity cell (shape.sort i))

private abbrev anchorEdge : (category arity cell X Y).Hom (shape.sort i) (shape.sort cone.anchor.1) :=
  shape.arrow cone.anchor.2
private abbrev form (row : Entry shape (carriers arity cell X Y) (profiles arity cell X Y) (requests arity cell X Y) cone.anchor.1) :=
  row.over.pullback (move arity cell (anchorEdge arity cell shape assoc cut extra bound cone))

/-- The augmented parameter remembers the exact original kept anchor,
    under the equality of its retained boundary row. -/
def chart : Iso (space Raw assoc bound cut i (.anchored cone))
    (SignatureNativeRoofProfileBaseChange.anchored arity cell (anchorEdge arity cell shape assoc cut extra bound cone)) :=
  equalIso (congrArg (form arity cell shape assoc cut extra bound cone)
    (exact_entry arity cell shape cut extra bound cone.anchor.1 cone.present))


private theorem chart_first {row : Entry shape (carriers arity cell X Y) (profiles arity cell X Y)
    (requests arity cell X Y) cone.anchor.1}
    (same : row = (start arity cell shape cut).entry cone.anchor.1 cone.present) :
    (equalIso (congrArg (form arity cell shape assoc cut extra bound cone) same)).forward.thenMap
      ((request arity cell (shape.sort cone.anchor.1)).pullbackProjection
        (move arity cell (anchorEdge arity cell shape assoc cut extra bound cone))) =
    row.over.pullbackProjection (move arity cell (anchorEdge arity cell shape assoc cut extra bound cone)) := by
  cases same
  rfl

/-- Reidentifying the held anchor leaves the entire paired exterior profile unchanged. -/
theorem chart_profile : (chart arity cell shape assoc cut extra bound cone).forward.thenMap
    ((request arity cell (shape.sort cone.anchor.1)).pullbackProjection
      (move arity cell (anchorEdge arity cell shape assoc cut extra bound cone))) =
    forget Raw assoc bound cut i (.anchored cone) :=
  chart_first arity cell shape assoc cut extra bound cone
    (exact_entry arity cell shape cut extra bound cone.anchor.1 cone.present)

private theorem chart_projection
    {row : Entry shape (carriers arity cell X Y) (profiles arity cell X Y) (requests arity cell X Y) cone.anchor.1}
    (same : row = (start arity cell shape cut).entry cone.anchor.1 cone.present) :
    (equalIso (congrArg (form arity cell shape assoc cut extra bound cone) same)).forward.thenMap
      (SignatureNativeRoofProfileBaseChange.arityProjection arity cell (anchorEdge arity cell shape assoc cut extra bound cone)) =
    (row.over.pullbackProjection (move arity cell (anchorEdge arity cell shape assoc cut extra bound cone))).thenMap
      (index arity cell (shape.sort i)) := by
  cases same
  rfl

/-- The exact chart changes neither the arity parameter nor its map. -/
theorem chart_arity : (chart arity cell shape assoc cut extra bound cone).forward.thenMap
    (SignatureNativeRoofProfileBaseChange.arityProjection arity cell (anchorEdge arity cell shape assoc cut extra bound cone)) =
    parameter arity cell shape assoc cut extra bound cone :=
  chart_projection arity cell shape assoc cut extra bound cone
    (exact_entry arity cell shape cut extra bound cone.anchor.1 cone.present)

private theorem chart_second
    {row : Entry shape (carriers arity cell X Y) (profiles arity cell X Y) (requests arity cell X Y) cone.anchor.1}
    (same : row = (start arity cell shape cut).entry cone.anchor.1 cone.present) :
    HEq ((equalIso (congrArg (form arity cell shape assoc cut extra bound cone) same)).forward.thenMap
      (SignatureNativeRoofProfileBaseChange.toAnchor arity cell (anchorEdge arity cell shape assoc cut extra bound cone)).value)
    (row.over.pullbackForget (move arity cell (anchorEdge arity cell shape assoc cut extra bound cone))) := by
  cases same
  rfl

/-- Its second coordinate is the literal outgoing anchor read in the
    structural augmented diagram. -/
theorem chart_anchor : HEq ((chart arity cell shape assoc cut extra bound cone).forward.thenMap
    (SignatureNativeRoofProfileBaseChange.toAnchor arity cell (anchorEdge arity cell shape assoc cut extra bound cone)).value)
    (anchorCoordinate Raw assoc bound cut cone) :=
  chart_second arity cell shape assoc cut extra bound cone
    (exact_entry arity cell shape cut extra bound cone.anchor.1 cone.present)


/-- The chart retains the original input arity as a family map. -/
def family : FamilyMap (parameter arity cell shape assoc cut extra bound cone)
    (SignatureNativeRoofProfileBaseChange.arityProjection arity cell (anchorEdge arity cell shape assoc cut extra bound cone))
    (Map.identityMap _) :=
  ⟨(chart arity cell shape assoc cut extra bound cone).forward, fun point =>
    congrArg (fun map => map.apply point) (chart_arity arity cell shape assoc cut extra bound cone)⟩

/-- The inverse chart gives the actual Cartesian lifts along that identity. -/
def lift : (family arity cell shape assoc cut extra bound cone).Lift where
  lift _ point _ := (chart arity cell shape assoc cut extra bound cone).backward.apply point
  lift_parameter _ point reads := ((family arity cell shape assoc cut extra bound cone).over _).symm.trans
    ((congrArg (fun value => (SignatureNativeRoofProfileBaseChange.arityProjection arity cell
      (anchorEdge arity cell shape assoc cut extra bound cone)).apply value)
      ((chart arity cell shape assoc cut extra bound cone).forward_backward point)).trans reads)
  lift_value _ point _ := (chart arity cell shape assoc cut extra bound cone).forward_backward point
  ext {_} {left right} _ same :=
    ((chart arity cell shape assoc cut extra bound cone).backward_forward left).symm.trans
      ((congrArg (chart arity cell shape assoc cut extra bound cone).backward.apply same).trans
        ((chart arity cell shape assoc cut extra bound cone).backward_forward right))

/-- Read a scoped operation from the exact original anchor base change. -/
def kan : Kan Cofibrations.original (parameter arity cell shape assoc cut extra bound cone) :=
  (lift arity cell shape assoc cut extra bound cone).liftKan
    (SignatureNativeRoofProfileBaseChange.chosen arity cell (anchorEdge arity cell shape assoc cut extra bound cone))

/-- The actual scoped chart preserves the readback operation box by box. -/
theorem preserves : (family arity cell shape assoc cut extra bound cone).Preserves
    (kan arity cell shape assoc cut extra bound cone)
    (SignatureNativeRoofProfileBaseChange.chosen arity cell (anchorEdge arity cell shape assoc cut extra bound cone)) :=
  (lift arity cell shape assoc cut extra bound cone).liftKan_preserves
    (SignatureNativeRoofProfileBaseChange.chosen arity cell (anchorEdge arity cell shape assoc cut extra bound cone))

section RetainedRoute

variable {a b : (predecessorShape (complete arity cell shape cut extra) assoc (Nat.le_of_lt (bound i))).Node} (route : Route (predecessorShape (complete arity cell shape cut extra) assoc (Nat.le_of_lt (bound i))) a b)
  (leftHit : shape.rank a.1 < cut) (rightHit : shape.rank b.1 < cut)

private theorem id_map_heq {A B : Context.{u}} (same : A = B) : HEq (Map.identityMap A) (Map.identityMap B) := by
  cases same
  rfl

include leftHit rightHit in
/-- Restricting the actual root route to retained slots recovers the
    original strict recorded roof arrow on its whole displayed family. -/
theorem route_reads : HEq ((predecessorValues Raw).arrow route.arrow)
    (originalRoute Raw assoc bound route).value.value := by
  cases route with
  | here => exact id_map_heq (congrArg (fun row => row.total) (exact_entry arity cell shape cut extra bound a.1 leftHit))
  | there factor =>
    exact SignatureNativeReedyBoundaryCompletion.boundary_arrow freeRelative
      (start arity cell shape cut) extra factor.edge leftHit rightHit

end RetainedRoute

private theorem compose_heq {A B B' C C' : Context.{u}} (middle : B = B') (last : C = C')
    {f : Map A B} {next : Map A B'} {g : Map B C} {after : Map B' C'}
    (first : HEq f next) (second : HEq g after) : HEq (f.thenMap g) (next.thenMap after) := by
  cases middle
  cases last
  cases first
  cases second
  rfl

section Change

variable {j : shape.Node} (next : Cone (predecessorShape (complete arity cell shape cut extra)
  assoc (Nat.le_of_lt (bound j))) cut) (edge : shape.Edge i j)

local notation "Origin" => originalAnchor Raw assoc bound cut cone next edge
local notation "ReadI" => chart arity cell shape assoc cut extra bound cone
local notation "ReadJ" => chart arity cell shape assoc cut extra bound next
local notation "RawChange" => change Raw assoc bound cut (.anchored cone) (.anchored next) edge
local notation "First" => shape.arrow cone.anchor.2
local notation "Next" => shape.arrow next.anchor.2
local notation "Canonical" => SignatureNativeRoofAnchoredChange.change arity cell (shape.arrow edge) First Next Origin
  (originalAnchor_square Raw assoc bound cut cone next edge)

private theorem raw_arity : (RawChange).thenMap (parameter arity cell shape assoc cut extra bound next) =
    (parameter arity cell shape assoc cut extra bound cone).thenMap (arity.change (shape.arrow edge).value.old) := by
  have profile : (move arity cell (shape.arrow edge)).thenMap (index arity cell (shape.sort j)) =
      (index arity cell (shape.sort i)).thenMap (arity.change (shape.arrow edge).value.old) :=
    Map.equal_of_apply_eq fun point =>
      (SignatureNativeSmallAttachmentRoofConnector.pairChange arity cell (shape.sort i) (shape.sort j) (shape.arrow edge)).over point
  exact (congrArg (fun read => read.thenMap (index arity cell (shape.sort j)))
    (SignatureNativeReedyAugmentedProfile.change_forget Raw assoc bound cut (.anchored cone) (.anchored next) edge)).trans
    (congrArg (forget Raw assoc bound cut i (.anchored cone)).thenMap profile)

/-- The actual inter-scope change is the canonical arity-base-change
    arrow over the original retained anchor route, at every cube. -/
theorem change_reads : (RawChange).thenMap (ReadJ).forward = (ReadI).forward.thenMap (Canonical).value := by
  apply Map.equal_of_apply_eq
  intro rank point
  apply (SignatureNativeRoofProfileBaseChange.anchorLift arity cell Next).ext
  · have before := congrArg (fun map => map.apply ((RawChange).apply point))
      (chart_arity arity cell shape assoc cut extra bound next)
    have middle := congrArg (fun map => map.apply point) (raw_arity arity cell shape assoc cut extra bound cone next edge)
    have after := congrArg (arity.change (shape.arrow edge).value.old).apply
      (congrArg (fun map => map.apply point) (chart_arity arity cell shape assoc cut extra bound cone))
    exact before.trans (middle.trans (after.symm.trans ((Canonical).over ((ReadI).forward.apply point)).symm))
  · have firstType := congrArg (fun row => row.total)
      (exact_entry arity cell shape cut extra bound cone.anchor.1 cone.present)
    have nextType := congrArg (fun row => row.total)
      (exact_entry arity cell shape cut extra bound next.anchor.1 next.present)
    let oldAnchor := (SignatureNativeRoofProfileBaseChange.toAnchor arity cell Next).value
    have target := compose_heq rfl nextType.symm (HEq.rfl (a := RawChange))
      (chart_anchor arity cell shape assoc cut extra bound next)
    have routed := SignatureNativeReedyAugmentedBoundaryReads.change_anchored Raw assoc bound cut cone next edge
    have source := compose_heq firstType nextType
      (chart_anchor arity cell shape assoc cut extra bound cone).symm
      (route_reads arity cell shape assoc cut extra bound (anchorRoute Raw assoc bound cut cone next edge)
        cone.present next.present)
    have canonical := congrArg (ReadI).forward.thenMap
      (SignatureNativeRoofAnchoredChange.change_anchor arity cell (shape.arrow edge) First Next Origin
        (originalAnchor_square Raw assoc bound cut cone next edge))
    have agreement : ((RawChange).thenMap (ReadJ).forward).thenMap oldAnchor =
        ((ReadI).forward.thenMap (Canonical).value).thenMap oldAnchor :=
      eq_of_heq (target.trans ((heq_of_eq routed).trans (source.trans (heq_of_eq canonical.symm))))
    exact congrArg (fun map => map.apply point) agreement

end Change

section Exit

variable {j : shape.Node} (edge : shape.Edge i j)

/-- When the target has no anchor, the actual augmented change is the
    original exterior profile change of the charted source. -/
theorem absent_reads (missing : ∀ {k : shape.Node}, shape.Edge j k → ¬shape.rank k < cut) :
    change Raw assoc bound cut (.anchored cone) (.absent missing) edge =
      (chart arity cell shape assoc cut extra bound cone).forward.thenMap
        (SignatureNativeRoofExteriorScopedTransfer.forgetAnchor arity cell (shape.arrow cone.anchor.2) (shape.arrow edge)).value :=
  (SignatureNativeReedyAugmentedBoundaryReads.change_absent Raw assoc bound cut (.anchored cone) missing edge).trans
    (congrArg (fun profile => profile.thenMap (move arity cell (shape.arrow edge)))
      (chart_profile arity cell shape assoc cut extra bound cone).symm)

variable (hit : shape.rank j < cut)

private abbrev intoBoundary := cone.route ⟨j, edge⟩ hit

/-- The actual old roof map into a retained target, read at the source anchor. -/
abbrev originalToKept := originalRoute Raw assoc bound (intoBoundary arity cell shape assoc cut extra bound cone edge hit)

abbrev originalToKept_triangle := originalRoute_composes Raw assoc bound
  (intoBoundary arity cell shape assoc cut extra bound cone edge hit)

/-- The actual augmented map to a kept scope is exactly the old route
    from the source anchor, on the full original displayed carrier. -/
theorem kept_reads : HEq (change Raw assoc bound cut (.anchored cone) (.kept hit) edge)
    ((chart arity cell shape assoc cut extra bound cone).forward.thenMap
      (SignatureNativeRoofExteriorScopedTransfer.toKept arity cell (shape.arrow cone.anchor.2) (shape.arrow edge)
        (originalToKept arity cell shape assoc cut extra bound cone edge hit)
        (originalToKept_triangle arity cell shape assoc cut extra bound cone edge hit)).value) := by
  have firstType := congrArg (fun row => row.total)
    (exact_entry arity cell shape cut extra bound cone.anchor.1 cone.present)
  have nextType := congrArg (fun row => row.total) (exact_entry arity cell shape cut extra bound j hit)
  have source := compose_heq firstType nextType (chart_anchor arity cell shape assoc cut extra bound cone).symm
    (route_reads arity cell shape assoc cut extra bound (intoBoundary arity cell shape assoc cut extra bound cone edge hit)
      cone.present hit)
  exact (heq_of_eq (SignatureNativeReedyAugmentedBoundaryReads.read_anchored Raw assoc bound cut cone edge hit)).trans source

end Exit

end
end NatCubical.Glue.Sections.SignatureNativeReedyOriginalAnchorChart
