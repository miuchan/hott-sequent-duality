import CubicalSignatureNativeReedyRoofAugmentedProfile
import CubicalSignatureNativeRelativeStationaryBoundary

namespace NatCubical.Glue.Sections.SignatureNativeRelativeReedyStationaryCharts

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles (category Profile index request)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase entry operation atNode)
open SignatureNativeReedyRoofBoundaryKan (complete)
open SignatureNativeReedyAugmentedProfile (Case augment forget augment_forget)
open SignatureNativeRelativeRoofRendering (Rendering Chart roofOf)
open SignatureNativeRelativeStationaryRoof (sourceProject pathProject pathKan canonicalChart)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open SignatureNativeFullGuardedJSmallness (displayedSmall)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownOutgoingMatchingKan (Assoc)

universe u
noncomputable section
set_option maxHeartbeats 850000

section Retag

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)} {R : (category arity cell X Y).Obj}
  {E : Context.{u}} {first next : Map E (Profile arity cell R)} (same : first = next)

abbrev retagKan (old : Kan Cofibrations.original (first.thenMap (index arity cell R))) :
    Kan Cofibrations.original (next.thenMap (index arity cell R)) :=
  (congrArg (fun map => map.thenMap (index arity cell R)) same) ▸ old

theorem retagKan_heq (old : Kan Cofibrations.original (first.thenMap (index arity cell R))) :
    HEq (retagKan arity cell same old) old := by
  cases same
  rfl

private abbrev retagRead {seed : Map R.apex.total E} (reads : seed.thenMap first = request arity cell R) :
    seed.thenMap next = request arity cell R :=
  (congrArg seed.thenMap same).symm.trans reads

variable {old : Kan Cofibrations.original (first.thenMap (index arity cell R))}
  {seed : Map R.apex.total E} {reads : seed.thenMap first = request arity cell R}
  (render : Rendering arity cell R first old seed reads)

def retagRender : Rendering arity cell R next (retagKan arity cell same old) seed (retagRead arity cell same reads) := by
  cases same
  exact render

theorem retagRender_roof :
    roofOf arity cell seed (retagRead arity cell same reads) (retagRender arity cell same render) =
      roofOf arity cell seed reads render := by
  cases same
  rfl

theorem retagRender_encode :
    HEq (retagRender arity cell same render).chart.encode.value render.chart.encode.value := by
  cases same
  rfl

theorem retagRender_decode :
    HEq (retagRender arity cell same render).chart.decode.value render.chart.decode.value := by
  cases same
  rfl

end Retag

private theorem retagPreserves {B E Q : Context.{u}} {first next : Map E B} {profile : Map Q B}
    (same : first = next) {k : Kan Cofibrations.original first} {q : Kan Cofibrations.original profile}
    (before : FamilyMap first profile (Map.identityMap _)) (after : FamilyMap next profile (Map.identityMap _))
    (equal : before.value = after.value) (known : before.Preserves k q) :
    after.Preserves (same ▸ k) q := by
  cases same
  have witness : before = after := FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) equal
  cases witness
  intro d box ok
  exact known box ok

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}
  (shape : BrownDiagramMatching.Shape (category arity cell X Y)) (assoc : Assoc shape) (cut extra : Nat)
  (boundaryLeft : ∀ j, shape.rank j < cut →
    (shape.sort j).left.display.value.Preserves (shape.sort j).apex.family.kan X.family.kan)
  (boundaryRight : ∀ j, shape.rank j < cut →
    (shape.sort j).right.display.value.Preserves (shape.sort j).apex.family.kan Y.family.kan)
  (boundaryEdges : ∀ {j k : shape.Node} (edge : shape.Edge j k), shape.rank j < cut →
    (shape.arrow edge).value.display.value.Preserves (shape.sort j).apex.family.kan (shape.sort k).apex.family.kan)
  (smallArity : ∀ old : P.models.Obj, Small.{u} (arity.space old))
  (smallSlots : ∀ j, SmallAt.{u} (Σ k, shape.Edge j k))
  (bound : ∀ i, shape.rank i < cut+extra)
  (coverage : ∀ i, cut ≤ shape.rank i → BoundaryCase arity cell shape assoc cut extra i (bound i))

private abbrev raw := complete arity cell shape cut extra
local notation "Raw" => raw arity cell shape cut extra
local notation "Entry" i => entry arity cell shape cut extra bound i
local notation "Chosen" i => operation arity cell shape cut extra boundaryLeft boundaryRight (@boundaryEdges) bound i
local notation "Original" i => atNode arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
  smallArity smallSlots bound coverage i
local notation "Kind" i => SignatureNativeReedyRoofAugmentedProfile.kind arity cell shape assoc cut extra bound coverage i

variable (i : shape.Node)
variable (state : Case (complete arity cell shape cut extra) assoc bound cut i)

local notation "Augment" => augment Raw assoc bound cut i state
local notation "ProfileOf" => forget Raw assoc bound cut i state
local notation "ProfileOp" => SignatureNativeReedyRoofAugmentedProfile.kanAt arity cell shape assoc cut extra bound
  boundaryLeft boundaryRight (@boundaryEdges) i state

abbrev wholeProject : Map (Entry i).total (Profile arity cell (shape.sort i)) :=
  sourceProject arity cell (augment Raw assoc bound cut i state) (forget Raw assoc bound cut i state)

abbrev chosenAt : Kan Cofibrations.original
    ((wholeProject arity cell shape assoc cut extra bound i state).thenMap (index arity cell (shape.sort i))) :=
  retagKan arity cell (augment_forget Raw assoc bound cut i state).symm (Chosen i)

theorem chosenAt_heq : HEq (chosenAt arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) bound i state)
    (Chosen i) :=
  retagKan_heq arity cell (augment_forget Raw assoc bound cut i state).symm (Chosen i)

abbrev seed_read :
    (Entry i).unit.thenMap (wholeProject arity cell shape assoc cut extra bound i state) = request arity cell (shape.sort i) :=
  (congrArg (Entry i).unit.thenMap (augment_forget Raw assoc bound cut i state)).trans (Entry i).index

abbrev renderAt : Rendering arity cell (shape.sort i) (wholeProject arity cell shape assoc cut extra bound i state)
    (chosenAt arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) bound i state)
    (Entry i).unit (seed_read arity cell shape assoc cut extra bound i state) :=
  retagRender arity cell (augment_forget Raw assoc bound cut i state).symm (Original i)

theorem renderAt_roof :
    roofOf arity cell (Entry i).unit (seed_read arity cell shape assoc cut extra bound i state)
      (renderAt arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity
        smallSlots bound coverage i state) =
    roofOf arity cell (Entry i).unit (Entry i).index (Original i) :=
  retagRender_roof arity cell (augment_forget Raw assoc bound cut i state).symm (Original i)

include assoc boundaryLeft boundaryRight boundaryEdges smallArity smallSlots coverage in
private theorem smallAt : Small.{u} (Entry i).total := fun d =>
  SmallAt.of_surjective (@(Original i).chart.decode.value.apply d)
    (fun point => ⟨(Original i).chart.encode.value.apply point,
      congrArg (fun map => map.apply point) (Original i).chart.encode_decode⟩)
    (displayedSmall (Original i).chart.family.family (smallArity (shape.sort i).apex.old) d)

abbrev keepsAt :=
  (⟨Augment, fun _ => rfl⟩ : FamilyMap ((wholeProject arity cell shape assoc cut extra bound i state).thenMap
    (index arity cell (shape.sort i))) ((ProfileOf).thenMap (index arity cell (shape.sort i))) (Map.identityMap _)).Preserves
    (chosenAt arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) bound i state) ProfileOp

variable (keeps : keepsAt arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) bound i state)

/-- The kept parameter is the whole carrier, so the calibrated chart
    is literally the old one. Both interior cases use its small presentation. -/
def pathChartAt : Chart arity cell (shape.sort i) (pathProject arity cell Augment ProfileOf)
    (pathKan arity cell Augment ProfileOf ProfileOp keeps) := by
  cases state with
  | kept hit =>
    exact SignatureNativeRelativeStationaryBoundary.chart arity cell (Entry i).over (Original i)
  | absent noneReach =>
    exact canonicalChart arity cell _ _ _ keeps (smallAt arity cell shape assoc cut extra boundaryLeft
      boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i)
  | anchored cone =>
    exact canonicalChart arity cell _ _ _ keeps (smallAt arity cell shape assoc cut extra boundaryLeft
      boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i)

theorem keepsAugmented : keepsAt arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) bound i (Kind i) :=
  retagPreserves
    (congrArg (fun map => map.thenMap (index arity cell (shape.sort i))) (augment_forget Raw assoc bound cut i (Kind i)).symm)
    (SignatureNativeReedyRoofAugmentedProfile.augment arity cell shape assoc cut extra bound coverage i)
    ⟨augment Raw assoc bound cut i (Kind i), fun _ => rfl⟩ rfl
    (SignatureNativeReedyRoofAugmentedProfile.augment_preserves arity cell shape assoc cut extra bound coverage
      boundaryLeft boundaryRight (@boundaryEdges) i)

end
end NatCubical.Glue.Sections.SignatureNativeRelativeReedyStationaryCharts
