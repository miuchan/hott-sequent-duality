import CubicalSignatureNativeScopedReedyRoofRendering
import CubicalSignatureNativeRelativeReedyStationaryCharts
import CubicalSignatureNativeRelativeStationaryMaps

namespace NatCubical.Glue.Sections.SignatureNativeScopedReedyStationaryVertex

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles (category Profile index)
open SignatureNativeReedyRoofBoundaryKan (complete)
open SignatureNativeReedyAugmentedProfile (Case space augment forget augment_forget)
open SignatureNativeReedyRoofAugmentedProfile (kind augment_relativeKan kept)
open SignatureNativeScopedReedyRoofRendering
  (entry operation operation_interior carrier_small atNode)
open SignatureNativeReedyScopedRoofOperations (parameterKan chosen)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase)
open SignatureNativeRelativeReedyStationaryCharts
  (retagKan retagKan_heq retagRender retagRender_roof retagRender_encode retagRender_decode)
open SignatureNativeRelativeRoofRendering (Chart)
open SignatureNativeRelativeRoofRenaming (rawOriginal)
open SignatureNativeRelativeStationaryMaps (Vertex)
open SignatureNativeRelativeStationaryRoof (sourceProject pathProject pathKan canonicalChart lower_roof)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open SignatureNativeRelativeReedyReplacement (freeRelative)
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

local notation "Raw" => complete arity cell shape cut extra
local notation "Now" => entry arity cell shape cut extra bound
local notation "Kind" => kind arity cell shape assoc cut extra bound coverage
local notation "InputKan" => operation arity cell shape assoc cut extra (@thin) bound coverage

section Case

variable (i : shape.Node) (state : Case (complete arity cell shape cut extra) assoc bound cut i)

local notation "Aug" => augment Raw assoc bound cut i state
local notation "ProfileOf" => forget Raw assoc bound cut i state
local notation "ProfileKan" => parameterKan arity cell shape assoc cut extra bound i state

private theorem whole_reads : sourceProject arity cell Aug ProfileOf = (Now i).over :=
  augment_forget Raw assoc bound cut i state

abbrev chosenAt :=
  retagKan arity cell (whole_reads arity cell shape assoc cut extra bound i state).symm (InputKan i)

abbrev keepsAt :=
  (DependentSum.projectsFirst ((ProfileOf).thenMap (index arity cell (shape.sort i))) Aug).Preserves
    (chosenAt arity cell shape assoc cut extra (@thin) bound coverage i state) ProfileKan

private theorem keeps_kept (hit : shape.rank i < cut) (same : state = .kept hit) :
    keepsAt arity cell shape assoc cut extra (@thin) bound coverage i state := by
  subst state
  have sameKan : chosenAt arity cell shape assoc cut extra (@thin) bound coverage i (.kept hit) =
      parameterKan arity cell shape assoc cut extra bound i (.kept hit) := by
    change InputKan i = _
    unfold operation
    rw [dite_eq_left hit]
    rfl
  unfold keepsAt
  rw [sameKan]
  intro d box ok
  exact FamilyMap.identity_preserves (parameterKan arity cell shape assoc cut extra bound i (.kept hit)) box ok

end Case

/-- The chosen operation projects to the actual augmented parameter.
    At a retained vertex this is the identity. In the interior it is
    the projection of the scoped lower-path operation. -/
theorem keeps (i : shape.Node) :
    keepsAt arity cell shape assoc cut extra (@thin) bound coverage i (Kind i) := by
  by_cases hit : shape.rank i < cut
  · exact keeps_kept arity cell shape assoc cut extra (@thin) bound coverage i (Kind i) hit
      (kept arity cell shape assoc cut extra bound coverage i hit)
  · let interior := Nat.le_of_not_gt hit
    have exactChoice : chosenAt arity cell shape assoc cut extra (@thin) bound coverage i (Kind i) =
        chosen arity cell shape assoc cut extra bound i (Kind i) (@thin) interior :=
      eq_of_heq ((retagKan_heq arity cell (whole_reads arity cell shape assoc cut extra bound i (Kind i)).symm
        (InputKan i)).trans (operation_interior arity cell shape assoc cut extra (@thin) bound coverage i interior))
    rw [exactChoice]
    exact SignatureNativeReedyScopedLower.preserves_parameter Raw assoc bound cut (@thin) i interior (Kind i)
      (fun j later => SignatureNativeReedyBoundaryCompletion.interiorKan freeRelative
        (SignatureNativeReedyRoofBoundaryKan.start arity cell shape cut) extra j (bound j) later)
      extra (bound i) _ _

variable (smallArity : ∀ old : P.models.Obj, Small.{u} (arity.space old))
  (smallSlots : ∀ j, SmallAt.{u} (Σ k, shape.Edge j k)) (i : shape.Node)

local notation "Render" => atNode arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots i

private def identityChart {R : (category arity cell X Y).Obj} {E : Context.{u}}
    {profile : Map E (Profile arity cell R)}
    {old next : Kan Cofibrations.original (profile.thenMap (index arity cell R))}
    {seed : Map R.apex.total E} {reads : seed.thenMap profile = SignatureNativeRoofExteriorProfiles.request arity cell R}
    (render : SignatureNativeRelativeRoofRendering.Rendering arity cell R profile old seed reads)
    (same : next = old)
    (projects : (FamilyMap.identityFamily (profile.thenMap (index arity cell R))).Preserves old next) :
    Chart arity cell R (pathProject arity cell (Map.identityMap E) profile)
      (pathKan arity cell (Map.identityMap E) profile next projects) := by
  cases same
  exact SignatureNativeRelativeStationaryBoundary.chart arity cell profile render

section Identity

variable {R : (category arity cell X Y).Obj} {E : Context.{u}}
  {profile : Map E (Profile arity cell R)}
  {old next : Kan Cofibrations.original (profile.thenMap (index arity cell R))}
  {seed : Map R.apex.total E} {reads : seed.thenMap profile = SignatureNativeRoofExteriorProfiles.request arity cell R}
  (render : SignatureNativeRelativeRoofRendering.Rendering arity cell R profile old seed reads)
  (same : next = old)
  (projects : (FamilyMap.identityFamily (profile.thenMap (index arity cell R))).Preserves old next)
  (line : RelativeMapHomotopy ((rawOriginal arity cell seed).thenMap (Map.identityMap E)) (Map.identityMap E))
  (starts : (line.atEnd false).value = rawOriginal arity cell seed)
  (relative : Kan Cofibrations.original (Map.identityMap E))

local notation "BoundaryChart" => identityChart arity cell render same projects
local notation "OriginalRoof" => SignatureNativeRelativeRoofRendering.roofOf arity cell seed reads render

private theorem identity_common : SignatureNativeRelativeStationaryRoof.common arity cell (Map.identityMap E) profile
    next projects render BoundaryChart line starts relative = OriginalRoof := by
  cases same
  exact SignatureNativeRelativeStationaryBoundary.common_exact arity cell profile render line starts relative

private theorem identity_evaluation (side : Bool) :
    HEq (SignatureNativeRelativeStationaryRoof.evaluation arity cell (Map.identityMap E) profile
      next projects render BoundaryChart line starts relative side) ((category arity cell X Y).id OriginalRoof) := by
  cases same
  exact SignatureNativeRelativeStationaryBoundary.evaluation_exact arity cell profile render line starts relative side

end Identity

private theorem kept_parameter (hit : shape.rank i < cut) :
    parameterKan arity cell shape assoc cut extra bound i (.kept hit) = InputKan i := by
  unfold operation
  rw [dite_eq_left hit]
  rfl

section Chart

variable (state : Case (complete arity cell shape cut extra) assoc bound cut i)
  (projects : keepsAt arity cell shape assoc cut extra (@thin) bound coverage i state)

local notation "Aug" => augment Raw assoc bound cut i state
local notation "ProfileOf" => forget Raw assoc bound cut i state
local notation "ProfileKan" => parameterKan arity cell shape assoc cut extra bound i state

private abbrev renderAt :=
  retagRender arity cell (whole_reads arity cell shape assoc cut extra bound i state).symm Render

private def pathChart : Chart arity cell (shape.sort i) (pathProject arity cell Aug ProfileOf)
    (pathKan arity cell Aug ProfileOf ProfileKan projects) := by
  cases state with
  | kept hit =>
    exact identityChart arity cell Render
      (kept_parameter arity cell shape assoc cut extra (@thin) bound coverage i hit) projects
  | absent noneReach =>
    exact canonicalChart (R := shape.sort i)
      (old := chosenAt arity cell shape assoc cut extra (@thin) bound coverage i (.absent (@noneReach)))
      arity cell _ _ _ projects
      (carrier_small arity cell shape cut extra bound smallArity smallSlots i)
  | anchored cone =>
    exact canonicalChart (R := shape.sort i)
      (old := chosenAt arity cell shape assoc cut extra (@thin) bound coverage i (.anchored cone))
      arity cell _ _ _ projects
      (carrier_small arity cell shape cut extra bound smallArity smallSlots i)

variable
  (line : RelativeMapHomotopy
    ((rawOriginal arity cell (R := shape.sort i) (entry arity cell shape cut extra bound i).unit).thenMap
      (augment (complete arity cell shape cut extra) assoc bound cut i state))
    (augment (complete arity cell shape cut extra) assoc bound cut i state))
  (starts : (line.atEnd false).value =
    rawOriginal arity cell (R := shape.sort i) (entry arity cell shape cut extra bound i).unit)
  (relative : Kan Cofibrations.original (augment (complete arity cell shape cut extra) assoc bound cut i state))

private def vertexAt : Vertex arity cell (X := X) (Y := Y) where
  original := shape.sort i
  E := (Now i).total
  Q := space Raw assoc bound cut i state
  over := Aug
  profile := ProfileOf
  oldKan := chosenAt arity cell shape assoc cut extra (@thin) bound coverage i state
  profileKan := ProfileKan
  keeps := projects
  seed := (Now i).unit
  reads := (congrArg (Now i).unit.thenMap (whole_reads arity cell shape assoc cut extra bound i state)).trans (Now i).index
  render := renderAt arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots i state
  pathChart := pathChart arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots i state projects
  line := line
  starts := starts
  relativeKan := relative

local notation "AtVertex" => vertexAt arity cell shape assoc cut extra (@thin) bound coverage
  smallArity smallSlots i state projects line starts relative
local notation "Before" => SignatureNativeScopedReedyRoofRendering.roof arity cell shape assoc cut extra
  (@thin) bound coverage smallArity smallSlots i

private theorem commonAt_kept (hit : shape.rank i < cut) (same : state = .kept hit) :
    (AtVertex).common = Before := by
  subst state
  exact identity_common arity cell Render
    (kept_parameter arity cell shape assoc cut extra (@thin) bound coverage i hit) projects line starts relative

private theorem endsAt_kept (hit : shape.rank i < cut) (same : state = .kept hit) (side : Bool) :
    (AtVertex).ends side = Before := by
  subst state
  exact SignatureNativeRelativeStationaryBoundary.ends_exact arity cell (Now i).over Render line starts side

private theorem evaluationAt_kept (hit : shape.rank i < cut) (same : state = .kept hit) (side : Bool) :
    HEq ((AtVertex).evaluation side) ((category arity cell X Y).id Before) := by
  subst state
  exact identity_evaluation arity cell Render
    (kept_parameter arity cell shape assoc cut extra (@thin) bound coverage i hit) projects line starts relative side

end Chart

variable
  (line : RelativeMapHomotopy
    ((rawOriginal arity cell (R := shape.sort i) (entry arity cell shape cut extra bound i).unit).thenMap
      (SignatureNativeReedyRoofAugmentedProfile.augment arity cell shape assoc cut extra bound coverage i).value)
    (SignatureNativeReedyRoofAugmentedProfile.augment arity cell shape assoc cut extra bound coverage i).value)
  (starts : (line.atEnd false).value =
    rawOriginal arity cell (R := shape.sort i) (entry arity cell shape cut extra bound i).unit)

/-- The common roof uses the actual augmented parameter and the full
    relative name trajectory, with the physical chart of the retained roof
    on the fixed boundary. -/
def vertex : Vertex arity cell (X := X) (Y := Y) :=
  vertexAt arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots i (Kind i)
    (keeps arity cell shape assoc cut extra (@thin) bound coverage i) line starts
    (augment_relativeKan arity cell shape assoc cut extra bound coverage i)

local notation "V" => vertex arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots i line starts

theorem project_reads : sourceProject arity cell (V).over (V).profile = (Now i).over :=
  whole_reads arity cell shape assoc cut extra bound i (Kind i)

theorem oldKan_heq : HEq (V).oldKan (InputKan i) :=
  retagKan_heq arity cell (whole_reads arity cell shape assoc cut extra bound i (Kind i)).symm (InputKan i)

theorem lower : (V).ends false =
    SignatureNativeScopedReedyRoofRendering.roof arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots i :=
  (lower_roof arity cell (V).over (V).profile (V).render line starts).trans
    (retagRender_roof arity cell (whole_reads arity cell shape assoc cut extra bound i (Kind i)).symm Render)

theorem encode_reads : HEq (V).render.chart.encode.value (Render).chart.encode.value :=
  retagRender_encode arity cell (whole_reads arity cell shape assoc cut extra bound i (Kind i)).symm Render

theorem decode_reads : HEq (V).render.chart.decode.value (Render).chart.decode.value :=
  retagRender_decode arity cell (whole_reads arity cell shape assoc cut extra bound i (Kind i)).symm Render

private theorem id_heq {J : PrincipalMatching.SortCategory.{u+1,u+1}} {a b : J.Obj} (same : a = b) :
    HEq (J.id a) (J.id b) := by
  cases same
  rfl

theorem kept_common (hit : shape.rank i < cut) : (V).common = shape.sort i :=
  (commonAt_kept arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots i (Kind i)
    (keeps arity cell shape assoc cut extra (@thin) bound coverage i) line starts
    (augment_relativeKan arity cell shape assoc cut extra bound coverage i) hit
    (kept arity cell shape assoc cut extra bound coverage i hit)).trans
      (SignatureNativeScopedReedyRoofRendering.kept_roof arity cell shape assoc cut extra
        (@thin) bound coverage smallArity smallSlots i hit)

theorem kept_end (hit : shape.rank i < cut) (side : Bool) : (V).ends side = shape.sort i :=
  (endsAt_kept arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots i (Kind i)
    (keeps arity cell shape assoc cut extra (@thin) bound coverage i) line starts
    (augment_relativeKan arity cell shape assoc cut extra bound coverage i) hit
    (kept arity cell shape assoc cut extra bound coverage i hit) side).trans
      (SignatureNativeScopedReedyRoofRendering.kept_roof arity cell shape assoc cut extra
        (@thin) bound coverage smallArity smallSlots i hit)

theorem kept_evaluation (hit : shape.rank i < cut) (side : Bool) :
    HEq ((V).evaluation side) ((category arity cell X Y).id (shape.sort i)) :=
  (evaluationAt_kept arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots i (Kind i)
    (keeps arity cell shape assoc cut extra (@thin) bound coverage i) line starts
    (augment_relativeKan arity cell shape assoc cut extra bound coverage i) hit
    (kept arity cell shape assoc cut extra bound coverage i hit) side).trans
      (id_heq (SignatureNativeScopedReedyRoofRendering.kept_roof arity cell shape assoc cut extra
        (@thin) bound coverage smallArity smallSlots i hit))

end
end NatCubical.Glue.Sections.SignatureNativeScopedReedyStationaryVertex
