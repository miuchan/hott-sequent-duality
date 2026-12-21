import CubicalSignatureNativeRelativeReedyStationaryCharts
import CubicalSignatureNativeRelativeStationaryMaps

namespace NatCubical.Glue.Sections.SignatureNativeRelativeReedyStationaryVertex

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles (category Profile)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase entry operation)
open SignatureNativeReedyRoofAugmentedProfile (Q kind toProfile augment augment_relativeKan kept_space kept_map kept kanAt)
open SignatureNativeReedyAugmentedProfile (Case space forget)
open SignatureNativeReedyRoofBoundaryKan (complete)
open SignatureNativeRelativeReedyStationaryCharts (wholeProject chosenAt chosenAt_heq seed_read renderAt renderAt_roof
  retagRender_encode retagRender_decode keepsAt keepsAugmented pathChartAt)
open SignatureNativeRelativeStationaryMaps (Vertex)
open SignatureNativeRelativeStationaryRoof (sourceProject lower_roof)
open SignatureNativeRelativeRoofRenaming (rawOriginal)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownOutgoingMatchingKan (Assoc)

universe u

noncomputable section
set_option maxHeartbeats 850000
set_option quotPrecheck false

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
  (i : shape.Node)

local notation "Kind" => kind arity cell shape assoc cut extra bound coverage i
local notation "Entry" => entry arity cell shape cut extra bound i
local notation "Aug" => (augment arity cell shape assoc cut extra bound coverage i).value
local notation "ProfileOf" => toProfile arity cell shape assoc cut extra bound coverage i
local notation "Keep" => keepsAugmented arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) bound coverage i
local notation "RawName" => rawOriginal arity cell (R := shape.sort i) (Entry).unit
local notation "Render" => renderAt arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
  smallArity smallSlots bound coverage i Kind

section AtCase

variable
  (state : Case (complete arity cell shape cut extra) assoc bound cut i)
  (relative : Kan Cofibrations.original
    (SignatureNativeReedyAugmentedProfile.augment (complete arity cell shape cut extra) assoc bound cut i state))
  (keeps : keepsAt arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) bound i state)
  (line : RelativeMapHomotopy
    ((rawOriginal arity cell (R := shape.sort i) (entry arity cell shape cut extra bound i).unit).thenMap
      (SignatureNativeReedyAugmentedProfile.augment (complete arity cell shape cut extra) assoc bound cut i state))
    (SignatureNativeReedyAugmentedProfile.augment (complete arity cell shape cut extra) assoc bound cut i state))
  (starts : (line.atEnd false).value =
    rawOriginal arity cell (R := shape.sort i) (entry arity cell shape cut extra bound i).unit)

local notation "Raw" => complete arity cell shape cut extra

private def vertexAt : Vertex arity cell (X := X) (Y := Y) where
  original := shape.sort i
  E := (Entry).total
  Q := space Raw assoc bound cut i state
  over := SignatureNativeReedyAugmentedProfile.augment Raw assoc bound cut i state
  profile := forget Raw assoc bound cut i state
  oldKan := chosenAt arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) bound i state
  profileKan := kanAt arity cell shape assoc cut extra bound boundaryLeft boundaryRight (@boundaryEdges) i state
  keeps := keeps
  seed := (Entry).unit
  reads := seed_read arity cell shape assoc cut extra bound i state
  render := renderAt arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
    smallArity smallSlots bound coverage i state
  pathChart := pathChartAt arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
    smallArity smallSlots bound coverage i state keeps
  line := line
  starts := starts
  relativeKan := relative

local notation "AtVertex" => vertexAt arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
  smallArity smallSlots bound coverage i state relative keeps line starts
local notation "Before" => SignatureNativeRelativeReedyRoofRendering.roof arity cell shape assoc cut extra boundaryLeft
  boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i
local notation "Original" => SignatureNativeRelativeReedyRoofRendering.atNode arity cell shape assoc cut extra boundaryLeft
  boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i

private theorem commonAt_kept (hit : shape.rank i < cut) (same : state = .kept hit) :
    (AtVertex).common = Before := by
  subst state
  exact SignatureNativeRelativeStationaryBoundary.common_exact arity cell (Entry).over Original line starts relative

private theorem evaluationAt_kept (hit : shape.rank i < cut) (same : state = .kept hit) (side : Bool) :
    HEq ((AtVertex).evaluation side) ((category arity cell X Y).id Before) := by
  subst state
  exact SignatureNativeRelativeStationaryBoundary.evaluation_exact arity cell (Entry).over Original line starts relative side

end AtCase

variable
  (line : RelativeMapHomotopy
    ((rawOriginal arity cell (R := shape.sort i) (entry arity cell shape cut extra bound i).unit).thenMap
      (augment arity cell shape assoc cut extra bound coverage i).value)
    (augment arity cell shape assoc cut extra bound coverage i).value)
  (starts : (line.atEnd false).value =
    rawOriginal arity cell (R := shape.sort i) (entry arity cell shape cut extra bound i).unit)

/-- The actual completed carrier and augmented parameter give a
    stationary roof vertex, using its original name and complete line. -/
def vertex : Vertex arity cell (X := X) (Y := Y) :=
  vertexAt arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound
    coverage i Kind (augment_relativeKan arity cell shape assoc cut extra bound coverage i) Keep line starts

local notation "Vtx" => vertex arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
  smallArity smallSlots bound coverage i line starts

theorem project_reads :
    sourceProject arity cell (Vtx).over (Vtx).profile = (Entry).over :=
  SignatureNativeReedyAugmentedProfile.augment_forget (SignatureNativeReedyRoofBoundaryKan.complete arity cell shape cut extra)
    assoc bound cut i Kind

theorem oldKan_heq : HEq (Vtx).oldKan (operation arity cell shape cut extra boundaryLeft boundaryRight (@boundaryEdges) bound i) :=
  chosenAt_heq arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) bound i Kind

/-- The lower end is the exact completed rendering before any
    reselection of the name. -/
theorem lower :
    (Vtx).ends false = SignatureNativeRelativeReedyRoofRendering.roof arity cell shape assoc cut extra boundaryLeft
      boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i :=
  (lower_roof arity cell Aug ProfileOf Render line starts).trans
    (renderAt_roof arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
      smallArity smallSlots bound coverage i Kind)

local notation "Rendered" => SignatureNativeRelativeReedyRoofRendering.atNode arity cell shape assoc cut extra
  boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i

/-- Reading the coordinate change leaves the original rendering's
    entire chart map intact. -/
theorem encode_reads :
    HEq (Vtx).render.chart.encode.value (Rendered).chart.encode.value :=
  retagRender_encode arity cell
    (project_reads arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
      smallArity smallSlots bound coverage i line starts).symm Rendered

theorem decode_reads :
    HEq (Vtx).render.chart.decode.value (Rendered).chart.decode.value :=
  retagRender_decode arity cell
    (project_reads arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
      smallArity smallSlots bound coverage i line starts).symm Rendered

private theorem ends_of_identity {S E Q : Context.{u}} (over : Map E Q) (seed : Map S E)
    (size : Q = E) (identity : HEq over (Map.identityMap E))
    (line : RelativeMapHomotopy (seed.thenMap over) over) (side : Bool) :
    (line.atEnd side).value = seed := by
  cases size
  cases eq_of_heq identity
  exact Map.equal_of_apply_eq fun point =>
    (congrArg (fun cube => E.restrict cube (BoundSides.CubeSub.close side)) (line.lineAt point)).trans
      (restrict_weaken_close E (seed.apply point) side)

/-- At a kept node every relative line has the original name as
    both endpoints, since its parameter retains the whole carrier. -/
theorem kept_name (hit : shape.rank i < cut) (side : Bool) : ((Vtx).endName side).value = RawName :=
  ends_of_identity Aug RawName (kept_space arity cell shape assoc cut extra bound coverage i hit)
    (kept_map arity cell shape assoc cut extra bound coverage i hit) line side

theorem kept_end (hit : shape.rank i < cut) (side : Bool) : (Vtx).ends side = shape.sort i := by
  have names : (Vtx).endName side = (Vtx).endName false :=
    SignatureNativeRelativeRoofRenaming.Name.ext arity cell _ _ ((kept_name arity cell shape assoc cut extra boundaryLeft
      boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i line starts hit side).trans starts.symm)
  exact (congrArg (SignatureNativeRelativeRoofRenaming.roof arity cell (Vtx).render) names).trans
    ((lower arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i line starts).trans
      (SignatureNativeRelativeReedyRoofRendering.kept_roof arity cell shape assoc cut extra boundaryLeft boundaryRight
        (@boundaryEdges) smallArity smallSlots bound coverage i hit))

/-- A kept node has its original roof as the literal common roof. -/
theorem kept_common (hit : shape.rank i < cut) : (Vtx).common = shape.sort i :=
  (commonAt_kept arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound
    coverage i Kind (augment_relativeKan arity cell shape assoc cut extra bound coverage i) Keep line starts hit
    (kept arity cell shape assoc cut extra bound coverage i hit)).trans
    (SignatureNativeRelativeReedyRoofRendering.kept_roof arity cell shape assoc cut extra boundaryLeft boundaryRight
      (@boundaryEdges) smallArity smallSlots bound coverage i hit)

private theorem id_heq {C : PrincipalMatching.SortCategory.{u+1,u+1}} {A B : C.Obj} (same : A = B) :
    HEq (C.id A) (C.id B) := by
  cases same
  rfl

/-- Under the original roof identifications both comparisons at a
    retained vertex are the literal identity refinement. -/
theorem kept_evaluation (hit : shape.rank i < cut) (side : Bool) :
    HEq ((Vtx).evaluation side) ((category arity cell X Y).id (shape.sort i)) :=
  (evaluationAt_kept arity cell shape assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound
    coverage i Kind (augment_relativeKan arity cell shape assoc cut extra bound coverage i) Keep line starts hit
    (kept arity cell shape assoc cut extra bound coverage i hit) side).trans
    (id_heq (SignatureNativeRelativeReedyRoofRendering.kept_roof arity cell shape assoc cut extra boundaryLeft
      boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i hit))

end
end NatCubical.Glue.Sections.SignatureNativeRelativeReedyStationaryVertex
