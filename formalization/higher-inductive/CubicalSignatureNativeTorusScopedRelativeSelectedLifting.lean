import CubicalSignatureNativeTorusScopedRelativeRecordedLifting
import CubicalSignatureNativeTorusScopedReedyUpperView

namespace NatCubical.Glue.Sections.SignatureNativeTorusScopedRelativeSelectedLifting

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusSelectedName (ChecksJ)
open SignatureNativeTorusRoofLexicalProfile (Roofs geometric)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase)
open SignatureNativeTorusScopedReedyProfileSelection (FillingCompatible)
open SignatureNativeRelativeReedyStationaryDiagram (Lines)
open SignatureSubdivisionBoundaryAnchor (Flag OnBoundary inverseShape)
open SignatureSubdivisionBoundaryCatalogue (shape assoc rank_bound coverage boundary_iff)
open SignatureNativeRelativeKanSmallness (Small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open OperationalHypercovers (Cocycle)
open SignatureNativeCheckedTorusRecordedArrows.Native (recorded RecordedMarked)
open SignatureNativeCheckedTorusRecordedGlobal (global mark_agrees)
open SignatureNativeCheckedTorusFifthFull (recordedLift)
open SignatureNativeSmallAttachmentModels (category Marked)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeCheckedTorusRecordedRoofView (geometric)
open SignatureNativeRoofDiagramLifting (roofStrictLift fixedCategory includeFixed liftFixed liftFixed_reads liftFixed_boundary flag_boundary_reads)
open SignatureLocalizedRoofRefinements (StrictLift)
open SignatureNativeTorusScopedRelativeFlagComparison (checkedUpper checked_homotopy)
open SignatureNativeTorusScopedReedyRecordedSelection (checkedData)
open SignatureNativeTorusScopedReedyUpperView (upper)
open SignatureNativeTorusScopedRelativeRecordedLifting (roofLift selectedRoof)
open GuardedHomotopyZigzags (SimplicialZigzag)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option quotPrecheck false

private abbrev D := @diagram K P scope site host (@converts)

variable (X Y : RecordedModel (D site host converts))
  {V : Type (u+1)} (precedes : V → V → Prop) (boundary : V → Bool)
  (input : Functor (SignatureSubdivisionBoundaryAnchor.category precedes)
    (Roofs site (geometric site host converts X) (geometric site host converts Y)))
  (cut extra : Nat)
  (boundaryBound : ∀ i : Flag precedes, OnBoundary boundary i → i.vertices.length < cut)
  (lengthBound : ∀ i : Flag precedes, i.vertices.length < extra)
  (smallArity : ∀ old : P.models.Obj, Small.{u} (site.input.space old))

private abbrev index := shape site.input Globular.{u} precedes boundary input cut boundaryBound
private abbrev laws : BrownOutgoingMatchingKan.Assoc (index site host converts X Y precedes boundary input cut boundaryBound) :=
  assoc site.input Globular.{u} precedes boundary input cut boundaryBound
private abbrev bounded := rank_bound site.input Globular.{u} precedes boundary input cut boundaryBound extra lengthBound

local notation "I" => index site host converts X Y precedes boundary input cut boundaryBound
local notation "A" => laws site host converts X Y precedes boundary input cut boundaryBound
local notation "Bound" => bounded site host converts X Y precedes boundary input cut extra boundaryBound lengthBound

private theorem thin {i j : Flag precedes} : Subsingleton ((inverseShape precedes).Edge i j) := by
  change Subsingleton (ULift (PLift (j.vertices.Sublist i.vertices ∧ j.vertices.length < i.vertices.length)))
  exact ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ => rfl⟩

private def casesAt (i : (I).Node) (interior : cut ≤ (I).rank i) :
    BoundaryCase site.input Globular.{u} I A cut extra i (Bound i) :=
  coverage site.input Globular.{u} precedes boundary input cut boundaryBound extra i (Bound i) interior

local notation "Cover" => casesAt site host converts X Y precedes boundary input cut extra boundaryBound lengthBound
local notation "Slots" => SignatureSubdivisionFlagSmallSlots.outgoing precedes


variable (checks : ∀ i : Flag precedes, OnBoundary boundary i → ChecksJ site host converts (input.obj i).apex)

include checks in
private theorem held (i : Flag precedes) (hit : (I).rank i < cut) : ChecksJ site host converts (input.obj i).apex :=
  checks i ((boundary_iff site.input Globular.{u} precedes boundary input cut boundaryBound i).mp hit)

local notation "Checked" => held site host converts X Y precedes boundary input cut boundaryBound checks

local notation "Upper" => checkedUpper site host converts X Y precedes boundary input cut extra boundaryBound lengthBound smallArity checks
local notation "UpperDiagram" => SignatureInverseFlagFunctors.functor Upper
local notation "Held" => (OnBoundary (precedes := precedes) boundary)
local notation "Base" => (SignatureSubdivisionBoundaryAnchor.category precedes)

private abbrev recordedRoofs := Cocycle.category (D := recorded site host converts) (@RecordedMarked K P scope site host (@converts)) X Y
private abbrev render := geometric site host converts X Y

local notation "RecordedRoofs" => recordedRoofs site host converts X Y
local notation "Render" => render site host converts X Y

private abbrev fixedFlag (i : Flag precedes) := OnBoundary boundary i
private abbrev boundaryCategory := @fixedCategory (SignatureSubdivisionBoundaryAnchor.category precedes) (fixedFlag precedes boundary)
private abbrev boundaryInclusion := @includeFixed (SignatureSubdivisionBoundaryAnchor.category precedes) (fixedFlag precedes boundary)
private abbrev upperDiagram := SignatureInverseFlagFunctors.functor
  (checkedUpper site host converts X Y precedes boundary input cut extra boundaryBound lengthBound smallArity checks)

variable (original : Functor (boundaryCategory precedes boundary) (recordedRoofs site host converts X Y))
  (recorded_reads : (boundaryInclusion precedes boundary).comp
      (upperDiagram site host converts X Y precedes boundary input cut extra boundaryBound lengthBound smallArity checks) =
    original.comp (render site host converts X Y))

local notation "Labels" => selectedRoof site host converts X Y precedes boundary input cut extra
  boundaryBound lengthBound smallArity checks

private theorem interior_reads (i : Flag precedes) : (Render).obj
    (Labels i) =
    (Upper).obj i :=
  (upper site host converts X Y I A cut extra (@thin _ precedes) Bound Cover smallArity Slots Checked i).symm

local notation "ReadsInterior" => (fun i _ => interior_reads site host converts X Y precedes boundary input cut extra
  boundaryBound lengthBound smallArity checks i)


/-- The selected lift uses the literal native boundary and the checked
    scope labels away from it. -/
abbrev lift := @liftFixed (SignatureSubdivisionBoundaryAnchor.category precedes) (fixedFlag precedes boundary)
  (recordedRoofs site host converts X Y) (Roofs site (geometric site host converts X) (geometric site host converts Y))
  (render site host converts X Y) (roofLift site host converts X Y)
  (upperDiagram site host converts X Y precedes boundary input cut extra boundaryBound lengthBound smallArity checks)
  original recorded_reads Labels ReadsInterior

/-- The selected lift renders exactly to its scoped upper diagram. -/
abbrev lift_reads := @liftFixed_reads (SignatureSubdivisionBoundaryAnchor.category precedes) (fixedFlag precedes boundary)
  (recordedRoofs site host converts X Y) (Roofs site (geometric site host converts X) (geometric site host converts Y))
  (render site host converts X Y) (roofLift site host converts X Y)
  (upperDiagram site host converts X Y precedes boundary input cut extra boundaryBound lengthBound smallArity checks)
  original recorded_reads Labels ReadsInterior

/-- The lifted diagram restricts identically to the prescribed original
    native diagram on the retained flags. -/
abbrev boundary_reads := @liftFixed_boundary (SignatureSubdivisionBoundaryAnchor.category precedes) (fixedFlag precedes boundary)
  (recordedRoofs site host converts X Y) (Roofs site (geometric site host converts X) (geometric site host converts Y))
  (render site host converts X Y) (roofLift site host converts X Y)
  (upperDiagram site host converts X Y precedes boundary input cut extra boundaryBound lengthBound smallArity checks)
  original recorded_reads Labels ReadsInterior

private theorem retagComparison {J C : PrincipalMatching.SortCategory} {input first next : Functor J C}
    (same : first = next) (paths : SimplicialZigzag input first) : SimplicialZigzag input next := by
  cases same
  exact paths

/-- The geometric input reaches the exact rendering of the strict
    native lift by the verified scoped simplicial zigzag. -/
abbrev homotopy := retagComparison
  (lift_reads site host converts X Y precedes boundary input cut extra boundaryBound lengthBound smallArity checks original recorded_reads).symm
  (checked_homotopy site host converts X Y precedes boundary input cut extra boundaryBound lengthBound smallArity checks)

end
end NatCubical.Glue.Sections.SignatureNativeTorusScopedRelativeSelectedLifting
