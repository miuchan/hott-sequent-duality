import CubicalSignatureNativeTorusScopedRelativeFlagComparison
import CubicalSignatureNativeTorusScopedReedyRecordedSelection
import CubicalSignatureNativeRoofDiagramLifting
import CubicalSignatureNativeCheckedTorusFifthFull
import CubicalSignatureNativeCheckedTorusRecordedRoofView

namespace NatCubical.Glue.Sections.SignatureNativeTorusScopedRelativeRecordedLifting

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

include checks in
private theorem actual {i j : Flag precedes} (edge : (inverseShape precedes).Edge i j) :
    SignatureNativeTorusScopedRelativeFlagComparison.FillingAt site host converts X Y precedes boundary input cut extra
      boundaryBound lengthBound smallArity edge :=
  SignatureNativeTorusScopedReedyFillingCompatibility.agrees site host converts X Y I A cut extra
    (@thin _ precedes) Bound Cover smallArity Slots Checked edge

private abbrev scopedLines := SignatureNativeTorusScopedRelativeFlagComparison.lines site host converts X Y precedes boundary input
  cut extra boundaryBound lengthBound smallArity checks
  (fun edge => actual site host converts X Y precedes boundary input cut extra boundaryBound lengthBound smallArity checks edge)

local notation "Lines" => scopedLines site host converts X Y precedes boundary input cut extra boundaryBound lengthBound smallArity checks
local notation "Upper" => checkedUpper site host converts X Y precedes boundary input cut extra boundaryBound lengthBound smallArity checks
local notation "UpperDiagram" => SignatureInverseFlagFunctors.functor Upper
local notation "Held" => (OnBoundary (precedes := precedes) boundary)
local notation "Base" => (SignatureSubdivisionBoundaryAnchor.category precedes)

private theorem kept_vertex (i : Flag precedes) (fixed : Held i) : (Upper).obj i = input.obj i :=
  SignatureNativeScopedReedyStationaryDiagram.kept_end site.input Globular.{u} I A cut extra
    (@thin _ precedes) Bound Cover smallArity Slots Lines i
    ((boundary_iff site.input Globular.{u} precedes boundary input cut boundaryBound i).mpr fixed) true

private theorem kept_edge {i j : Flag precedes} (e : (inverseShape precedes).Edge i j) (fixed : Held i) :
    HEq ((Upper).properMap e) (input.map ((inverseShape precedes).arrow e)) :=
  SignatureNativeScopedReedyStationaryDiagram.kept_end_arrow site.input Globular.{u} I A cut extra
    (@thin _ precedes) Bound Cover smallArity Slots Lines e
    ((boundary_iff site.input Globular.{u} precedes boundary input cut boundaryBound i).mpr fixed) true

/-- The geometric upper diagram fixes the entire prescribed boundary,
    including actual proper refinements and repeated flags. -/
theorem geometric_boundary_reads : (includeFixed (J := Base) Held).comp UpperDiagram =
    (includeFixed (J := Base) Held).comp input :=
  flag_boundary_reads precedes Held input Upper
    (kept_vertex site host converts X Y precedes boundary input cut extra boundaryBound lengthBound smallArity checks)
    (fun {_ _} e fixed _ => kept_edge site host converts X Y precedes boundary input cut extra
      boundaryBound lengthBound smallArity checks e fixed)

private abbrev attached := attachment site.input Globular.{u}
private abbrev recordedRoofs := Cocycle.category (D := recorded site host converts) (@RecordedMarked K P scope site host (@converts)) X Y
private abbrev render := geometric site host converts X Y

local notation "RecordedRoofs" => recordedRoofs site host converts X Y
local notation "Render" => render site host converts X Y

abbrev roofLift : StrictLift Render :=
  @roofStrictLift (recorded site host converts) (SignatureNativeSmallAttachmentModels.category (attached site))
    (global site host converts) (recordedLift site host converts) (@RecordedMarked K P scope site host (@converts))
    (@Marked K P site.input (attached site))
    (fun {old new} f proof => (@mark_agrees K P scope site host (@converts) old new f).mpr proof) X Y

private abbrev selectedTable := checkedData site host converts X Y I A cut extra (@thin _ precedes) Bound Cover
  smallArity Slots Checked

abbrev selectedRoof (i : Flag precedes) : (RecordedRoofs).Obj :=
  SignatureNativeCheckedTorusRecordedRoofAssembly.roof
    (selectedTable site host converts X Y precedes boundary input cut extra boundaryBound lengthBound smallArity checks) i

end
end NatCubical.Glue.Sections.SignatureNativeTorusScopedRelativeRecordedLifting
