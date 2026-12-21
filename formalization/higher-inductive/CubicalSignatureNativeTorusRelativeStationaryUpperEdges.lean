import CubicalSignatureNativeTorusRelativeStationaryUpperView
import CubicalSignatureNativeTorusRelativeStationaryLines
import CubicalSignatureNativeRelativeStationaryUpperRetag
import CubicalSignatureNativeRelativeReedyStationaryVertex
import CubicalSignatureNativeTorusRelativeAugmentedMotion
import CubicalSignatureNativeRelativeReedyRecordedSelection
import CubicalSignatureNativeCheckedTorusRecordedRoofView
import CubicalSignatureNativeTorusReedyUpperRoofView

namespace NatCubical.Glue.Sections.SignatureNativeTorusRelativeStationaryUpperEdges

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
open SignatureNativeTorusMotionCharts (swap)
open SignatureNativeReedyRoofBoundaryKan (complete)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase entry)
open SignatureNativeRelativeReedyRoofDiagram (rendering rawMove)
open SignatureNativeRelativeReedyProfileSelection (normalized)
open SignatureNativeRelativeStationaryMaps (Vertex Edge)
open SignatureNativeRelativeReedyStationaryVertex (vertex)
open SignatureNativeReedyAugmentedProfile (augment_forget)
open SignatureNativeReedyRoofAugmentedProfile (kind)
open SignatureNativeRelativeStationaryUpperRetag (map_display_original endpoint_display)
open SignatureNativeRelativeReedyStationaryCharts (retagRender_roof)
open SignatureNativeRelativeStationaryRoof (lower_roof)
open SignatureNativeTorusRelativeStationaryUpperView (vertexAt shown upper)
open SignatureNativeTorusReedyUpperRoofView (edge_eq)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open SignatureNativeSmallAttachmentRoofConnector (Marks)
open SignatureNativeCheckedTorusRoofRetag (nativeLeg_family)
open SignatureNativeCheckedTorusShapeKanBridge (recovered_family)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownOutgoingMatchingKan (Assoc)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option quotPrecheck false

private abbrev D := @diagram K P scope site host (@converts)

variable (X Y : RecordedModel (D site host converts))
  (input : BrownDiagramMatching.Shape (Roofs site (geometric site host converts X) (geometric site host converts Y)))
  (assoc : Assoc input) (cut extra : Nat)
  (boundaryLeft : ∀ j, input.rank j < cut →
    (input.sort j).left.display.value.Preserves (input.sort j).apex.family.kan (geometric site host converts X).family.kan)
  (boundaryRight : ∀ j, input.rank j < cut →
    (input.sort j).right.display.value.Preserves (input.sort j).apex.family.kan (geometric site host converts Y).family.kan)
  (boundaryEdges : ∀ {j k : input.Node} (edge : input.Edge j k), input.rank j < cut →
    (input.arrow edge).value.display.value.Preserves (input.sort j).apex.family.kan (input.sort k).apex.family.kan)
  (smallArity : ∀ old : P.models.Obj, Small.{u} (site.input.space old))
  (smallSlots : ∀ j, SmallAt.{u} (Σ k, input.Edge j k))
  (bound : ∀ i, input.rank i < cut+extra)
  (coverage : ∀ i, cut ≤ input.rank i → BoundaryCase site.input Globular.{u} input assoc cut extra i (bound i))
  (checks : ∀ i, input.rank i < cut → ChecksJ site host converts (input.sort i).apex)

local notation "Raw" => complete site.input Globular input cut extra
local notation "Display" => rendering site.input Globular input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
  smallArity smallSlots bound coverage
local notation "Kind" => kind site.input Globular input assoc cut extra bound coverage
local notation "Node" => vertexAt site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
  smallArity smallSlots bound coverage checks
local notation "Shown" => shown site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
  smallArity smallSlots bound coverage checks
local notation "CompletedRoof" => SignatureNativeRelativeReedyRoofDiagram.roof site.input Globular input assoc cut extra
  boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage
local notation "CompletedMap" => SignatureNativeRelativeReedyRoofDiagram.map site.input Globular input assoc cut extra
  boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage

abbrev shownRefinement {i j : input.Node} (edge : input.Edge i j) :=
  (SignatureNativeCheckedTorusRecordedRoofView.geometric site host converts X Y).map
    (SignatureNativeRelativeReedyRecordedSelection.refinement site host converts X Y input assoc cut extra
      boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage checks edge)

local notation "ShownRefinement" => shownRefinement site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
  smallArity smallSlots bound coverage checks

theorem shown_display {i j : input.Node} (edge : input.Edge i j) :
    HEq (ShownRefinement edge).value.display (CompletedMap edge).value.display :=
  @recovered_family K P scope site host (@converts) (CompletedRoof i).apex (CompletedRoof j).apex (CompletedMap edge).value

private theorem lower (i : input.Node) : (Node i).ends false = CompletedRoof i :=
  let n := Node i
  (lower_roof site.input Globular.{u} n.over n.profile n.render n.line n.starts).trans
    (retagRender_roof site.input Globular.{u} (augment_forget Raw assoc bound cut i (Kind i)).symm (Display i))

/-- The actual stationary refinement read from the normalized relative lines. -/
abbrev actualEdge {i j : input.Node} (e : input.Edge i j) : Edge (Node i) (Node j) :=
  SignatureNativeRelativeReedyStationaryDiagram.reedyEdge site.input Globular.{u} input assoc cut extra bound coverage
    boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots
    (SignatureNativeTorusRelativeStationaryLines.lines site host converts X Y input assoc cut extra boundaryLeft boundaryRight
      (@boundaryEdges) smallArity smallSlots bound coverage checks) e

local notation "ActualEdge" => actualEdge site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
  smallArity smallSlots bound coverage checks

/-- The selected stationary upper refinement renders the actual recorded refinement. -/
theorem upper_refinement {i j : input.Node} (e : input.Edge i j) :
    HEq ((ActualEdge e).endpoints true) (ShownRefinement e) := by
  let step := ActualEdge e
  let src := (augment_forget Raw assoc bound cut i (Kind i)).symm
  let dst := (augment_forget Raw assoc bound cut j (Kind j)).symm
  have dataDisplay : HEq (step.endpoints true).value.display (CompletedMap e).value.display :=
    (endpoint_display site.input Globular.{u} step true).trans
      (map_display_original site.input Globular.{u} src (Display i) dst (Display j)
        (input.arrow e) (rawMove site.input Globular.{u} input cut extra bound e) step.original step.raw rfl rfl)
  exact edge_eq
    (upper site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
      smallArity smallSlots bound coverage checks i)
    (upper site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
      smallArity smallSlots bound coverage checks j)
    (dataDisplay.trans (shown_display site host converts X Y input assoc cut extra boundaryLeft boundaryRight
      (@boundaryEdges) smallArity smallSlots bound coverage checks e).symm)

/-- The lower stationary refinement is the original relative completion refinement. -/
theorem lower_refinement {i j : input.Node} (e : input.Edge i j) :
    HEq ((ActualEdge e).endpoints false) (CompletedMap e) := by
  let step := ActualEdge e
  let src := (augment_forget Raw assoc bound cut i (Kind i)).symm
  let dst := (augment_forget Raw assoc bound cut j (Kind j)).symm
  have dataDisplay : HEq (step.endpoints false).value.display (CompletedMap e).value.display :=
    (endpoint_display site.input Globular.{u} step false).trans
      (map_display_original site.input Globular.{u} src (Display i) dst (Display j)
        (input.arrow e) (rawMove site.input Globular.{u} input cut extra bound e) step.original step.raw rfl rfl)
  exact edge_eq
    (lower site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
      smallArity smallSlots bound coverage checks i)
    (lower site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
      smallArity smallSlots bound coverage checks j) dataDisplay

end
end NatCubical.Glue.Sections.SignatureNativeTorusRelativeStationaryUpperEdges
