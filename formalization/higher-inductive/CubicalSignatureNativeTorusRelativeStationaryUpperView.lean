import CubicalSignatureNativeTorusRelativeUpperName
import CubicalSignatureNativeRelativeStationaryUpperRetag
import CubicalSignatureNativeRelativeReedyStationaryVertex
import CubicalSignatureNativeTorusRelativeArityLines
import CubicalSignatureNativeRelativeReedyRecordedSelection
import CubicalSignatureNativeCheckedTorusRecordedRoofView

namespace NatCubical.Glue.Sections.SignatureNativeTorusRelativeStationaryUpperView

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
open SignatureNativeRelativeStationaryUpperRetag (onOriginal onOriginal_value roof_retag)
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
local notation "Norm" => normalized site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
  smallArity smallSlots bound coverage checks
local notation "RawMotion" => SignatureNativeTorusRelativeReedyMotionReadback.line site host converts X Y input assoc cut extra
  boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage checks
local notation "AugMotion" => SignatureNativeTorusRelativeAugmentedMotion.line site host converts X Y input assoc cut extra
  boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage checks
local notation "DataRoof" => SignatureNativeRelativeReedyRecordedSelection.roof site host converts X Y input assoc cut extra
  boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage checks

private abbrev recordedView := SignatureNativeCheckedTorusRecordedRoofView.geometric site host converts X Y

abbrev shown (i : input.Node) := (recordedView site host converts X Y).obj (DataRoof i)

private abbrev parameterLine (i : input.Node) :=
  SignatureNativeTorusRelativeArityLines.line site host converts X Y input assoc cut extra
    boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage checks i

private abbrev parameterStarts (i : input.Node) :=
  SignatureNativeTorusRelativeArityLines.starts site host converts X Y input assoc cut extra
    boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage checks i

abbrev vertexAt (i : input.Node) : Vertex site.input Globular.{u}
    (X := geometric site host converts X) (Y := geometric site host converts Y) :=
  vertex site.input Globular.{u} input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots
    bound coverage i
    (parameterLine site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
      smallArity smallSlots bound coverage checks i)
    (parameterStarts site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
      smallArity smallSlots bound coverage checks i)

local notation "Node" => vertexAt site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
  smallArity smallSlots bound coverage checks
local notation "Shown" => shown site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
  smallArity smallSlots bound coverage checks
local notation "OriginalDisplay" i => SignatureNativeRelativeProfileMotionReadback.geometric site (Display i)

attribute [local semireducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram

private abbrev selectedName (i : input.Node) :
    SignatureNativeCheckedTorusAnchorNameReadback.Name site host converts (OriginalDisplay i).apex :=
  (DataRoof i).apex.geometry.map

local notation "SelectedName" => selectedName site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
  smallArity smallSlots bound coverage checks

private theorem upper_raw (i : input.Node) : ((Node i).endName true).value =
    SignatureNativeTorusRelativeUpperName.readRaw site host converts (Display i) (SelectedName i) :=
  (SignatureNativeTorusRelativeArityLines.endpoints site host converts X Y input assoc cut extra
    boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage checks i true).trans
    ((congrArg swap.thenMap
      (SignatureNativeTorusRelativeAugmentedMotion.endpoints site host converts X Y input assoc cut extra
        boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage checks i true)).trans
      (congrArg swap.thenMap (SignatureNativeRelativeProfileMotionReadback.endpoint site host converts (Display i)
        ((Norm).rows.row i (bound i)).line ((Norm).fixesProfile i (bound i)) true)))

private theorem shown_left (i : input.Node) :
    HEq (Shown i).left.display (OriginalDisplay i).left.display :=
  @nativeLeg_family K P scope site host (@converts) (OriginalDisplay i).apex X (OriginalDisplay i).left

private theorem shown_right (i : input.Node) :
    HEq (Shown i).right.display (OriginalDisplay i).right.display :=
  @nativeLeg_family K P scope site host (@converts) (OriginalDisplay i).apex Y (OriginalDisplay i).right

/-- The upper stationary roof is exactly the rendering of the actual
    relative recorded selection, with both displayed legs retained. -/
theorem upper (i : input.Node) : (Node i).ends true = Shown i := by
  let tag := (augment_forget Raw assoc bound cut i (Kind i)).symm
  let endName := (Node i).endName true
  let oldName := onOriginal site.input Globular.{u} tag endName
  have rawRead : oldName.value = SignatureNativeTorusRelativeUpperName.readRaw site host converts (Display i) (SelectedName i) :=
    (onOriginal_value site.input Globular.{u} tag endName).trans
      (upper_raw site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
        smallArity smallSlots bound coverage checks i)
  exact (roof_retag site.input Globular.{u} tag (Display i) endName).trans
    (SignatureNativeTorusRelativeUpperName.endpoint_roof site host converts (Display i) (SelectedName i) oldName rawRead
      (Shown i) rfl
      (shown_left site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
        smallArity smallSlots bound coverage checks i).symm
      (shown_right site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
        smallArity smallSlots bound coverage checks i).symm)

end
end NatCubical.Glue.Sections.SignatureNativeTorusRelativeStationaryUpperView
