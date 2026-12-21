import CubicalSignatureNativeTorusRelativeStationaryUpperEdges
import CubicalSignatureNativeTorusRelativeFlagComparison
import CubicalSignatureInverseFlagImage
import CubicalSignatureNativeTorusRelativeRecordedFlagData

namespace NatCubical.Glue.Sections.SignatureNativeTorusRelativeRecordedFlagImage

open SignatureIdentityCompiler (Context)
open PrincipalMatching (SortCategory)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow models)
open SignatureNativeCheckedTorusRecordedArrows.Native (recorded RecordedMarked)
open SignatureNativeCheckedTorusSelectedName (ChecksJ)
open SignatureNativeTorusRoofLexicalProfile (Roofs geometric)
open SignatureSubdivisionBoundaryAnchor (Flag OnBoundary inverseShape)
open SignatureSubdivisionBoundaryCatalogue (shape assoc rank_bound coverage boundary_iff)
open SignatureNativeRelativeStationaryFlagHomotopy (endpointData endpointFunctor)
open SignatureNativeTorusReedyUpperRoofView (edge_display edge_eq)
open SignatureNativeTorusRelativeFlagComparison (comparison input_homotopy)
open SignatureNativeRelativeKanSmallness (Small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)
open GuardedHomotopyZigzags (SimplicialZigzag)

universe u v w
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
  {V : Type (u+1)} (precedes : V → V → Prop) (boundary : V → Bool)
  (input : Functor (SignatureSubdivisionBoundaryAnchor.category precedes)
    (Roofs site (geometric site host converts X) (geometric site host converts Y)))
  (cut extra : Nat) (boundaryBound : ∀ i : Flag precedes, OnBoundary boundary i → i.vertices.length < cut)
  (lengthBound : ∀ i : Flag precedes, i.vertices.length < extra)

local notation "Shape" => shape site.input Globular precedes boundary input cut boundaryBound
local notation "Laws" => assoc site.input Globular precedes boundary input cut boundaryBound
local notation "Bounded" => rank_bound site.input Globular precedes boundary input cut boundaryBound extra lengthBound
local notation "Slots" => SignatureSubdivisionFlagSmallSlots.outgoing precedes
local notation "Coverage" => fun i interior =>
  coverage site.input Globular precedes boundary input cut boundaryBound extra i (Bounded i) interior

variable (boundaryLeft : ∀ j : Flag precedes, OnBoundary boundary j →
    (input.obj j).left.display.value.Preserves (input.obj j).apex.family.kan (geometric site host converts X).family.kan)
  (boundaryRight : ∀ j : Flag precedes, OnBoundary boundary j →
    (input.obj j).right.display.value.Preserves (input.obj j).apex.family.kan (geometric site host converts Y).family.kan)
  (boundaryEdges : ∀ {j k : Flag precedes} (edge : (inverseShape precedes).Edge j k), OnBoundary boundary j →
    (input.map ((inverseShape precedes).arrow edge)).value.display.value.Preserves
      (input.obj j).apex.family.kan (input.obj k).apex.family.kan)
  (smallArity : ∀ old : P.models.Obj, Small.{u} (site.input.space old))
  (checks : ∀ i : Flag precedes, OnBoundary boundary i → ChecksJ site host converts (input.obj i).apex)

private theorem isBoundary (i : Flag precedes) (here : (Shape).rank i < cut) : OnBoundary boundary i :=
  (boundary_iff site.input Globular.{u} precedes boundary input cut boundaryBound i).mp here

local notation "Kept" => isBoundary site host converts X Y precedes boundary input cut boundaryBound
local notation "Left" => fun i here => boundaryLeft i (Kept i here)
local notation "Right" => fun i here => boundaryRight i (Kept i here)
local notation "Edges" => fun {i _} edge here => boundaryEdges edge (Kept i here)
local notation "Checks" => fun i here => checks i (Kept i here)

local notation "RecordedData" => recordedData site host converts X Y precedes boundary input cut extra boundaryBound lengthBound
  boundaryLeft boundaryRight (@boundaryEdges) smallArity checks
local notation "Render" => SignatureNativeCheckedTorusRecordedRoofView.geometric site host converts X Y
local notation "Comparison" => comparison site host converts X Y precedes boundary input cut extra boundaryBound lengthBound
  boundaryLeft boundaryRight (@boundaryEdges) smallArity checks
local notation "Upper" => endpointData site.input Globular precedes boundary input cut boundaryBound Comparison true
local notation "Image" => (SignatureInverseFlagFunctors.functor RecordedData).comp Render

local notation "TopVertex" => SignatureNativeTorusRelativeStationaryUpperView.vertexAt site host converts X Y Shape
  (fun {_ _ _ _} first next last => Laws first next last) cut extra Left Right Edges smallArity Slots Bounded Coverage Checks
local notation "TopEdge" => SignatureNativeTorusRelativeStationaryUpperEdges.actualEdge site host converts X Y Shape
  (fun {_ _ _ _} first next last => Laws first next last) cut extra Left Right Edges smallArity Slots Bounded Coverage Checks

local notation "ShownRoof" => SignatureNativeTorusRelativeStationaryUpperView.shown site host converts X Y Shape
  (fun {_ _ _ _} first next last => Laws first next last) cut extra Left Right Edges smallArity Slots Bounded Coverage Checks
local notation "ShownRefinement" => SignatureNativeTorusRelativeStationaryUpperEdges.shownRefinement site host converts X Y Shape
  (fun {_ _ _ _} first next last => Laws first next last) cut extra Left Right Edges smallArity Slots Bounded Coverage Checks

set_option maxHeartbeats 2200000 in
private theorem shown_object (i : Flag precedes) : (Render).obj ((RecordedData).obj i) = ShownRoof i :=
  congrArg (Render).obj (eq_of_heq (recordedData_obj site host converts X Y precedes boundary input cut extra
    boundaryBound lengthBound boundaryLeft boundaryRight (@boundaryEdges) smallArity checks i))

set_option maxHeartbeats 2400000 in
private theorem shown_map_display {i j : Flag precedes} (edge : (inverseShape precedes).Edge i j) :
    HEq ((Render).map ((RecordedData).properMap edge)).value.display (ShownRefinement edge).value.display :=
  recordedData_displayed_proper site host converts X Y precedes boundary input cut extra boundaryBound lengthBound
    boundaryLeft boundaryRight (@boundaryEdges) smallArity checks edge

set_option maxHeartbeats 2400000 in
private theorem objects_read (i : Flag precedes) : (Upper).obj i = (Render).obj ((RecordedData).obj i) :=
  let lifted : (Upper).obj i = (TopVertex i).ends true := rfl
  lifted.trans
    ((SignatureNativeTorusRelativeStationaryUpperView.upper site host converts X Y Shape
      (fun {_ _ _ _} first next last => Laws first next last) cut extra Left Right Edges smallArity Slots Bounded Coverage Checks i).trans
      (shown_object site host converts X Y precedes boundary input cut extra boundaryBound lengthBound
        boundaryLeft boundaryRight (@boundaryEdges) smallArity checks i).symm)

set_option maxHeartbeats 4000000 in
private theorem proper_read {i j : Flag precedes} (edge : (inverseShape precedes).Edge i j) :
    HEq ((Upper).properMap edge) ((Render).map ((RecordedData).properMap edge)) := by
  have originalDisplay : HEq ((Upper).properMap edge).value.display ((TopEdge edge).endpoints true).value.display := HEq.rfl
  have upperDisplay : HEq ((TopEdge edge).endpoints true).value.display (ShownRefinement edge).value.display :=
    edge_display
      (SignatureNativeTorusRelativeStationaryUpperView.upper site host converts X Y Shape
        (fun {_ _ _ _} first next last => Laws first next last) cut extra Left Right Edges smallArity Slots Bounded Coverage Checks i)
      (SignatureNativeTorusRelativeStationaryUpperView.upper site host converts X Y Shape
        (fun {_ _ _ _} first next last => Laws first next last) cut extra Left Right Edges smallArity Slots Bounded Coverage Checks j)
      (SignatureNativeTorusRelativeStationaryUpperEdges.upper_refinement site host converts X Y Shape
        (fun {_ _ _ _} first next last => Laws first next last) cut extra Left Right Edges smallArity Slots Bounded Coverage Checks edge)
  exact edge_eq
    (objects_read site host converts X Y precedes boundary input cut extra boundaryBound lengthBound
      boundaryLeft boundaryRight (@boundaryEdges) smallArity checks i)
    (objects_read site host converts X Y precedes boundary input cut extra boundaryBound lengthBound
      boundaryLeft boundaryRight (@boundaryEdges) smallArity checks j)
    (originalDisplay.trans (upperDisplay.trans (shown_map_display site host converts X Y precedes boundary input cut extra
      boundaryBound lengthBound boundaryLeft boundaryRight (@boundaryEdges) smallArity checks edge).symm))

/-- The whole upper flag functor is the geometric rendering of the recorded flag functor. -/
theorem upper_eq : SignatureInverseFlagFunctors.functor Upper = Image :=
  SignatureInverseFlagFunctors.image_eq Render RecordedData Upper
    (objects_read site host converts X Y precedes boundary input cut extra boundaryBound lengthBound
      boundaryLeft boundaryRight (@boundaryEdges) smallArity checks)
    (fun {_ _} edge => proper_read site host converts X Y precedes boundary input cut extra boundaryBound lengthBound
      boundaryLeft boundaryRight (@boundaryEdges) smallArity checks edge)

/-- The input flag diagram has a full simplicial zigzag to the actual recorded image. -/
theorem input_to_recorded : SimplicialZigzag input Image :=
  (upper_eq site host converts X Y precedes boundary input cut extra boundaryBound lengthBound
    boundaryLeft boundaryRight (@boundaryEdges) smallArity checks) ▸
      input_homotopy site host converts X Y precedes boundary input cut extra boundaryBound lengthBound
        boundaryLeft boundaryRight (@boundaryEdges) smallArity checks

end
end NatCubical.Glue.Sections.SignatureNativeTorusRelativeRecordedFlagImage
