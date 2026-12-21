import CubicalSignatureNativeTorusRelativeRecordedFlagImage
import CubicalSignatureNativeTorusRelativeUpperFlagBoundary

namespace NatCubical.Glue.Sections.SignatureNativeTorusRelativeRecordedFlagBoundary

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
open SignatureNativeTorusRelativeFlagComparison (comparison input_homotopy)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeTorusRelativeRecordedFlagImage (recordedData upper_eq)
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

private theorem map_read {C D : SortCategory.{v,w}} {F G : Functor C D} (same : F = G)
    {A B : C.Obj} (f : C.Hom A B) : HEq (F.map f) (G.map f) := by
  cases same
  rfl

/-- The recorded image agrees literally with an original retained flag roof. -/
theorem kept_vertex (i : Flag precedes) (kept : OnBoundary boundary i) : (Image).obj i = input.obj i :=
  (congrArg (fun F : Functor (SignatureSubdivisionBoundaryAnchor.category precedes)
    (Roofs site (geometric site host converts X) (geometric site host converts Y)) => F.obj i)
    (upper_eq site host converts X Y precedes boundary input cut extra boundaryBound lengthBound
      boundaryLeft boundaryRight (@boundaryEdges) smallArity checks).symm).trans
    (SignatureNativeTorusRelativeUpperFlagBoundary.kept_vertex site host converts X Y precedes boundary input cut extra
      boundaryBound lengthBound boundaryLeft boundaryRight (@boundaryEdges) smallArity checks i kept)

/-- A proper refinement of retained flag roofs is also recovered in the recorded image. -/
theorem kept_proper {i j : Flag precedes} (edge : (inverseShape precedes).Edge i j) (kept : OnBoundary boundary i) :
    HEq ((Image).map ((inverseShape precedes).arrow edge)) (input.map ((inverseShape precedes).arrow edge)) :=
  (map_read (upper_eq site host converts X Y precedes boundary input cut extra boundaryBound lengthBound
      boundaryLeft boundaryRight (@boundaryEdges) smallArity checks).symm ((inverseShape precedes).arrow edge)).trans
    (SignatureNativeTorusRelativeUpperFlagBoundary.kept_proper site host converts X Y precedes boundary input cut extra
      boundaryBound lengthBound boundaryLeft boundaryRight (@boundaryEdges) smallArity checks edge kept)

end
end NatCubical.Glue.Sections.SignatureNativeTorusRelativeRecordedFlagBoundary
