import CubicalSignatureNativeTorusRelativeFlagComparison

namespace NatCubical.Glue.Sections.SignatureNativeTorusRelativeUpperFlagBoundary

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

local notation "Comparison" => comparison site host converts X Y precedes boundary input cut extra boundaryBound lengthBound
  boundaryLeft boundaryRight (@boundaryEdges) smallArity checks
local notation "Upper" => endpointData site.input Globular precedes boundary input cut boundaryBound Comparison true
local notation "UpperFunctor" => SignatureInverseFlagFunctors.functor Upper

local notation "Lines" => SignatureNativeTorusRelativeStationaryLines.lines site host converts X Y Shape
  (fun {_ _ _ _} first next last => Laws first next last) cut extra Left Right Edges smallArity Slots Bounded Coverage Checks

/-- The actual upper flag diagram retains each original boundary roof. -/
theorem kept_vertex (i : Flag precedes) (kept : OnBoundary boundary i) : (UpperFunctor).obj i = input.obj i :=
  SignatureNativeRelativeReedyStationaryDiagram.kept_end site.input Globular.{u} Shape
    (fun {_ _ _ _} first next last => Laws first next last) cut extra Bounded Coverage Left Right Edges smallArity Slots Lines
    i ((boundary_iff site.input Globular.{u} precedes boundary input cut boundaryBound i).mpr kept) true

/-- A proper refinement between retained flags remains the complete original refinement. -/
theorem kept_proper {i j : Flag precedes} (edge : (inverseShape precedes).Edge i j) (kept : OnBoundary boundary i) :
    HEq ((UpperFunctor).map ((inverseShape precedes).arrow edge)) (input.map ((inverseShape precedes).arrow edge)) :=
  (heq_of_eq (SignatureInverseFlagFunctors.map_proper Upper edge)).trans
    (SignatureNativeRelativeReedyStationaryDiagram.kept_end_arrow site.input Globular.{u} Shape
      (fun {_ _ _ _} first next last => Laws first next last) cut extra Bounded Coverage Left Right Edges smallArity Slots Lines
      edge ((boundary_iff site.input Globular.{u} precedes boundary input cut boundaryBound i).mpr kept) true)

end
end NatCubical.Glue.Sections.SignatureNativeTorusRelativeUpperFlagBoundary
