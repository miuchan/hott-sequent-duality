import CubicalSignatureNativeRelativeReedyRecordedSelection
import CubicalSignatureSubdivisionBoundaryCatalogue
import CubicalSignatureSubdivisionFlagSmallSlots
import CubicalSignatureInverseFlagRoofRetag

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
open SignatureNativeCheckedTorusLoops (display familyArrow)
open SignatureNativeCheckedTorusRecordedArrows.Native (recorded RecordedMarked)
open SignatureNativeCheckedTorusSelectedName (ChecksJ)
open SignatureNativeTorusRoofLexicalProfile (Roofs geometric)
open SignatureSubdivisionBoundaryAnchor (Flag OnBoundary inverseShape)
open SignatureSubdivisionBoundaryCatalogue (shape assoc rank_bound coverage boundary_iff)
open SignatureNativeRelativeKanSmallness (Small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)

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

private abbrev Recorded := SignatureNativeRelativeReedyRecordedSelection.data site host converts X Y Shape
  (fun {_ _ _ _} first next last => Laws first next last) cut extra Left Right Edges smallArity Slots
  Bounded Coverage Checks

local notation "SelectedShape" => SignatureNativeRelativeReedyProfileSelection.shape site host converts X Y Shape
  (fun {_ _ _ _} first next last => Laws first next last) cut extra Left Right Edges smallArity Slots Bounded Coverage

private def flagsOf
    {marked : ∀ {A B : RecordedModel (D site host converts)}, RecordedArrow (D site host converts) A B → Prop}
    (table : SignatureNativeCheckedTorusRecordedRoofAssembly.Data (D site host converts) (@marked) (SelectedShape)) :
    SignatureInverseFlagFunctors.Data precedes
      (Cocycle.category (D := models (D site host converts)) (@marked) (table.vertex (.inr false)) (table.vertex (.inr true))) where
  obj := SignatureNativeCheckedTorusRecordedRoofAssembly.roof table
  properMap := fun edge => SignatureNativeCheckedTorusRecordedRoofAssembly.refine table edge
  comp := fun first next => SignatureNativeCheckedTorusRecordedRoofAssembly.refine_comp table first next

local notation "Table" => Recorded site host converts X Y precedes boundary input cut extra boundaryBound lengthBound
  boundaryLeft boundaryRight (@boundaryEdges) smallArity checks

private def rawFlags : SignatureInverseFlagFunctors.Data precedes
    (Cocycle.category (D := models (D site host converts)) (@RecordedMarked K P scope site host (@converts))
      ((Table).vertex (.inr false)) ((Table).vertex (.inr true))) :=
  flagsOf site host converts X Y precedes boundary input cut extra boundaryBound lengthBound boundaryLeft boundaryRight
    (@boundaryEdges) smallArity (marked := @RecordedMarked K P scope site host (@converts)) Table

local notation "SelectedRoof" => SignatureNativeRelativeReedyRecordedSelection.roof site host converts X Y Shape
  (fun {_ _ _ _} first next last => Laws first next last) cut extra Left Right Edges smallArity Slots Bounded Coverage Checks
local notation "SelectedRefinement" => SignatureNativeRelativeReedyRecordedSelection.refinement site host converts X Y Shape
  (fun {_ _ _ _} first next last => Laws first next last) cut extra Left Right Edges smallArity Slots Bounded Coverage Checks

private def retagFlags {A B A' B' : RecordedModel (D site host converts)}
    (source : A = A') (target : B = B')
    (data : SignatureInverseFlagFunctors.Data precedes
      (Cocycle.category (D := recorded site host converts) (@RecordedMarked K P scope site host (@converts)) A B)) :
    SignatureInverseFlagFunctors.Data precedes
      (Cocycle.category (D := recorded site host converts) (@RecordedMarked K P scope site host (@converts)) A' B') :=
  SignatureInverseFlagRoofRetag.data (@RecordedMarked K P scope site host (@converts)) source target data

private theorem retagFlags_obj {A B A' B' : RecordedModel (D site host converts)}
    (source : A = A') (target : B = B')
    (data : SignatureInverseFlagFunctors.Data precedes
      (Cocycle.category (D := recorded site host converts) (@RecordedMarked K P scope site host (@converts)) A B))
    (i : Flag precedes) :
    HEq ((retagFlags site host converts precedes source target data).obj i) (data.obj i) := by
  cases source
  cases target
  rfl

private theorem retagFlags_proper {A B A' B' : RecordedModel (D site host converts)}
    (source : A = A') (target : B = B')
    (data : SignatureInverseFlagFunctors.Data precedes
      (Cocycle.category (D := recorded site host converts) (@RecordedMarked K P scope site host (@converts)) A B))
    {i j : Flag precedes} (edge : (inverseShape precedes).Edge i j) :
    HEq ((retagFlags site host converts precedes source target data).properMap edge) (data.properMap edge) := by
  cases source
  cases target
  rfl

private abbrev left_reads : (Table).vertex (.inr false) = X := rfl
private abbrev right_reads : (Table).vertex (.inr true) = Y := rfl

/-- Extend the actual selected recorded roofs by identities to the full inverse flag category. -/
def recordedData : SignatureInverseFlagFunctors.Data precedes
    (Cocycle.category (D := recorded site host converts) (@RecordedMarked K P scope site host (@converts)) X Y) :=
  @retagFlags K P scope site host (@converts) V precedes ((Table).vertex (.inr false)) ((Table).vertex (.inr true)) X Y
    (left_reads site host converts X Y precedes boundary input cut extra boundaryBound lengthBound boundaryLeft boundaryRight
      (@boundaryEdges) smallArity checks)
    (right_reads site host converts X Y precedes boundary input cut extra boundaryBound lengthBound boundaryLeft boundaryRight
      (@boundaryEdges) smallArity checks)
    (rawFlags site host converts X Y precedes boundary input cut extra boundaryBound lengthBound boundaryLeft boundaryRight
      (@boundaryEdges) smallArity checks)

local notation "RecordedData" => recordedData site host converts X Y precedes boundary input cut extra boundaryBound lengthBound
  boundaryLeft boundaryRight (@boundaryEdges) smallArity checks

abbrev recordedFunctor := SignatureInverseFlagFunctors.functor RecordedData


/-- The flag functor reads the entire original recorded roof on each vertex. -/
abbrev recordedData_obj (i : Flag precedes) :=
  @retagFlags_obj K P scope site host (@converts) V precedes ((Table).vertex (.inr false)) ((Table).vertex (.inr true)) X Y
    (left_reads site host converts X Y precedes boundary input cut extra boundaryBound lengthBound boundaryLeft boundaryRight
      (@boundaryEdges) smallArity checks)
    (right_reads site host converts X Y precedes boundary input cut extra boundaryBound lengthBound boundaryLeft boundaryRight
      (@boundaryEdges) smallArity checks)
    (rawFlags site host converts X Y precedes boundary input cut extra boundaryBound lengthBound boundaryLeft boundaryRight
      (@boundaryEdges) smallArity checks) i

/-- Proper flags use the exact recorded refinement, with both triangles. -/
abbrev recordedData_proper {i j : Flag precedes} (edge : (inverseShape precedes).Edge i j) :=
  @retagFlags_proper K P scope site host (@converts) V precedes ((Table).vertex (.inr false)) ((Table).vertex (.inr true)) X Y
    (left_reads site host converts X Y precedes boundary input cut extra boundaryBound lengthBound boundaryLeft boundaryRight
      (@boundaryEdges) smallArity checks)
    (right_reads site host converts X Y precedes boundary input cut extra boundaryBound lengthBound boundaryLeft boundaryRight
      (@boundaryEdges) smallArity checks)
    (rawFlags site host converts X Y precedes boundary input cut extra boundaryBound lengthBound boundaryLeft boundaryRight
      (@boundaryEdges) smallArity checks) i j edge

set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureNativeCheckedTorusRecordedArrows.models

private abbrev observedDisplay (A B : RecordedModel (D site host converts)) :=
  SignatureNativePrefixUniverseModels.Arrow (display site host converts A.old) (display site host converts B.old)

private def observeDisplay {A B : RecordedModel (D site host converts)} (f : RecordedArrow (D site host converts) A B) :
    observedDisplay site host converts A B :=
  familyArrow site host converts f.old

/-- The displayed map of a proper flag reads the literal recorded refinement after retagging. -/
abbrev recordedData_displayed_proper {i j : Flag precedes} (edge : (inverseShape precedes).Edge i j) :=
  @SignatureInverseFlagRoofRetag.observed_proper (models (D site host converts)) (@RecordedMarked K P scope site host (@converts))
    ((Table).vertex (.inr false)) ((Table).vertex (.inr true)) X Y
    (left_reads site host converts X Y precedes boundary input cut extra boundaryBound lengthBound boundaryLeft boundaryRight
      (@boundaryEdges) smallArity checks)
    (right_reads site host converts X Y precedes boundary input cut extra boundaryBound lengthBound boundaryLeft boundaryRight
      (@boundaryEdges) smallArity checks) V precedes
    (rawFlags site host converts X Y precedes boundary input cut extra boundaryBound lengthBound boundaryLeft boundaryRight
      (@boundaryEdges) smallArity checks)
    (observedDisplay site host converts) (fun {_ _} f => observeDisplay site host converts f) i j edge

end
end NatCubical.Glue.Sections.SignatureNativeTorusRelativeRecordedFlagImage
