import CubicalSignatureNativeTorusRelativeRecordedFlagData
import CubicalSignatureNativeTorusRelativeRecordedPreservation
import CubicalSignaturePreservingRoofFlagDiagrams
import CubicalSignatureNativeCheckedTorusPreservingCategory

namespace NatCubical.Glue.Sections.SignatureNativeTorusPreservingFlagComparison

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusRecordedArrows.Native (recorded RecordedMarked)
open SignatureNativeCheckedTorusSelectedName (ChecksJ)
open SignatureNativeTorusRoofLexicalProfile (Roofs geometric)
open SignatureSubdivisionBoundaryAnchor (Flag OnBoundary inverseShape)
open SignatureSubdivisionBoundaryCatalogue (shape assoc rank_bound coverage boundary_iff)
open SignatureNativeRelativeKanSmallness (Small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)
open SignatureNativeCheckedTorusRecordedPreserves (Preserves preserves_id preserves_comp)
open SignatureNativeTorusRelativeRecordedFlagImage (recordedData)

universe u
noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureNativeCheckedTorusRecordedArrows.models
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option quotPrecheck false

private abbrev D := @SignatureNativeCheckedTorusFifthStrict.Native.diagram K P scope site host (@converts)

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


local notation "Selected" => recordedData site host converts X Y precedes boundary input cut extra boundaryBound lengthBound
  boundaryLeft boundaryRight (@boundaryEdges) smallArity checks

private theorem left_preserves (i : Flag precedes) : Preserves site host converts ((Selected).obj i).left := by
  intro d box allowed
  exact SignatureNativeTorusRelativeRecordedPreservation.left_preserves site host converts X Y Shape
    (fun {_ _ _ _} first next last => Laws first next last) cut extra Left Right Edges smallArity Slots Bounded Coverage Checks i box allowed

private theorem right_preserves (i : Flag precedes) : Preserves site host converts ((Selected).obj i).right := by
  intro d box allowed
  exact SignatureNativeTorusRelativeRecordedPreservation.right_preserves site host converts X Y Shape
    (fun {_ _ _ _} first next last => Laws first next last) cut extra Left Right Edges smallArity Slots Bounded Coverage Checks i box allowed

private theorem edge_preserves {i j : Flag precedes} (e : (inverseShape precedes).Edge i j) :
    Preserves site host converts ((Selected).properMap e).value := by
  intro d box allowed
  exact SignatureNativeTorusRelativeRecordedPreservation.refinement_preserves site host converts X Y Shape
    (fun {_ _ _ _} first next last => Laws first next last) cut extra Left Right Edges smallArity Slots Bounded Coverage Checks e box allowed

/-- The relative selected upper is a strict diagram in the native
    chosen-Kan preserving roof category. -/
abbrev diagram := @SignaturePreservingRoofFlagDiagrams.lift V precedes (recorded site host converts)
  (@RecordedMarked K P scope site host (@converts)) (@Preserves K P scope site host (@converts))
  (@preserves_id K P scope site host (@converts)) (@preserves_comp K P scope site host (@converts))
  X Y Selected
  (left_preserves site host converts X Y precedes boundary input cut extra boundaryBound lengthBound
    boundaryLeft boundaryRight (@boundaryEdges) smallArity checks)
  (right_preserves site host converts X Y precedes boundary input cut extra boundaryBound lengthBound
    boundaryLeft boundaryRight (@boundaryEdges) smallArity checks)
  (fun {_ _} e => edge_preserves site host converts X Y precedes boundary input cut extra boundaryBound lengthBound
    boundaryLeft boundaryRight (@boundaryEdges) smallArity checks e)

/-- Forgetting the preservation proofs returns the original recorded flag diagram. -/
abbrev forget_reads :=
  @SignaturePreservingRoofFlagDiagrams.reads V precedes (recorded site host converts)
    (@RecordedMarked K P scope site host (@converts)) (@Preserves K P scope site host (@converts))
    (@preserves_id K P scope site host (@converts)) (@preserves_comp K P scope site host (@converts)) X Y Selected
    (left_preserves site host converts X Y precedes boundary input cut extra boundaryBound lengthBound
      boundaryLeft boundaryRight (@boundaryEdges) smallArity checks)
    (right_preserves site host converts X Y precedes boundary input cut extra boundaryBound lengthBound
      boundaryLeft boundaryRight (@boundaryEdges) smallArity checks)
    (fun {_ _} e => edge_preserves site host converts X Y precedes boundary input cut extra boundaryBound lengthBound
      boundaryLeft boundaryRight (@boundaryEdges) smallArity checks e)

end
end NatCubical.Glue.Sections.SignatureNativeTorusPreservingFlagComparison
