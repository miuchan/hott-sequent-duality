import CubicalSignatureNativeTorusRelativeStationaryUpperPreserves
import CubicalSignatureNativeCheckedTorusRecordedPreserves

namespace NatCubical.Glue.Sections.SignatureNativeTorusRelativeRecordedPreservation

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusSelectedName (ChecksJ)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase)
open SignatureNativeTorusRoofLexicalProfile (Roofs geometric)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase)
open SignatureNativeCheckedTorusRecordedPreserves (Preserves)
open SignatureNativeRoofExteriorProfiles (category)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownOutgoingMatchingKan (Assoc)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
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

local notation "RecordedRoof" => SignatureNativeRelativeReedyRecordedSelection.roof site host converts X Y input assoc cut extra
  boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage checks
local notation "RecordedRefinement" => SignatureNativeRelativeReedyRecordedSelection.refinement site host converts X Y input assoc cut extra
  boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage checks

private theorem from_rendered {A B : RecordedModel (D site host converts)}
    (f : RecordedArrow (D site host converts) A B)
    (keeps : (((@global K P scope site host (@converts)).map f).display.value).Preserves
      ((@global K P scope site host (@converts)).obj A).family.kan ((@global K P scope site host (@converts)).obj B).family.kan) :
    Preserves site host converts f := by
  intro d box ok
  exact keeps box ok

/-- The actual recorded upper left leg preserves the chosen Kan operation. -/
theorem left_preserves (i : input.Node) : Preserves site host converts (RecordedRoof i).left :=
  from_rendered site host converts (RecordedRoof i).left
    (fun {_} box allowed => SignatureNativeTorusRelativeStationaryUpperPreserves.left_preserves
      site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots
        bound coverage checks i box allowed)

/-- The actual recorded upper right leg preserves the chosen Kan operation. -/
theorem right_preserves (i : input.Node) : Preserves site host converts (RecordedRoof i).right :=
  from_rendered site host converts (RecordedRoof i).right
    (fun {_} box allowed => SignatureNativeTorusRelativeStationaryUpperPreserves.right_preserves
      site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots
        bound coverage checks i box allowed)

/-- Every actual recorded refinement of the upper relative diagram preserves chosen Kan. -/
theorem refinement_preserves {i j : input.Node} (edge : input.Edge i j) :
    Preserves site host converts (RecordedRefinement edge).value :=
  from_rendered site host converts (RecordedRefinement edge).value
    (fun {_} box allowed => SignatureNativeTorusRelativeStationaryUpperPreserves.refinement_preserves
      site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots
        bound coverage checks edge box allowed)

end
end NatCubical.Glue.Sections.SignatureNativeTorusRelativeRecordedPreservation
