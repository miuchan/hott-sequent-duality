import CubicalSignatureNativeTorusRelativeArityLines
import CubicalSignatureNativeRelativeReedyStationaryDiagram

namespace NatCubical.Glue.Sections.SignatureNativeTorusRelativeStationaryLines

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
set_option maxHeartbeats 1200000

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

/-- The actual promoted names form the exact arity-first stationary
    line diagram over every original relative refinement. -/
def lines : SignatureNativeRelativeReedyStationaryDiagram.Lines site.input Globular.{u} input assoc cut extra bound coverage where
  line := SignatureNativeTorusRelativeArityLines.line site host converts X Y input assoc cut extra
    boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage checks
  starts := SignatureNativeTorusRelativeArityLines.starts site host converts X Y input assoc cut extra
    boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage checks
  natural := fun {_ _} edge {_} point => SignatureNativeTorusRelativeArityLines.natural site host converts X Y input assoc cut extra
    boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage checks edge point

/-- The exact arity-first lines determine the whole relative stationary
    Reedy comparison diagram, with its original unquotiented refinements. -/
def diagram := SignatureNativeRelativeReedyStationaryDiagram.diagram site.input Globular.{u} input assoc cut extra bound coverage
  boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots
  (lines site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
    smallArity smallSlots bound coverage checks)

end
end NatCubical.Glue.Sections.SignatureNativeTorusRelativeStationaryLines
