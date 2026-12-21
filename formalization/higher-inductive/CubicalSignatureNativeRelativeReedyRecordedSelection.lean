import CubicalSignatureNativeRelativeReedyProfileSelection
import CubicalSignatureNativeGeometricProfiledRoofs

namespace NatCubical.Glue.Sections.SignatureNativeRelativeReedyRecordedSelection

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
open SignatureNativeRelativeReedyProfileSelection (shape normalized boundary_selected)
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
set_option maxHeartbeats 1500000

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

local notation "S" => shape site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
  smallArity smallSlots bound coverage

/-- Read the actual relative Reedy selection as a diagram of recorded
    roofs with both prescribed exterior legs. -/
def data := SignatureNativeGeometricProfiledRoofs.data site host converts X Y S (fun i => input.rank i < cut)
  (cut+extra) bound
  (boundary_selected site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
    smallArity smallSlots bound coverage checks)
  (normalized site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
    smallArity smallSlots bound coverage checks)

abbrev roof := SignatureNativeCheckedTorusRecordedRoofAssembly.roof
  (data site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
    smallArity smallSlots bound coverage checks)

abbrev refinement {i j : input.Node} (edge : input.Edge i j) := SignatureNativeCheckedTorusRecordedRoofAssembly.refine
  (data site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
    smallArity smallSlots bound coverage checks) edge

end
end NatCubical.Glue.Sections.SignatureNativeRelativeReedyRecordedSelection
