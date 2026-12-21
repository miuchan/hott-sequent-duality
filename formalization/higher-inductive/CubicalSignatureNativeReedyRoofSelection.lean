import CubicalSignatureNativeReedyRecordedRoofCharts
import CubicalSignatureNativeReedyProfileSelection

namespace NatCubical.Glue.Sections.SignatureNativeReedyRoofSelection

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeTorusRoofLexicalProfile (Roofs geometric)
open SignatureNativeReedyProfileSelection (normalized)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open SignatureNativeTorusRecordedModels (Globular)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDiagramMatching (Shape)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable (X Y : RecordedModel (@diagram K P scope site host (@converts)))
  (input : Shape (Roofs site (geometric site host converts X) (geometric site host converts Y)))
  (rank : Nat) (bounded : ∀ i, input.rank i < rank)
  (smallArity : ∀ old : P.models.Obj, Small.{u} (site.input.space old))
  (smallSlots : ∀ i, SmallAt.{u} (Σ j, input.Edge i j))

/-- Select the full diagram of actual native recorded roofs for any
    bounded input shape with small original arities and matching slots. -/
def selected := SignatureNativeReedyRecordedRoofCharts.selected site host converts X Y input rank bounded smallArity smallSlots
  (normalized site host converts X Y input rank bounded smallArity smallSlots)

/-- The selected actual roof keeps its original marked left leg. -/
abbrev selectedRoof := SignatureNativeCheckedTorusRecordedRoofAssembly.roof
  (selected site host converts X Y input rank bounded smallArity smallSlots)

/-- Both strict triangles of each original proper refinement. -/
abbrev selectedRefinement {i j : input.Node} (edge : input.Edge i j) := SignatureNativeCheckedTorusRecordedRoofAssembly.refine
  (selected site host converts X Y input rank bounded smallArity smallSlots) edge

end
end NatCubical.Glue.Sections.SignatureNativeReedyRoofSelection
