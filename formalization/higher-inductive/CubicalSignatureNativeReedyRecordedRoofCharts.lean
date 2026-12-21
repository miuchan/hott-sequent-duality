import CubicalSignatureNativeReedyRecordedRoofs
import CubicalSignatureNativeTorusRoofLexicalExterior

namespace NatCubical.Glue.Sections.SignatureNativeReedyRecordedRoofCharts

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeTorusRoofLexicalProfile (Roofs geometric lexical profile originalName leftCoordinate rightCoordinate left_component right_component)
open SignatureNativeCheckedTorusProfileRankSelection (Below)
open SignatureNativeRoofExteriorProfiles (profiles)
open SignatureNativeReedyRoofCompletion (completedShape roof)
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

private abbrev L := lexical site host converts (geometric site host converts X) (geometric site host converts Y)
private abbrev Pairs := profiles site.input Globular.{u} (geometric site host converts X) (geometric site host converts Y)
private abbrev projected := profile site host converts (geometric site host converts X) (geometric site host converts Y)
private abbrev originalAt (i : input.Node) := originalName site host converts X Y
  (roof site.input Globular.{u} input rank bounded smallArity smallSlots i)

variable (table : Below (L site host converts X Y)
  (completedShape site.input Globular.{u} input rank bounded smallArity smallSlots)
  (Pairs site host converts X Y) (projected site host converts X Y)
  (originalAt site host converts X Y input rank bounded smallArity smallSlots)
  (fun _ => False) (fun _ absent => False.elim absent) rank)

/-- Read the actual native recorded roofs using the original exterior
    charts of the completed Reedy diagram. -/
def selected := SignatureNativeReedyRecordedRoofs.data site host converts X Y input rank bounded smallArity smallSlots table
  (fun i => leftCoordinate site host converts X Y (roof site.input Globular.{u} input rank bounded smallArity smallSlots i))
  (fun i => rightCoordinate site host converts X Y (roof site.input Globular.{u} input rank bounded smallArity smallSlots i))
  (fun i => left_component site host converts X Y (roof site.input Globular.{u} input rank bounded smallArity smallSlots i))
  (fun i => right_component site host converts X Y (roof site.input Globular.{u} input rank bounded smallArity smallSlots i))

/-- The selected actual roof keeps its original marked left leg. -/
abbrev selectedRoof := SignatureNativeCheckedTorusRecordedRoofAssembly.roof
  (selected site host converts X Y input rank bounded smallArity smallSlots table)

/-- Both strict triangles of each original proper refinement. -/
abbrev selectedRefinement {i j : input.Node} (edge : input.Edge i j) := SignatureNativeCheckedTorusRecordedRoofAssembly.refine
  (selected site host converts X Y input rank bounded smallArity smallSlots table) edge

end
end NatCubical.Glue.Sections.SignatureNativeReedyRecordedRoofCharts
