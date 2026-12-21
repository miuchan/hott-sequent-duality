import CubicalSignatureNativeTorusScopedReedyArityLines
import CubicalSignatureNativeTorusScopedReedyRecordedSelection
import CubicalSignatureNativeTorusRelativeUpperName
import CubicalSignatureNativeRelativeStationaryUpperRetag
import CubicalSignatureNativeCheckedTorusRecordedRoofView

namespace NatCubical.Glue.Sections.SignatureNativeTorusScopedReedyUpperView

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusSelectedName (ChecksJ)
open SignatureNativeCheckedTorusRoofRetag (nativeLeg_family)
open SignatureNativeTorusRoofLexicalProfile (Roofs geometric)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase)
open SignatureNativeTorusScopedReedyProfileSelection (normalized)
open SignatureNativeTorusScopedReedyArityLines (lines promoted_ends)
open SignatureNativeTorusScopedReedyRecordedSelection (checkedData)
open SignatureNativeScopedReedyRoofRendering (atNode)
open SignatureNativeScopedReedyStationaryDiagram (node)
open SignatureNativeScopedReedyStationaryVertex (project_reads)
open SignatureNativeRelativeStationaryUpperRetag (onOriginal onOriginal_value roof_retag)
open SignatureNativeTorusMotionCharts (swap)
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
set_option quotPrecheck false
set_option maxHeartbeats 1800000

private abbrev D := @diagram K P scope site host (@converts)

variable (X Y : RecordedModel (D site host converts))
  (input : BrownDiagramMatching.Shape (Roofs site (geometric site host converts X) (geometric site host converts Y)))
  (assoc : Assoc input) (cut extra : Nat)
  (thin : ∀ {i j : input.Node}, Subsingleton (input.Edge i j))
  (bound : ∀ i, input.rank i < cut+extra)
  (coverage : ∀ i, cut ≤ input.rank i → BoundaryCase site.input Globular.{u} input assoc cut extra i (bound i))
  (smallArity : ∀ old : P.models.Obj, Small.{u} (site.input.space old))
  (smallSlots : ∀ j, SmallAt.{u} (Σ k, input.Edge j k))
  (checks : ∀ i, input.rank i < cut → ChecksJ site host converts (input.sort i).apex)

local notation "Keeps" => SignatureNativeTorusScopedReedyFillingCompatibility.agrees site host converts X Y input assoc cut extra
  (@thin) bound coverage smallArity smallSlots checks
local notation "Seeds" => SignatureNativeTorusScopedReedyExteriorSeed.seed site host converts X Y input assoc cut extra
  (@thin) bound coverage smallArity smallSlots checks
local notation "Norm" => normalized site host converts X Y input assoc cut extra (@thin)
  bound coverage smallArity smallSlots checks (fun edge => Keeps edge) Seeds
local notation "Render" => atNode site.input Globular input assoc cut extra (@thin) bound coverage smallArity smallSlots
local notation "Lines" => lines site host converts X Y input assoc cut extra (@thin)
  bound coverage smallArity smallSlots checks (fun edge => Keeps edge) Seeds
local notation "Data" => checkedData site host converts X Y input assoc cut extra (@thin)
  bound coverage smallArity smallSlots checks
local notation "Motion" => node site.input Globular input assoc cut extra (@thin)
  bound coverage smallArity smallSlots Lines
local notation "Original" i => SignatureNativeRelativeProfileMotionReadback.geometric site (Render i)

abbrev shown (i : input.Node) :=
  (SignatureNativeCheckedTorusRecordedRoofView.geometric site host converts X Y).obj
    (SignatureNativeCheckedTorusRecordedRoofAssembly.roof Data i)

local notation "Shown" => shown site host converts X Y input assoc cut extra (@thin)
  bound coverage smallArity smallSlots checks

attribute [local semireducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram

private abbrev selectedName (i : input.Node) :
    SignatureNativeCheckedTorusAnchorNameReadback.Name site host converts (Original i).apex :=
  (SignatureNativeCheckedTorusRecordedRoofAssembly.roof Data i).apex.geometry.map

local notation "Selected" => selectedName site host converts X Y input assoc cut extra (@thin)
  bound coverage smallArity smallSlots checks

private theorem upper_name (i : input.Node) :
    ((Motion i).endName true).value =
      SignatureNativeTorusRelativeUpperName.readRaw site host converts (Render i) (Selected i) :=
  congrArg swap.thenMap
    ((promoted_ends site host converts X Y input assoc cut extra (@thin) bound coverage smallArity smallSlots
      checks (fun edge => Keeps edge) Seeds i true).trans
      (SignatureNativeRelativeProfileMotionReadback.endpoint site host converts (Render i)
        ((Norm).rows.row i (bound i)).line ((Norm).fixesProfile i (bound i)) true))

private theorem left_reads (i : input.Node) :
    HEq (Shown i).left.display (Original i).left.display :=
  @nativeLeg_family K P scope site host (@converts) (Original i).apex X (Original i).left

private theorem right_reads (i : input.Node) :
    HEq (Shown i).right.display (Original i).right.display :=
  @nativeLeg_family K P scope site host (@converts) (Original i).apex Y (Original i).right

/-- The upper name of the actual scoped path reifies to the recorded
    roof from the checked rank table, with both exterior legs exact. -/
theorem upper (i : input.Node) : (Motion i).ends true = Shown i := by
  let tag := (project_reads site.input Globular.{u} input assoc cut extra (@thin) bound coverage
    smallArity smallSlots i ((Lines).line i) ((Lines).starts i))
  let name := (Motion i).endName true
  let original := onOriginal site.input Globular.{u} tag.symm name
  have chosen : original.value =
      SignatureNativeTorusRelativeUpperName.readRaw site host converts (Render i) (Selected i) :=
    (onOriginal_value site.input Globular.{u} tag.symm name).trans
      (upper_name site host converts X Y input assoc cut extra (@thin) bound coverage smallArity smallSlots checks i)
  exact (roof_retag site.input Globular.{u} tag.symm (Render i) name).trans
    (SignatureNativeTorusRelativeUpperName.endpoint_roof site host converts (Render i) (Selected i) original chosen
      (Shown i) rfl
      (left_reads site host converts X Y input assoc cut extra (@thin) bound coverage smallArity smallSlots checks i).symm
      (right_reads site host converts X Y input assoc cut extra (@thin) bound coverage smallArity smallSlots checks i).symm)

end
end NatCubical.Glue.Sections.SignatureNativeTorusScopedReedyUpperView
