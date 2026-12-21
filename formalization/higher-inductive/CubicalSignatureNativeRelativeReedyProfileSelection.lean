import CubicalSignatureNativeRelativeReedyRoofMatching
import CubicalSignatureNativeTorusRoofLexicalExteriorSeed
import CubicalSignatureNativeCheckedTorusProfileRankSelection
import CubicalSignatureNativeCheckedTorusSelectedName

namespace NatCubical.Glue.Sections.SignatureNativeRelativeReedyProfileSelection

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusHornReplacement (atQ)
open SignatureNativeCheckedTorusRecordedGuard (seedIn horns)
open SignatureNativeCheckedTorusSelectedName (ChecksJ selected_iff)
open SignatureMixedFramePullbacks (constantLine)
open SignatureNativeTorusRoofLexicalProfile (Roofs apices lexical geometric profile arity profile_over originalName seed)
open SignatureNativeCheckedTorusGeometricDiagram (refinement_reads refinement_horns)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase)
open SignatureNativeRelativeReedyRoofDiagram (completedShape kept_roof map_preserves left_preserves right_preserves)
open SignatureNativeRelativeReedyRoofMatching (intrinsicKan)
open SignatureNativeRoofExteriorProfiles (profiles)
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

variable (input : BrownDiagramMatching.Shape (Roofs site
    (geometric site host converts X) (geometric site host converts Y))) (assoc : Assoc input) (cut extra : Nat)
  (boundaryLeft : ∀ j, input.rank j < cut →
    (input.sort j).left.display.value.Preserves (input.sort j).apex.family.kan (geometric site host converts X).family.kan)
  (boundaryRight : ∀ j, input.rank j < cut →
    (input.sort j).right.display.value.Preserves (input.sort j).apex.family.kan (geometric site host converts Y).family.kan)
  (boundaryEdges : ∀ {j k : input.Node} (edge : input.Edge j k), input.rank j < cut →
    (input.arrow edge).value.display.value.Preserves (input.sort j).apex.family.kan (input.sort k).apex.family.kan)
  (smallArity : ∀ old : P.models.Obj, Small.{u} (site.input.space old))
  (smallSlots : ∀ j, SmallAt.{u} (Σ k, input.Edge j k)) (bound : ∀ i, input.rank i < cut+extra)
  (coverage : ∀ i, cut ≤ input.rank i → BoundaryCase site.input Globular.{u} input assoc cut extra i (bound i))
  (checks : ∀ i, input.rank i < cut → ChecksJ site host converts (input.sort i).apex)

local notation "L" => geometric site host converts X
local notation "R" => geometric site host converts Y

abbrev shape := completedShape site.input Globular.{u} input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
  smallArity smallSlots bound coverage

local notation "S" => shape site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage
local notation "Lex" => lexical site host converts L R

abbrev original (i : input.Node) := originalName site host converts X Y ((S).sort i)

include checks in
theorem boundary_selected (i : input.Node) (hit : input.rank i < cut) :
    (atQ ((Lex).object ((S).sort i)) seedIn).thenMap
      (original site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i).map.value =
      horns ((Lex).object ((S).sort i)) := by
  apply (selected_iff site host converts ((S).sort i).apex).mpr
  exact (congrArg (fun roof : (Roofs site L R).Obj => ChecksJ site host converts roof.apex)
    (kept_roof site.input Globular.{u} input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i hit)).mpr
    (checks i hit)

/-- Reselect all interior names over their original exterior pair. An
    already checked boundary uses its exact constant names and is left
    unchanged by the entire selected table. -/
def normalized := SignatureNativeCheckedTorusProfileRankSelection.normalize Lex S
  (profiles site.input Globular.{u} L R) (profile site host converts L R)
  (original site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage)
  (fun i => input.rank i < cut)
  (boundary_selected site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage checks)
  (fun edge => refinement_reads site host converts S (apices site L R) edge)
  (fun edge => refinement_horns site host converts S (apices site L R) edge
    (map_preserves site.input Globular.{u} input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage edge))
  (fun i => arity site host converts ((S).sort i))
  (fun i => profile_over site host converts ((S).sort i))
  (fun edge hit => Nat.lt_trans (input.descends edge) hit)
  (fun i _ => seed site host converts X Y ((S).sort i)
    (left_preserves site.input Globular.{u} input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i)
    (right_preserves site.input Globular.{u} input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i))
  (fun i interior => SignatureNativeTorusRoofLexicalProfile.matchingKan site host converts S i
    (intrinsicKan site.input Globular.{u} input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots
      bound coverage i (Nat.le_of_not_gt interior))) (cut+extra)

private abbrev rows := (normalized site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
  smallArity smallSlots bound coverage checks).rows

theorem fixed_line (i : input.Node) (hit : input.rank i < cut) :
    ((rows site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
      smallArity smallSlots bound coverage checks).row i (bound i)).line =
      constantLine (original site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
        smallArity smallSlots bound coverage i).map.value :=
  congrArg (fun choice => choice.line)
    ((rows site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots
      bound coverage checks).fixed i (bound i) hit)

end
end NatCubical.Glue.Sections.SignatureNativeRelativeReedyProfileSelection
