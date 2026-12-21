import CubicalSignatureNativeCheckedTorusGeometricHornRequests
import CubicalSignatureNativeScopedReedyRoofComposition
import CubicalSignatureNativeScopedReedyRoofMatching
import CubicalSignatureNativeTorusRoofLexicalExteriorSeed
import CubicalSignatureNativeCheckedTorusProfileRankSelection
import CubicalSignatureNativeCheckedTorusSelectedName

namespace NatCubical.Glue.Sections.SignatureNativeTorusScopedReedyProfileSelection

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel PreservesHorns)
open SignatureNativeCheckedTorusHornReplacement (atQ)
open SignatureNativeCheckedTorusRecordedGuard (seedIn horns)
open SignatureNativeCheckedTorusSelectedName (ChecksJ selected_iff)
open SignatureMixedFramePullbacks (constantLine)
open SignatureNativeTorusRoofLexicalProfile (Roofs geometric lexical profile arity profile_over originalName)
open SignatureNativeCheckedTorusGeometricDiagram (refinement_reads)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase)
open SignatureNativeScopedReedyRoofDiagram (completedShape kept_roof)
open SignatureNativeScopedReedyRoofRendering (atNode)
open SignatureNativeScopedReedyRoofMatching (intrinsicKan)
open SignatureNativeScopedReedyRoofComposition (ParameterFillingAgrees rendered_compose_at)
open SignatureNativeCheckedTorusGeometricHornRequests (checked request allowed preserves_horns)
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
set_option maxHeartbeats 1700000

private abbrev D := @diagram K P scope site host (@converts)

variable (X Y : RecordedModel (D site host converts))
  (input : BrownDiagramMatching.Shape (Roofs site (geometric site host converts X) (geometric site host converts Y)))
  (assoc : Assoc input) (cut extra : Nat)
  (thin : ∀ {i j : input.Node}, Subsingleton (input.Edge i j))
  (bound : ∀ i, input.rank i < cut+extra)
  (coverage : ∀ i, cut ≤ input.rank i → BoundaryCase site.input Globular.{u} input assoc cut extra i (bound i))
  (smallArity : ∀ old : P.models.Obj, Small.{u} (site.input.space old))
  (smallSlots : ∀ j, SmallAt.{u} (Σ k, input.Edge j k))

local notation "L" => geometric site host converts X
local notation "R" => geometric site host converts Y
local notation "Lex" => lexical site host converts L R

abbrev shape := completedShape site.input Globular.{u} input assoc cut extra (@thin)
  bound coverage smallArity smallSlots

local notation "S" => shape site host converts X Y input assoc cut extra (@thin) bound coverage smallArity smallSlots
local notation "Render" => atNode site.input Globular input assoc cut extra (@thin) bound coverage smallArity smallSlots
local notation "Exterior" => profile site host converts L R

abbrev original (i : input.Node) := originalName site host converts X Y ((S).sort i)

local notation "Original" => original site host converts X Y input assoc cut extra (@thin)
  bound coverage smallArity smallSlots

/-- Compare the actual augmented parameter lines at the two requests
    made by the recovered checker, in every exterior degree. -/
abbrev FillingCompatible {i j : input.Node} (edge : input.Edge i j) : Prop :=
  ∀ order {d : Nat} (point : (checked site host converts ((S).sort i).apex).scope.total.At d),
    ParameterFillingAgrees site.input Globular.{u} input assoc cut extra bound coverage edge
      ((Render i).chart.decode.mapBox (request site host converts ((S).sort i).apex order point))
      (allowed site host converts ((S).sort i).apex order point)

abbrev ExteriorSeed (i : input.Node) : Prop :=
  SignatureNativeCheckedTorusProfileRankSelection.SeedAt Lex S
    (profiles site.input Globular.{u} L R) Exterior Original i

theorem refinement_horns {i j : input.Node} (edge : input.Edge i j)
    (keeps : FillingCompatible site host converts X Y input assoc cut extra (@thin)
      bound coverage smallArity smallSlots edge) :
    PreservesHorns ((Lex).object ((S).sort i)) ((Lex).object ((S).sort j))
      ((Lex).base ((S).arrow edge)) ((Lex).family ((S).arrow edge)).value :=
  preserves_horns site host converts ((S).arrow edge).value (fun order {_} point =>
    rendered_compose_at site.input Globular.{u} input assoc cut extra (@thin)
      bound coverage edge smallArity smallSlots
      (request site host converts ((S).sort i).apex order point)
      (allowed site host converts ((S).sort i).apex order point) (keeps order point))

variable (checks : ∀ i, input.rank i < cut → ChecksJ site host converts (input.sort i).apex)

include checks in
theorem boundary_selected (i : input.Node) (hit : input.rank i < cut) :
    (atQ ((Lex).object ((S).sort i)) seedIn).thenMap (Original i).map.value =
      horns ((Lex).object ((S).sort i)) := by
  apply (selected_iff site host converts ((S).sort i).apex).mpr
  exact (congrArg (fun roof : (Roofs site L R).Obj => ChecksJ site host converts roof.apex)
    (kept_roof site.input Globular.{u} input assoc cut extra (@thin) bound coverage smallArity smallSlots i hit)).mpr
      (checks i hit)

variable (keeps : ∀ {i j} (edge : input.Edge i j),
    FillingCompatible site host converts X Y input assoc cut extra (@thin) bound coverage smallArity smallSlots edge)
  (seeds : ∀ i, cut ≤ input.rank i →
    ExteriorSeed site host converts X Y input assoc cut extra (@thin) bound coverage smallArity smallSlots i)

/-- Select an entire strict table of actual checker names from the two
    parameter-filling tests and the exterior seed equations. The
    original boundary laws fix its name lines pointwise. -/
def normalized := SignatureNativeCheckedTorusProfileRankSelection.normalize Lex S
  (profiles site.input Globular.{u} L R) Exterior Original (fun i => input.rank i < cut)
  (boundary_selected site host converts X Y input assoc cut extra (@thin) bound coverage smallArity smallSlots checks)
  (fun edge => refinement_reads site host converts S (SignatureNativeTorusRoofLexicalProfile.apices site L R) edge)
  (fun edge => refinement_horns site host converts X Y input assoc cut extra (@thin)
    bound coverage smallArity smallSlots edge (keeps edge))
  (fun i => arity site host converts ((S).sort i))
  (fun i => profile_over site host converts ((S).sort i))
  (fun edge hit => Nat.lt_trans (input.descends edge) hit)
  (fun i interior => seeds i (Nat.le_of_not_gt interior))
  (fun i interior => SignatureNativeTorusRoofLexicalProfile.matchingKan site host converts S i
    (intrinsicKan site.input Globular.{u} input assoc cut extra (@thin)
      bound coverage smallArity smallSlots i (Nat.le_of_not_gt interior))) (cut+extra)

private abbrev rows := (normalized site host converts X Y input assoc cut extra (@thin)
  bound coverage smallArity smallSlots checks (@keeps) seeds).rows

theorem fixed_line (i : input.Node) (hit : input.rank i < cut) :
    ((rows site host converts X Y input assoc cut extra (@thin) bound coverage smallArity smallSlots
      checks (@keeps) seeds).row i (bound i)).line = constantLine (Original i).map.value :=
  congrArg (fun choice => choice.line)
    ((rows site host converts X Y input assoc cut extra (@thin) bound coverage smallArity smallSlots
      checks (@keeps) seeds).fixed i (bound i) hit)

end
end NatCubical.Glue.Sections.SignatureNativeTorusScopedReedyProfileSelection
