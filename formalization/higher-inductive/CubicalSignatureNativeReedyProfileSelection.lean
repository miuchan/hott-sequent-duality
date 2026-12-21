import CubicalSignatureNativeTorusRoofLexicalExteriorSeed
import CubicalSignatureNativeCheckedTorusProfileRankSelection

namespace NatCubical.Glue.Sections.SignatureNativeReedyProfileSelection

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusShapeKanBridge (checkedArrow)
open SignatureNativeCheckedTorusShapeModels (forgetPrefix)
open SignatureNativeTorusWedgeEquivalences (globularWedge)
open SignatureNativeTorusRoofLexicalProfile
  (Roofs apices lexical geometric profile arity profile_over originalName seed)
open SignatureNativeCheckedTorusGeometricDiagram (refinement_reads refinement_horns)
open SignatureNativeReedyRoofCompletion (completedShape roof intrinsicKan map_preserves left_preserves right_preserves)
open SignatureNativeRoofExteriorProfiles (profiles)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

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

private abbrev left := geometric site host converts X
private abbrev right := geometric site host converts Y

variable (input : BrownDiagramMatching.Shape (Roofs site (left site host converts X) (right site host converts Y)))
  (rank : Nat) (bounded : ∀ i, input.rank i < rank)
  (smallArity : ∀ old : P.models.Obj, Small.{u} (site.input.space old))
  (smallSlots : ∀ i, SmallAt.{u} (Σ j, input.Edge i j))

abbrev shape := completedShape site.input Globular.{u} input rank bounded smallArity smallSlots

private abbrev L := lexical site host converts (left site host converts X) (right site host converts Y)
private abbrev Pairs := profiles site.input Globular.{u} (left site host converts X) (right site host converts Y)
private abbrev projected := profile site host converts (left site host converts X) (right site host converts Y)
private abbrev forget := apices site (left site host converts X) (right site host converts Y)

abbrev original (i : input.Node) :=
  originalName site host converts X Y (roof site.input Globular.{u} input rank bounded smallArity smallSlots i)

private abbrev reads {i j : input.Node} (edge : input.Edge i j) :=
  refinement_reads site host converts (shape site host converts X Y input rank bounded smallArity smallSlots)
    (forget site host converts X Y) edge

private abbrev keeps {i j : input.Node} (edge : input.Edge i j) :=
  refinement_horns site host converts (shape site host converts X Y input rank bounded smallArity smallSlots)
    (forget site host converts X Y) edge (map_preserves site.input Globular.{u} input rank bounded smallArity smallSlots edge)

private abbrev seed_reads (i : input.Node) :=
  seed site host converts X Y (roof site.input Globular.{u} input rank bounded smallArity smallSlots i)
    (left_preserves site.input Globular.{u} input rank bounded smallArity smallSlots i)
    (right_preserves site.input Globular.{u} input rank bounded smallArity smallSlots i)

private def matching (i : input.Node) :=
  SignatureNativeTorusRoofLexicalProfile.matchingKan site host converts
    (shape site host converts X Y input rank bounded smallArity smallSlots) i
    (intrinsicKan site.input Globular.{u} input rank bounded smallArity smallSlots i)

/-- Select every node of the Reedy completed diagram over its full
    unchanged exterior pair, with no designation of a single
    outgoing branch. -/
abbrev normalized :=
  SignatureNativeCheckedTorusProfileRankSelection.normalize (L site host converts X Y)
    (shape site host converts X Y input rank bounded smallArity smallSlots)
    (Pairs site host converts X Y) (projected site host converts X Y)
    (original site host converts X Y input rank bounded smallArity smallSlots) (fun _ => False)
    (fun _ absent => False.elim absent)
    (@reads K P scope site host (@converts) X Y input rank bounded smallArity smallSlots)
    (@keeps K P scope site host (@converts) X Y input rank bounded smallArity smallSlots)
    (fun i => arity site host converts (roof site.input Globular.{u} input rank bounded smallArity smallSlots i))
    (fun i => profile_over site host converts (roof site.input Globular.{u} input rank bounded smallArity smallSlots i))
    (fun {_ _} _ absent => False.elim absent)
    (fun i _ => seed_reads site host converts X Y input rank bounded smallArity smallSlots i)
    (fun i _ => matching site host converts X Y input rank bounded smallArity smallSlots i) rank

private abbrev rows := (normalized site host converts X Y input rank bounded smallArity smallSlots).rows

/-- Keep the entire checker name motion at a selected node. -/
abbrev motion (i : input.Node) :=
  ((rows site host converts X Y input rank bounded smallArity smallSlots).row i (bounded i)).line

abbrev motion_starts (i : input.Node) :=
  ((rows site host converts X Y input rank bounded smallArity smallSlots).row i (bounded i)).starts

abbrev motion_fixesProfile (i : input.Node) :=
  (normalized site host converts X Y input rank bounded smallArity smallSlots).fixesProfile i (bounded i)

abbrev motion_natural {i j : input.Node} (edge : input.Edge i j) :=
  (rows site host converts X Y input rank bounded smallArity smallSlots).natural edge (bounded i)

/-- Read the actual reselected native fifth declaration at a node. -/
def selected (i : input.Node) : RecordedModel (D site host converts) :=
  ⟨recovered site host converts (roof site.input Globular.{u} input rank bounded smallArity smallSlots i).apex,
    ((rows site host converts X Y input rank bounded smallArity smallSlots).row i (bounded i)).checkedUpper⟩

/-- The whole selected upper name has the same exterior profile as
    the original geometric reified name. -/
theorem selected_profile (i : input.Node) :
    (selected site host converts X Y input rank bounded smallArity smallSlots i).geometry.map.value.thenMap
        ((projected site host converts X Y).component (roof site.input Globular.{u} input rank bounded smallArity smallSlots i)) =
      (original site host converts X Y input rank bounded smallArity smallSlots i).map.value.thenMap
        ((projected site host converts X Y).component (roof site.input Globular.{u} input rank bounded smallArity smallSlots i)) :=
  congrArg (fun line => line.endpoint true)
    ((normalized site host converts X Y input rank bounded smallArity smallSlots).fixesProfile i (bounded i))

def selectedMap {i j : input.Node} (edge : input.Edge i j) :
    RecordedArrow (D site host converts) (selected site host converts X Y input rank bounded smallArity smallSlots i)
      (selected site host converts X Y input rank bounded smallArity smallSlots j) where
  old := checkedArrow site host converts (SignatureNativeReedyRoofCompletion.map site.input Globular.{u}
    input rank bounded smallArity smallSlots edge).value
  agrees := congrArg (fun line => line.endpoint true)
    ((rows site host converts X Y input rank bounded smallArity smallSlots).natural edge (bounded i))

theorem selectedMap_comp {i j k : input.Node} (first : input.Edge i j) (next : input.Edge j k) :
    selectedMap site host converts X Y input rank bounded smallArity smallSlots (input.compose first next) =
      (selectedMap site host converts X Y input rank bounded smallArity smallSlots first).thenMap
        (selectedMap site host converts X Y input rank bounded smallArity smallSlots next) := by
  let shaped := shape site host converts X Y input rank bounded smallArity smallSlots
  let F := (forget site host converts X Y).comp (forgetPrefix site host converts globularWedge.{u})
  have eq := shaped.arrow_compose first next
  exact RecordedArrow.ext ((congrArg F.map eq).trans (F.map_comp (shaped.arrow first) (shaped.arrow next)))

end
end NatCubical.Glue.Sections.SignatureNativeReedyProfileSelection
