import CubicalSignatureNativeTorusRelativeStationaryLines
import CubicalSignatureNativeRelativeStationaryFlagHomotopy
import CubicalSignatureNativeRelativeFlagCompletionComparison
import CubicalSignatureSubdivisionFlagSmallSlots

namespace NatCubical.Glue.Sections.SignatureNativeTorusRelativeFlagComparison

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
open SignatureSubdivisionBoundaryAnchor (Flag OnBoundary inverseShape)
open SignatureSubdivisionBoundaryCatalogue (shape assoc rank_bound coverage boundary_iff)
open SignatureNativeRelativeStationaryFlagHomotopy (endpointFunctor)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open GuardedHomotopyZigzags (SimplicialZigzag)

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
  {V : Type (u+1)} (precedes : V → V → Prop) (boundary : V → Bool)
  (input : Functor (SignatureSubdivisionBoundaryAnchor.category precedes)
    (Roofs site (geometric site host converts X) (geometric site host converts Y)))
  (cut extra : Nat) (boundaryBound : ∀ i : Flag precedes, OnBoundary boundary i → i.vertices.length < cut)
  (lengthBound : ∀ i : Flag precedes, i.vertices.length < extra)

private abbrev index := shape site.input Globular.{u} precedes boundary input cut boundaryBound
private abbrev laws : BrownOutgoingMatchingKan.Assoc (index site host converts X Y precedes boundary input cut boundaryBound) :=
  assoc site.input Globular.{u} precedes boundary input cut boundaryBound
private abbrev bounded := rank_bound site.input Globular.{u} precedes boundary input cut boundaryBound extra lengthBound

local notation "Shape" => index site host converts X Y precedes boundary input cut boundaryBound
local notation "Laws" => laws site host converts X Y precedes boundary input cut boundaryBound
local notation "Bounded" => bounded site host converts X Y precedes boundary input cut extra boundaryBound lengthBound

private def casesAt (i : (Shape).Node) (interior : cut ≤ (Shape).rank i) :=
  coverage site.input Globular.{u} precedes boundary input cut boundaryBound extra i (Bounded i) interior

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

include boundaryLeft boundaryRight boundaryEdges checks in
/-- The actual marked stationary comparison on the regraded catalogue
    of all proper subflags of the given geometric roof diagram. -/
def comparison : SignatureNativeRelativeStationaryDiagram.Data site.input Globular.{u} Shape :=
  SignatureNativeTorusRelativeStationaryLines.diagram site host converts X Y Shape
    (fun {_ _ _ _} first next last => Laws first next last) cut extra
    (fun i here => boundaryLeft i (Kept i here))
    (fun i here => boundaryRight i (Kept i here))
    (fun {i _} edge here => boundaryEdges edge (Kept i here)) smallArity
    (fun i => SignatureSubdivisionFlagSmallSlots.outgoing precedes i) (fun i => Bounded i)
    (fun i interior => casesAt site host converts X Y precedes boundary input cut extra boundaryBound lengthBound i interior)
    (fun i here => checks i (Kept i here))

local notation "Comparison" => comparison site host converts X Y precedes boundary input cut extra boundaryBound lengthBound
  boundaryLeft boundaryRight (@boundaryEdges) smallArity checks

/-- The actual arity-first stationary comparison yields the simplicial
    zigzag on the full nerves of the two subdivided flag diagrams. -/
theorem homotopy : SimplicialZigzag
    (endpointFunctor site.input Globular.{u} precedes boundary input cut boundaryBound Comparison false)
    (endpointFunctor site.input Globular.{u} precedes boundary input cut boundaryBound Comparison true) :=
  SignatureNativeRelativeStationaryFlagHomotopy.homotopy site.input Globular.{u} precedes boundary input cut boundaryBound Comparison

/-- Start at the original flag diagram, then use the actual relative
    completion and stationary comparison to reach its selected upper diagram. -/
theorem input_homotopy : SimplicialZigzag input
    (endpointFunctor site.input Globular.{u} precedes boundary input cut boundaryBound Comparison true) :=
  SignatureNativeRelativeFlagCompletionComparison.homotopy site.input Globular.{u} precedes boundary input cut boundaryBound extra
    (fun i => Bounded i)
    (fun i interior => casesAt site host converts X Y precedes boundary input cut extra boundaryBound lengthBound i interior)
    (fun i here => boundaryLeft i (Kept i here))
    (fun i here => boundaryRight i (Kept i here))
    (fun {i _} edge here => boundaryEdges edge (Kept i here)) smallArity
    (fun i => SignatureSubdivisionFlagSmallSlots.outgoing precedes i)
    (SignatureNativeTorusRelativeStationaryLines.lines site host converts X Y Shape
      (fun {_ _ _ _} first next last => Laws first next last) cut extra
      (fun i here => boundaryLeft i (Kept i here))
      (fun i here => boundaryRight i (Kept i here))
      (fun {i _} edge here => boundaryEdges edge (Kept i here)) smallArity
      (fun i => SignatureSubdivisionFlagSmallSlots.outgoing precedes i) (fun i => Bounded i)
      (fun i interior => casesAt site host converts X Y precedes boundary input cut extra boundaryBound lengthBound i interior)
      (fun i here => checks i (Kept i here)))

end
end NatCubical.Glue.Sections.SignatureNativeTorusRelativeFlagComparison
