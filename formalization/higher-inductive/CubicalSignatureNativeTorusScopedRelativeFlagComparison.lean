import CubicalSignatureNativeTorusScopedReedyArityLines
import CubicalSignatureNativeTorusScopedReedyExteriorSeed
import CubicalSignatureNativeTorusScopedReedyFillingCompatibility
import CubicalSignatureNativeScopedReedyFlagComparison
import CubicalSignatureSubdivisionFlagSmallSlots

namespace NatCubical.Glue.Sections.SignatureNativeTorusScopedRelativeFlagComparison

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
open SignatureNativeTorusScopedReedyProfileSelection (FillingCompatible)
open SignatureNativeRelativeReedyStationaryDiagram (Lines)
open SignatureSubdivisionBoundaryAnchor (Flag OnBoundary inverseShape)
open SignatureSubdivisionBoundaryCatalogue (shape assoc rank_bound coverage boundary_iff)
open SignatureNativeRelativeKanSmallness (Small)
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
set_option maxHeartbeats 1450000

private abbrev D := @diagram K P scope site host (@converts)

variable (X Y : RecordedModel (D site host converts))
  {V : Type (u+1)} (precedes : V → V → Prop) (boundary : V → Bool)
  (input : Functor (SignatureSubdivisionBoundaryAnchor.category precedes)
    (Roofs site (geometric site host converts X) (geometric site host converts Y)))
  (cut extra : Nat)
  (boundaryBound : ∀ i : Flag precedes, OnBoundary boundary i → i.vertices.length < cut)
  (lengthBound : ∀ i : Flag precedes, i.vertices.length < extra)
  (smallArity : ∀ old : P.models.Obj, Small.{u} (site.input.space old))

private abbrev index := shape site.input Globular.{u} precedes boundary input cut boundaryBound
private abbrev laws : BrownOutgoingMatchingKan.Assoc (index site host converts X Y precedes boundary input cut boundaryBound) :=
  assoc site.input Globular.{u} precedes boundary input cut boundaryBound
private abbrev bounded := rank_bound site.input Globular.{u} precedes boundary input cut boundaryBound extra lengthBound

local notation "I" => index site host converts X Y precedes boundary input cut boundaryBound
local notation "A" => laws site host converts X Y precedes boundary input cut boundaryBound
local notation "Bound" => bounded site host converts X Y precedes boundary input cut extra boundaryBound lengthBound

private theorem thin {i j : Flag precedes} : Subsingleton ((inverseShape precedes).Edge i j) := by
  change Subsingleton (ULift (PLift (j.vertices.Sublist i.vertices ∧ j.vertices.length < i.vertices.length)))
  exact ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ => rfl⟩

private def casesAt (i : (I).Node) (interior : cut ≤ (I).rank i) :
    BoundaryCase site.input Globular.{u} I A cut extra i (Bound i) :=
  coverage site.input Globular.{u} precedes boundary input cut boundaryBound extra i (Bound i) interior

local notation "Cover" => casesAt site host converts X Y precedes boundary input cut extra boundaryBound lengthBound
local notation "Slots" => SignatureSubdivisionFlagSmallSlots.outgoing precedes

abbrev FillingAt {i j : Flag precedes} (edge : (inverseShape precedes).Edge i j) : Prop :=
  FillingCompatible site host converts X Y I A cut extra (@thin _ precedes) Bound Cover smallArity Slots edge

variable (checks : ∀ i : Flag precedes, OnBoundary boundary i → ChecksJ site host converts (input.obj i).apex)
  (keeps : ∀ {i j : Flag precedes} (edge : (inverseShape precedes).Edge i j),
    FillingAt site host converts X Y precedes boundary input cut extra boundaryBound lengthBound smallArity edge)

include checks in
private theorem held (i : Flag precedes) (hit : (I).rank i < cut) : ChecksJ site host converts (input.obj i).apex :=
  checks i ((boundary_iff site.input Globular.{u} precedes boundary input cut boundaryBound i).mp hit)

local notation "Checked" => held site host converts X Y precedes boundary input cut boundaryBound checks

/-- Read the entire actual torus trajectory over the augmented scopes of
    the subdivided flags. Only the designated (J) requests enter the
    preservation premise. -/
def lines : Lines site.input Globular.{u} I A cut extra Bound Cover :=
  SignatureNativeTorusScopedReedyArityLines.lines site host converts X Y I A cut extra
    (@thin _ precedes) Bound Cover smallArity Slots Checked (@keeps)
    (SignatureNativeTorusScopedReedyExteriorSeed.seed site host converts X Y I A cut extra
      (@thin _ precedes) Bound Cover smallArity Slots Checked)

local notation "L" => lines site host converts X Y precedes boundary input cut extra boundaryBound lengthBound smallArity checks (@keeps)

abbrev upperData := SignatureNativeScopedReedyFlagComparison.endData site.input Globular.{u}
  precedes boundary input cut boundaryBound extra Bound Cover smallArity Slots L true

/-- The actual relative comparison reaches the upper roof flag diagram
    of the strict selected torus table. -/
theorem input_homotopy : SimplicialZigzag input
    (SignatureInverseFlagFunctors.functor
      (upperData site host converts X Y precedes boundary input cut extra boundaryBound lengthBound smallArity checks (@keeps))) :=
  SignatureNativeScopedReedyFlagComparison.homotopy site.input Globular.{u} precedes boundary input cut boundaryBound
    extra Bound Cover smallArity Slots L

include checks in
private theorem actual_keeps {i j : Flag precedes} (edge : (inverseShape precedes).Edge i j) :
    FillingAt site host converts X Y precedes boundary input cut extra boundaryBound lengthBound smallArity edge :=
  SignatureNativeTorusScopedReedyFillingCompatibility.agrees site host converts X Y I A cut extra
    (@thin _ precedes) Bound Cover smallArity Slots Checked edge

local notation "Actual" => actual_keeps site host converts X Y precedes boundary input cut extra
  boundaryBound lengthBound smallArity checks

/-- The actual upper diagram, with both local request tests supplied by
    the original fixed boundary and its strict checked names. -/
abbrev checkedUpper := upperData site host converts X Y precedes boundary input cut extra
  boundaryBound lengthBound smallArity checks (fun edge => Actual edge)

/-- The arbitrary strict fixed boundary suffices for the actual scoped
    torus name comparison on the full nerves of the flag diagrams. -/
theorem checked_homotopy : SimplicialZigzag input
    (SignatureInverseFlagFunctors.functor
      (checkedUpper site host converts X Y precedes boundary input cut extra
        boundaryBound lengthBound smallArity checks)) :=
  input_homotopy site host converts X Y precedes boundary input cut extra
    boundaryBound lengthBound smallArity checks (fun edge => Actual edge)

end
end NatCubical.Glue.Sections.SignatureNativeTorusScopedRelativeFlagComparison
