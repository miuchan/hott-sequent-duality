import CubicalSignatureNativeTorusScopedReedyAbsentHornFills
import CubicalSignatureNativeTorusScopedReedyKeptHornFills
import CubicalSignatureNativeTorusScopedAnchorGeometricTests
import CubicalSignatureNativeReedyAugmentedCaseLaws

namespace NatCubical.Glue.Sections.SignatureNativeTorusScopedReedyFillingCompatibility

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
open SignatureNativeScopedReedyRoofRendering (atNode roof)
open SignatureNativeReedyRoofBoundaryKan (complete)
open SignatureNativeRelativeReedyReplacement (predecessorShape)
open SignatureNativeReedyRoofAugmentedProfile (kind kept)
open SignatureNativeReedyAugmentedCaseLaws (interior_cases)
open SignatureNativeScopedReedyParameterBoxes (of_cases)
open SignatureNativeTorusScopedReedyProfileSelection (FillingCompatible)
open SignatureNativeCheckedTorusGeometricHornRequests (request allowed)
open SignatureNativeTorusScopedReedyAbsentHornFills (absent_source anchored_to_absent)
open SignatureNativeTorusScopedReedyKeptHornFills (kept_source)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownOutgoingMatchingKan (Assoc)
open BrownBoundaryAnchor (Cone)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1600000

private abbrev D := @diagram K P scope site host (@converts)

variable (X Y : RecordedModel (D site host converts))
  (input : BrownDiagramMatching.Shape (Roofs site (geometric site host converts X) (geometric site host converts Y)))
  (assoc : Assoc input) (cut extra : Nat)
  (thin : ∀ {i j : input.Node}, Subsingleton (input.Edge i j))
  (bound : ∀ i, input.rank i < cut+extra)
  (coverage : ∀ i, cut ≤ input.rank i → BoundaryCase site.input Globular.{u} input assoc cut extra i (bound i))
  (smallArity : ∀ old : P.models.Obj, Small.{u} (site.input.space old))
  (smallSlots : ∀ j, SmallAt.{u} (Σ k, input.Edge j k))
  (checks : ∀ k, input.rank k < cut → ChecksJ site host converts (input.sort k).apex)
  {i j : input.Node} (edge : input.Edge i j)

local notation "Roof" => roof site.input Globular input assoc cut extra (@thin) bound coverage smallArity smallSlots
local notation "Render" => atNode site.input Globular input assoc cut extra (@thin) bound coverage smallArity smallSlots
local notation "Kind" => kind site.input Globular input assoc cut extra bound coverage
local notation "Compatible" => FillingCompatible site host converts X Y input assoc cut extra (@thin)
  bound coverage smallArity smallSlots edge

section Anchored

variable (cone : Cone (predecessorShape (complete site.input Globular.{u} input cut extra) assoc (Nat.le_of_lt (bound i))) cut)

local notation "Source" => (Roof i).apex
local notation "Request" => request site host converts Source
local notation "Permit" => allowed site host converts Source

include checks in
private theorem to_kept (source : Kind i = .anchored cone) (hit : input.rank j < cut) : Compatible := by
  intro order d point
  let box := Request order point
  let ok := Permit order point
  exact of_cases site.input Globular.{u} input assoc cut extra bound edge coverage source
    (kept site.input Globular.{u} input assoc cut extra bound coverage j hit) ((Render i).chart.decode.mapBox box) ok
    (SignatureNativeTorusScopedAnchorGeometricTests.kept site host converts input assoc cut extra (@thin)
      bound coverage smallArity smallSlots edge cone (checks cone.anchor.1 cone.present) order point hit (checks j hit))

include checks in
private theorem to_anchor (source : Kind i = .anchored cone)
    {target : Cone (predecessorShape (complete site.input Globular.{u} input cut extra) assoc (Nat.le_of_lt (bound j))) cut}
    (reads : Kind j = .anchored target) : Compatible := by
  intro order d point
  let box := Request order point
  let ok := Permit order point
  exact of_cases site.input Globular.{u} input assoc cut extra bound edge coverage source reads
    ((Render i).chart.decode.mapBox box) ok
    (SignatureNativeTorusScopedAnchorGeometricTests.anchored site host converts input assoc cut extra (@thin)
      bound coverage smallArity smallSlots edge cone (checks cone.anchor.1 cone.present) order point (next := target)
      (checks target.anchor.1 target.present))

end Anchored

include checks in
/-- Every proper refinement of the actual scoped completion commutes
    with both designated full J responses. The prescribed boundary
    supplies its original checks and arbitrary strict refinements. -/
theorem agrees : Compatible := by
  by_cases hit : input.rank i < cut
  · exact kept_source site host converts X Y input assoc cut extra (@thin)
      bound coverage smallArity smallSlots checks edge hit
  · refine interior_cases site.input Globular.{u} input assoc cut extra bound coverage i
      (Nat.le_of_not_gt hit) ?_ ?_
    · intro missing source
      exact absent_source site host converts X Y input assoc cut extra (@thin)
        bound coverage smallArity smallSlots edge source
    · intro cone source
      by_cases keptTarget : input.rank j < cut
      · exact to_kept site host converts X Y input assoc cut extra (@thin)
          bound coverage smallArity smallSlots checks edge cone source keptTarget
      · refine interior_cases site.input Globular.{u} input assoc cut extra bound coverage j
          (Nat.le_of_not_gt keptTarget) ?_ ?_
        · intro missing target
          exact anchored_to_absent site host converts X Y input assoc cut extra (@thin) bound coverage
            smallArity smallSlots edge cone source target (checks cone.anchor.1 cone.present)
        · intro target read
          exact to_anchor site host converts X Y input assoc cut extra (@thin)
            bound coverage smallArity smallSlots checks edge cone source read

end
end NatCubical.Glue.Sections.SignatureNativeTorusScopedReedyFillingCompatibility
