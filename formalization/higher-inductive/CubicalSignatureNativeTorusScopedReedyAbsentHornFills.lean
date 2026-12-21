import CubicalSignatureNativeScopedReedyAbsentFilling
import CubicalSignatureNativeTorusScopedReedyProfileSelection
import CubicalSignatureNativeTorusScopedAnchoredSeed
import CubicalSignatureNativeTorusScopedAnchorGeometricRequest
import CubicalSignatureNativeCheckedTorusGeometricExteriorHornFills

namespace NatCubical.Glue.Sections.SignatureNativeTorusScopedReedyAbsentHornFills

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
open SignatureNativeSmallAttachmentModels (Arrow)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase)
open SignatureNativeScopedReedyRoofRendering (atNode roof)
open SignatureNativeReedyRoofBoundaryKan (complete)
open SignatureNativeRelativeReedyReplacement (predecessorShape)
open SignatureNativeReedyRoofAugmentedProfile (kind augmentCase)
open SignatureNativeScopedReedyParameterBoxes (of_cases fill_retag)
open SignatureNativeScopedReedyAbsentFilling (from_anchor_filling source_absent)
open SignatureNativeTorusScopedReedyProfileSelection (FillingCompatible)
open SignatureNativeCheckedTorusGeometricHornRequests (checked request allowed baseChange exterior_filling)
open SignatureNativeTorusScopedAnchoredSeed (refinement)
open SignatureNativeRoofProfileBaseChange (toAnchor)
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
set_option maxHeartbeats 1400000

private abbrev D := @diagram K P scope site host (@converts)

variable (X Y : RecordedModel (D site host converts))
  (input : BrownDiagramMatching.Shape (Roofs site (geometric site host converts X) (geometric site host converts Y)))
  (assoc : Assoc input) (cut extra : Nat)
  (thin : ∀ {i j : input.Node}, Subsingleton (input.Edge i j))
  (bound : ∀ i, input.rank i < cut+extra)
  (coverage : ∀ i, cut ≤ input.rank i → BoundaryCase site.input Globular.{u} input assoc cut extra i (bound i))
  (smallArity : ∀ old : P.models.Obj, Small.{u} (site.input.space old))
  (smallSlots : ∀ j, SmallAt.{u} (Σ k, input.Edge j k))

local notation "Roof" => roof site.input Globular input assoc cut extra (@thin) bound coverage smallArity smallSlots
local notation "Render" => atNode site.input Globular input assoc cut extra (@thin) bound coverage smallArity smallSlots
local notation "Kind" => kind site.input Globular input assoc cut extra bound coverage

variable {i j : input.Node} (edge : input.Edge i j)

/-- An unanchored source already has its exact full parameter
    compatibility at both selected requests. -/
theorem absent_source
    {missing : ∀ {k}, input.Edge i k → ¬input.rank k < cut} (source : Kind i = .absent (@missing)) :
    FillingCompatible site host converts X Y input assoc cut extra (@thin) bound coverage smallArity smallSlots edge :=
  fun order {_} point => source_absent site.input Globular.{u} input assoc cut extra bound edge coverage source
    ((Render i).chart.decode.mapBox (request site host converts (Roof i).apex order point))
    (allowed site host converts (Roof i).apex order point)

variable (cone : Cone (predecessorShape (complete site.input Globular.{u} input cut extra) assoc (Nat.le_of_lt (bound i))) cut)

local notation "Source" => (Roof i).apex
local notation "Anchor" => input.sort cone.anchor.1
local notation "Refine" => refinement site.input Globular input assoc cut extra (@thin) bound coverage smallArity smallSlots cone
local notation "Read" => (SignatureNativeReedyOriginalAnchorChart.family site.input Globular input assoc cut extra bound cone).thenFamily
  (toAnchor site.input Globular (input.arrow cone.anchor.2))
local notation "Project" => augmentCase site.input Globular input assoc cut extra bound i

/-- The two exterior arrows of an original checked anchor supply both
    full responses when the target scope has no anchor. -/
theorem anchored_to_absent
    {missing : ∀ {k}, input.Edge j k → ¬input.rank k < cut}
    (source : Kind i = .anchored cone) (target : Kind j = .absent (@missing))
    (checks : ChecksJ site host converts (Anchor).apex) :
    FillingCompatible site host converts X Y input assoc cut extra (@thin) bound coverage smallArity smallSlots edge := by
  intro order d point
  let box := request site host converts Source order point
  let raw := (Render i).chart.decode.mapBox box
  let original := (Project (.anchored cone)).mapBox raw
  let inAnchor := (baseChange site host converts (Refine).value).apply point
  let ok := allowed site host converts Source order point
  let anchorOk := allowed site host converts (Anchor).apex order inAnchor
  have image : (Read).mapBox original = request site host converts (Anchor).apex order inAnchor :=
    SignatureNativeTorusScopedAnchorRequest.parameter_request_image site host converts input assoc cut extra
      (@thin) bound coverage smallArity smallSlots cone order point
  exact of_cases site.input Globular.{u} input assoc cut extra bound edge coverage source target raw ok
    (from_anchor_filling site.input Globular.{u} input assoc cut extra bound edge (@missing) cone original ok
      (fill_retag (Anchor).left.display.value (Anchor).apex.family.kan (geometric site host converts X).family.kan
        image ok anchorOk
        (exterior_filling site host converts (label := X) (Anchor).left checks order inAnchor))
      (fill_retag (Anchor).right.display.value (Anchor).apex.family.kan (geometric site host converts Y).family.kan
        image ok anchorOk
        (exterior_filling site host converts (label := Y) (Anchor).right checks order inAnchor)))

end
end NatCubical.Glue.Sections.SignatureNativeTorusScopedReedyAbsentHornFills
