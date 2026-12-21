import CubicalSignatureNativeTorusScopedAnchoredSeed
import CubicalSignatureNativeScopedReedyRoofExteriorPreservation
import CubicalSignatureNativeTorusRoofLexicalExteriorSeed
import CubicalSignatureNativeReedyAugmentedCaseLaws

namespace NatCubical.Glue.Sections.SignatureNativeTorusScopedReedyExteriorSeed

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
open SignatureNativeCheckedTorusSelectedName (ChecksJ)
open SignatureNativeTorusRoofLexicalProfile (Roofs geometric lexical profile originalName)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase)
open SignatureNativeScopedReedyRoofRendering (roof)
open SignatureNativeScopedReedyRoofExteriorPreservation (left_preserves right_preserves)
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
set_option maxHeartbeats 1450000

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

local notation "Roof" => roof site.input Globular input assoc cut extra (@thin) bound coverage smallArity smallSlots
local notation "Left" => geometric site host converts X
local notation "Right" => geometric site host converts Y
local notation "Lex" => lexical site host converts Left Right
local notation "Exterior" => profile site host converts Left Right

include checks in
/-- Every completed interior roof has the original exterior seed. With
    no reached boundary its projection preserves both exterior Kan
    operations. Otherwise the original checked anchor supplies the seed. -/
theorem seed (i : input.Node) (interior : cut ≤ input.rank i) :
    (atQ ((Lex).object (Roof i)) seedIn).thenMap
      ((originalName site host converts X Y (Roof i)).map.value.thenMap ((Exterior).component (Roof i))) =
    (horns ((Lex).object (Roof i))).thenMap ((Exterior).component (Roof i)) := by
  refine SignatureNativeReedyAugmentedCaseLaws.interior_cases site.input Globular.{u}
    input assoc cut extra bound coverage i interior ?_ ?_
  · intro missing none
    exact SignatureNativeTorusRoofLexicalProfile.seed site host converts X Y (Roof i)
      (left_preserves site.input Globular.{u} input assoc cut extra (@thin)
        bound coverage (@missing) smallArity smallSlots none)
      (right_preserves site.input Globular.{u} input assoc cut extra (@thin)
        bound coverage (@missing) smallArity smallSlots none)
  · intro cone found
    exact SignatureNativeTorusScopedAnchoredSeed.seed site host converts X Y input assoc cut extra (@thin)
      bound coverage smallArity smallSlots cone found (checks cone.anchor.1 cone.present)

end
end NatCubical.Glue.Sections.SignatureNativeTorusScopedReedyExteriorSeed
