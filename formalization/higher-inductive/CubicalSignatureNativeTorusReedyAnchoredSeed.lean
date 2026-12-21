import CubicalSignatureNativeTorusAnchoredSeed
import CubicalSignatureNativeReedyRetainedAnchor

namespace NatCubical.Glue.Sections.SignatureNativeTorusReedyAnchoredSeed

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusRecordedGuard (horns seedIn)
open SignatureNativeCheckedTorusHornReplacement (atQ)
open SignatureNativeCheckedTorusSelectedName (ChecksJ)
open SignatureNativeTorusRoofLexicalProfile (Roofs geometric lexical profile originalName)
open SignatureNativeReedyRoofBoundaryKan (complete)
open SignatureNativeReedyRetainedAnchor (roof refinement anchor_preserves)
open SignatureNativeRelativeReedyReplacement (predecessorShape)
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
set_option maxHeartbeats 1500000

variable (X Y : RecordedModel (@diagram K P scope site host (@converts)))
  (input : BrownDiagramMatching.Shape (Roofs site (geometric site host converts X) (geometric site host converts Y)))
  (assoc : Assoc input) (cut extra : Nat) {i : input.Node} (here : input.rank i < cut+extra) (interior : cut ≤ input.rank i)
  (cone : Cone (predecessorShape (complete site.input Globular.{u} input cut extra) assoc (Nat.le_of_lt here)) cut)
  (smallArity : ∀ old : P.models.Obj, Small.{u} (site.input.space old))
  (smallSlots : ∀ j, SmallAt.{u} (Σ k, input.Edge j k))

private abbrev anchoredRoof := roof site.input Globular.{u} input assoc cut extra here interior cone smallArity smallSlots

local notation "R" => anchoredRoof site host converts X Y input assoc cut extra here interior cone smallArity smallSlots
local notation "Lex" => lexical site host converts (geometric site host converts X) (geometric site host converts Y)
local notation "Exterior" => profile site host converts (geometric site host converts X) (geometric site host converts Y)

/-- The original selected anchor gives the actual exterior J equations
    at this reified interior vertex, even when the retained diagram
    and its exterior legs use unrestricted strict arrows. -/
theorem seed (checks : ChecksJ site host converts (input.sort cone.anchor.1).apex) :
    (atQ ((Lex).object R) seedIn).thenMap
      ((originalName site host converts X Y R).map.value.thenMap ((Exterior).component R)) =
    (horns ((Lex).object R)).thenMap ((Exterior).component R) :=
  SignatureNativeTorusAnchoredSeed.seed site host converts X Y
    (refinement site.input Globular.{u} input assoc cut extra here interior cone smallArity smallSlots)
    (anchor_preserves site.input Globular.{u} input assoc cut extra here interior cone smallArity smallSlots) checks

end
end NatCubical.Glue.Sections.SignatureNativeTorusReedyAnchoredSeed
