import CubicalSignatureNativeTorusScopedReedyProfileSelection

namespace NatCubical.Glue.Sections.SignatureNativeTorusScopedReedyKeptHornFills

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
open SignatureNativeScopedReedyRoofDiagram (roof map kept_roof)
open SignatureNativeScopedReedyRoofComposition (parameter_agrees_of_rendered_filling)
open SignatureNativeTorusScopedReedyProfileSelection (FillingCompatible)
open SignatureNativeCheckedTorusGeometricHornRequests (request allowed selected_filling)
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
set_option maxHeartbeats 1250000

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
local notation "Refine" => map site.input Globular input assoc cut extra (@thin) bound coverage smallArity smallSlots

include checks in
private theorem read_checks (i : input.Node) (hit : input.rank i < cut) : ChecksJ site host converts (Roof i).apex :=
  (congrArg (fun original : (Roofs site (geometric site host converts X) (geometric site host converts Y)).Obj =>
    ChecksJ site host converts original.apex)
    (kept_roof site.input Globular.{u} input assoc cut extra (@thin) bound coverage smallArity smallSlots i hit)).mpr
      (checks i hit)

variable {i j : input.Node} (edge : input.Edge i j)

include checks in
/-- Any strict edge with retained source transports both projected
    requests using the original selected names at its two vertices. -/
theorem kept_source (hit : input.rank i < cut) :
    FillingCompatible site host converts X Y input assoc cut extra (@thin) bound coverage smallArity smallSlots edge := by
  let holds := read_checks site host converts X Y input assoc cut extra (@thin) bound coverage smallArity smallSlots checks
  let next := Nat.lt_trans (input.descends edge) hit
  intro order d point
  let box := request site host converts (Roof i).apex order point
  let ok := allowed site host converts (Roof i).apex order point
  exact parameter_agrees_of_rendered_filling site.input Globular.{u} input assoc cut extra (@thin) bound coverage
    edge smallArity smallSlots box ok
    (selected_filling site host converts (Refine edge).value (holds i hit) (holds j next) order point)

end
end NatCubical.Glue.Sections.SignatureNativeTorusScopedReedyKeptHornFills
