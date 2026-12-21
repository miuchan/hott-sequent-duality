import CubicalSignatureNativeTorusScopedReedyProfileSelection
import CubicalSignatureNativeTorusScopedReedyFillingCompatibility
import CubicalSignatureNativeTorusScopedReedyExteriorSeed
import CubicalSignatureNativeGeometricProfiledRoofs

namespace NatCubical.Glue.Sections.SignatureNativeTorusScopedReedyRecordedSelection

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
open SignatureNativeTorusScopedReedyProfileSelection (shape normalized boundary_selected FillingCompatible ExteriorSeed)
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
  (checks : ∀ i, input.rank i < cut → ChecksJ site host converts (input.sort i).apex)
  (keeps : ∀ {i j} (edge : input.Edge i j),
    FillingCompatible site host converts X Y input assoc cut extra (@thin) bound coverage smallArity smallSlots edge)
  (seeds : ∀ i, cut ≤ input.rank i →
    ExteriorSeed site host converts X Y input assoc cut extra (@thin) bound coverage smallArity smallSlots i)

local notation "S" => shape site host converts X Y input assoc cut extra (@thin) bound coverage smallArity smallSlots
local notation "Norm" => normalized site host converts X Y input assoc cut extra (@thin)
  bound coverage smallArity smallSlots checks (@keeps) seeds
/-- The actual scoped table gives recorded roofs and refinements over
    the original endpoints. This read uses the full strict name equations. -/
def data := SignatureNativeGeometricProfiledRoofs.data site host converts X Y S (fun i => input.rank i < cut)
  (cut+extra) bound
  (boundary_selected site host converts X Y input assoc cut extra (@thin) bound coverage smallArity smallSlots checks)
  Norm

local notation "Data" => data site host converts X Y input assoc cut extra (@thin)
  bound coverage smallArity smallSlots checks (@keeps) seeds

abbrev roof := SignatureNativeCheckedTorusRecordedRoofAssembly.roof Data

abbrev refinement {i j : input.Node} (edge : input.Edge i j) :=
  SignatureNativeCheckedTorusRecordedRoofAssembly.refine Data edge

/-- The original checked boundary supplies every request compatibility
    and exterior seed required for the actual recorded diagram. -/
def checkedData := data site host converts X Y input assoc cut extra (@thin) bound coverage smallArity smallSlots checks
  (fun edge => SignatureNativeTorusScopedReedyFillingCompatibility.agrees site host converts X Y input assoc cut extra
    (@thin) bound coverage smallArity smallSlots checks edge)
  (SignatureNativeTorusScopedReedyExteriorSeed.seed site host converts X Y input assoc cut extra
    (@thin) bound coverage smallArity smallSlots checks)

end
end NatCubical.Glue.Sections.SignatureNativeTorusScopedReedyRecordedSelection
