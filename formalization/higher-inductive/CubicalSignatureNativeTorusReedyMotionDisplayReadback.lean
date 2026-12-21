import CubicalSignatureNativeTorusReedyMotionRoofReadback
import CubicalSignatureNativeReedyStationaryUpperDisplay

namespace NatCubical.Glue.Sections.SignatureNativeTorusReedyMotionDisplayReadback

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeTorusRoofLexicalProfile (Roofs geometric)
open SignatureNativeTorusReedyMotionReadback (lines)
open SignatureNativeTorusReedyUpperRoofView (shown_edge)
open SignatureNativeReedyStationaryUpperDisplay (upper_display)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDiagramMatching (Shape)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable (X Y : RecordedModel (@diagram K P scope site host (@converts)))
  (input : Shape (Roofs site (geometric site host converts X) (geometric site host converts Y)))
  (rank : Nat) (bounded : ∀ i, input.rank i < rank)
  (smallArity : ∀ old : P.models.Obj, Small.{u} (site.input.space old))
  (smallSlots : ∀ i, SmallAt.{u} (Σ j, input.Edge i j))

private abbrev actual := lines site host converts X Y input rank bounded smallArity smallSlots

/-- The actual upper refinement has exactly the displayed map of the
    rendering of the corresponding selected recorded refinement. -/
abbrev display {i j : input.Node} (edge : input.Edge i j) :=
  (upper_display (actual site host converts X Y input rank bounded smallArity smallSlots) edge).trans
    (shown_edge site host converts X Y input rank bounded smallArity smallSlots edge).symm

end
end NatCubical.Glue.Sections.SignatureNativeTorusReedyMotionDisplayReadback
