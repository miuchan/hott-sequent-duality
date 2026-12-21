import CubicalSignatureNativeTorusReedyMotionReadback
import CubicalSignatureNativeTorusReedyUpperRoofView

namespace NatCubical.Glue.Sections.SignatureNativeTorusReedyMotionRoofReadback

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeTorusRoofLexicalProfile (Roofs geometric)
open SignatureNativeTorusReedyMotionReadback (lines upper_model)
open SignatureNativeTorusReedyUpperRoofView (shown upper)
open SignatureNativeExteriorStationaryRoof (endModel)
open SignatureNativeReedyStationaryDiagram (vertex ends)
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
set_option maxHeartbeats 1300000

variable (X Y : RecordedModel (@diagram K P scope site host (@converts)))
  (input : Shape (Roofs site (geometric site host converts X) (geometric site host converts Y)))
  (rank : Nat) (bounded : ∀ i, input.rank i < rank)
  (smallArity : ∀ old : P.models.Obj, Small.{u} (site.input.space old))
  (smallSlots : ∀ i, SmallAt.{u} (Σ j, input.Edge i j))

/-- The normalized name motion ends at the exact actual selected apex. -/
theorem apex (i : input.Node) :
    endModel (vertex (lines site host converts X Y input rank bounded smallArity smallSlots) i) true =
      (shown site host converts X Y input rank bounded smallArity smallSlots i).apex :=
  upper_model site host converts X Y input rank bounded smallArity smallSlots i

/-- The upper end of the actual coherent comparison is the entire
    selected recorded roof, rendered over the same original outer legs. -/
theorem roof (i : input.Node) :
    (ends (lines site host converts X Y input rank bounded smallArity smallSlots) true).sort i =
      shown site host converts X Y input rank bounded smallArity smallSlots i :=
  upper site host converts X Y input rank bounded smallArity smallSlots
    (lines site host converts X Y input rank bounded smallArity smallSlots) i
    (apex site host converts X Y input rank bounded smallArity smallSlots i)

end
end NatCubical.Glue.Sections.SignatureNativeTorusReedyMotionRoofReadback
