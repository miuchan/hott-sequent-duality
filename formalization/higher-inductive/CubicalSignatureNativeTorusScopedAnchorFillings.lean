import CubicalSignatureNativeScopedReedyAnchorFilling
import CubicalSignatureNativeCheckedTorusGeometricHornRequests
import CubicalSignatureNativeTorusScopedAnchorRequest

namespace NatCubical.Glue.Sections.SignatureNativeTorusScopedAnchorFillings

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles (category)
open SignatureNativeReedyRoofBoundaryKan (complete)
open SignatureNativeRelativeReedyReplacement (predecessorShape)
open SignatureNativeReedyAugmentedBoundaryReads (originalAnchor)
open SignatureNativeReedyScopedRoofOperations (parameter parameterKan)
open SignatureNativeScopedReedyAnchorFilling (moveAt anchored_filling kept_filling)
open SignatureNativeCheckedTorusSelectedName (ChecksJ)
open SignatureNativeCheckedTorusGeometricHornRequests (request allowed checked selected_filling)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownOutgoingMatchingKan (Assoc)
open BrownBoundaryAnchor (Cone)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

private abbrev attached := attachment site.input Globular

private theorem at_original_request {A B : Model (attached site)} (arrow : Arrow A B)
    (source : ChecksJ site host converts A) (target : ChecksJ site host converts B) (order : Bool)
    {d : Nat} (point : (checked site host converts A).scope.total.At d)
    (box : Box A.project ((d+1)+1)) (ok : Cofibrations.original.allows box.extent)
    (reads : box = request site host converts A order point) :
    arrow.value.apply (A.family.kan.cchmFilling.fill box ok) =
      B.family.kan.cchmFilling.fill (arrow.display.value.mapBox box) ok := by
  let keep := allowed site host converts A order point
  exact (congrArg arrow.value.apply (A.family.kan.cchmFilling.fill_equal reads ok keep)).trans
    ((selected_filling site host converts arrow source target order point).trans
      (B.family.kan.cchmFilling.fill_equal (congrArg arrow.display.value.mapBox reads.symm) keep ok))

variable {X Y : Model (attached site)}
  (shape : BrownDiagramMatching.Shape (category site.input Globular X Y)) (assoc : Assoc shape) (cut extra : Nat)
  (bound : ∀ i, shape.rank i < cut+extra) {i j : shape.Node} (edge : shape.Edge i j)

variable (first : Cone (predecessorShape (complete site.input Globular shape cut extra) assoc (Nat.le_of_lt (bound i))) cut)

variable (checkFirst : ChecksJ site host converts (shape.sort first.anchor.1).apex)
  (order : Bool) {d : Nat} (point : (checked site host converts (shape.sort first.anchor.1).apex).scope.total.At d)
  (box : Box (parameter site.input Globular shape assoc cut extra bound i (.anchored first)) ((d+1)+1))
  (ok : Cofibrations.original.allows box.extent)
  (reads : (SignatureNativeTorusScopedAnchorRequest.anchorCoordinate site.input Globular shape assoc cut extra bound first).mapBox box = request site host converts (shape.sort first.anchor.1).apex order point)


/-- A projected original checked request gives the whole scoped filler
    equation between two anchored scopes. -/
abbrev anchored {next : Cone (predecessorShape (complete site.input Globular shape cut extra)
      assoc (Nat.le_of_lt (bound j))) cut}
    (checkNext : ChecksJ site host converts (shape.sort next.anchor.1).apex) :=
  anchored_filling site.input Globular shape assoc cut extra bound edge first next box ok
    (at_original_request site host converts
      (originalAnchor (complete site.input Globular shape cut extra) assoc bound cut first next edge).value
      checkFirst checkNext order point _ ok reads)

/-- A projected original checked request gives the whole scoped filler
    equation into a literally retained boundary scope. -/
abbrev kept (hit : shape.rank j < cut) (checkNext : ChecksJ site host converts (shape.sort j).apex) :=
  kept_filling site.input Globular shape assoc cut extra bound edge first hit box ok
    (at_original_request site host converts
      (SignatureNativeReedyOriginalAnchorChart.originalToKept site.input Globular shape assoc cut extra bound first edge hit).value
      checkFirst checkNext order point _ ok reads)

end
end NatCubical.Glue.Sections.SignatureNativeTorusScopedAnchorFillings
