import CubicalSignatureNativeTorusScopedAnchorRequest
import CubicalSignatureNativeCheckedTorusGeometricHornRequests

namespace NatCubical.Glue.Sections.SignatureNativeTorusScopedAnchorRequest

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
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase)
open SignatureNativeScopedReedyRoofRendering (roof)
open SignatureNativeTorusScopedAnchoredSeed (refinement)
open SignatureNativeCheckedTorusGeometricHornRequests (checked request request_map)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownOutgoingMatchingKan (Assoc)
open BrownBoundaryAnchor (Cone)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

universe u
noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)
  {X Y : Model (attachment site.input Globular.{u})}
  (shape : BrownDiagramMatching.Shape (category site.input Globular.{u} X Y)) (assoc : Assoc shape) (cut extra : Nat)
  (thin : ∀ {a b : shape.Node}, Subsingleton (shape.Edge a b))
  (bound : ∀ i, shape.rank i < cut+extra)
  (coverage : ∀ i, cut ≤ shape.rank i → BoundaryCase site.input Globular.{u} shape assoc cut extra i (bound i))
  (smallArity : ∀ old : P.models.Obj, Small.{u} (site.input.space old))
  (smallSlots : ∀ i, SmallAt.{u} (Σ j, shape.Edge i j))
  {i : shape.Node}
  (cone : Cone (predecessorShape (complete site.input Globular.{u} shape cut extra) assoc (Nat.le_of_lt (bound i))) cut)

private abbrev completed := roof site.input Globular.{u} shape assoc cut extra (@thin) bound coverage smallArity smallSlots i
private abbrev refineArrow : Arrow (completed site shape assoc cut extra (@thin) bound coverage smallArity smallSlots (i := i)).apex
    (shape.sort cone.anchor.1).apex :=
  (refinement site.input Globular.{u} shape assoc cut extra (@thin) bound coverage smallArity smallSlots cone).value

variable (order : Bool) {d : Nat} (point :
  (checked site host converts (completed site shape assoc cut extra (@thin) bound coverage smallArity smallSlots (i := i)).apex).scope.total.At d)

private abbrev atRequest := request site host converts
  (completed site shape assoc cut extra (@thin) bound coverage smallArity smallSlots (i := i)).apex order point

private abbrev image := @request_map K P scope site host (@converts)
  (completed site shape assoc cut extra (@thin) bound coverage smallArity smallSlots (i := i)).apex
  (shape.sort cone.anchor.1).apex (refineArrow site shape assoc cut extra (@thin) bound coverage smallArity smallSlots cone) order d point

/-- The decoded original geometric request maps to the literal original
    anchor request through its whole scoped anchor family. -/
abbrev anchor_request_image := Eq.trans
  (decoded_anchor_box site.input Globular.{u} shape assoc cut extra (@thin) bound coverage smallArity smallSlots cone
    (atRequest site host converts shape assoc cut extra (@thin) bound coverage smallArity smallSlots order point)).symm
  (image site host converts shape assoc cut extra (@thin) bound coverage smallArity smallSlots cone order point)

/-- Project the actual reified request first to its augmented parameter
    and then to the held original anchor, keeping that exact box. -/
abbrev parameter_request_image := Eq.trans
  (anchor_box site.input Globular.{u} shape assoc cut extra (@thin) bound coverage smallArity smallSlots cone
    (atRequest site host converts shape assoc cut extra (@thin) bound coverage smallArity smallSlots order point))
  (image site host converts shape assoc cut extra (@thin) bound coverage smallArity smallSlots cone order point)

end
end NatCubical.Glue.Sections.SignatureNativeTorusScopedAnchorRequest
