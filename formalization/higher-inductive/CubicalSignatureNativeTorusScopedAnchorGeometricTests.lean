import CubicalSignatureNativeTorusScopedAnchorFillings
import CubicalSignatureNativeTorusScopedAnchorGeometricRequest

namespace NatCubical.Glue.Sections.SignatureNativeTorusScopedAnchorGeometricTests

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles (category)
open SignatureNativeReedyRoofBoundaryKan (complete)
open SignatureNativeRelativeReedyReplacement (predecessorShape)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase)
open SignatureNativeScopedReedyRoofRendering (roof)
open SignatureNativeTorusScopedAnchoredSeed (refinement)
open SignatureNativeTorusScopedAnchorRequest (parameterBox parameter_request_image)
open SignatureNativeCheckedTorusSelectedName (ChecksJ)
open SignatureNativeCheckedTorusGeometricHornRequests (checked request allowed baseChange)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownOutgoingMatchingKan (Assoc)
open BrownBoundaryAnchor (Cone)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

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
  {i j : shape.Node} (edge : shape.Edge i j)
  (first : Cone (predecessorShape (complete site.input Globular.{u} shape cut extra) assoc (Nat.le_of_lt (bound i))) cut)

private abbrev completed := roof site.input Globular.{u} shape assoc cut extra (@thin) bound coverage smallArity smallSlots i

local notation "Completed" => completed site shape assoc cut extra (@thin) bound coverage smallArity smallSlots (i := i)
local notation "Refine" => (refinement site.input Globular shape assoc cut extra (@thin) bound coverage smallArity smallSlots first).value

variable (checkFirst : ChecksJ site host converts (shape.sort first.anchor.1).apex)
  (order : Bool) {d : Nat} (point : (checked site host converts (completed site shape assoc cut extra (@thin) bound coverage smallArity smallSlots (i := i)).apex).scope.total.At d)

local notation "Input" => request site host converts (Completed).apex order point
local notation "AnchorPoint" => (baseChange site host converts Refine).apply point
local notation "ParamBox" => parameterBox site.input Globular shape assoc cut extra (@thin) bound coverage smallArity smallSlots first Input
local notation "Ok" => allowed site host converts (Completed).apex order point
local notation "Move" => SignatureNativeScopedReedyAnchorFilling.moveAt site.input Globular shape assoc cut extra bound edge
local notation "Chosen" => SignatureNativeReedyScopedRoofOperations.parameterKan site.input Globular shape assoc cut extra bound
local notation "Reads" => parameter_request_image site host converts shape assoc cut extra (@thin) bound coverage
  smallArity smallSlots first order point

include checkFirst point in
/-- Between two anchored scopes the literal physical checked request
    gives the whole augmented filler equality. -/
theorem anchored {next : Cone (predecessorShape (complete site.input Globular.{u} shape cut extra) assoc
    (Nat.le_of_lt (bound j))) cut} (checks : ChecksJ site host converts (shape.sort next.anchor.1).apex) :
    (Move (.anchored first) (.anchored next)).value.apply ((Chosen i (.anchored first)).cchmFilling.fill ParamBox Ok) =
      (Chosen j (.anchored next)).cchmFilling.fill ((Move (.anchored first) (.anchored next)).mapBox ParamBox) Ok :=
  @SignatureNativeTorusScopedAnchorFillings.anchored K P scope site host (@converts) X Y shape assoc cut extra bound i j edge first
    checkFirst order d AnchorPoint ParamBox Ok Reads next checks

include checkFirst point in
/-- Into a retained scope the literal physical checked request gives the
    whole augmented filler equality for its original chosen operation. -/
theorem kept (hit : shape.rank j < cut) (checks : ChecksJ site host converts (shape.sort j).apex) :
    (Move (.anchored first) (.kept hit)).value.apply ((Chosen i (.anchored first)).cchmFilling.fill ParamBox Ok) =
      (Chosen j (.kept hit)).cchmFilling.fill ((Move (.anchored first) (.kept hit)).mapBox ParamBox) Ok :=
  @SignatureNativeTorusScopedAnchorFillings.kept K P scope site host (@converts) X Y shape assoc cut extra bound i j edge first
    checkFirst order d AnchorPoint ParamBox Ok Reads hit checks

end
end NatCubical.Glue.Sections.SignatureNativeTorusScopedAnchorGeometricTests
