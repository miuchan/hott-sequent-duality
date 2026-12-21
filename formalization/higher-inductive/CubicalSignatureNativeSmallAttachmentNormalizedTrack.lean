import CubicalSignatureNativeSmallAttachmentRoofConnector

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentNormalizedTrack

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (Roof Normalization geometricName physical rawName towardRight)
open SignatureNativeJointMappingPathFactorization (forget graph graph_right lowerRequest)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths constant endpoint applyPaths relativeLower)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)} (roof : Roof arity cell (X := X) (Y := Y))
  (move : Normalization arity cell roof)

abbrev stored : Map (physical arity cell roof) (paths Y.total) :=
  (relativeLower Y.project).pullbackForget (lowerRequest roof.right.display.value)

private abbrev source := SignatureNativePrefixRelativeMapSpaces.Product cell (arity.space roof.apex.old)

/-- The whole right path recorded during normalization, with its path
    parameter and its normalization parameter both retained. -/
def sweep : Map (source arity cell roof) (paths (paths Y.total)) where
  apply point := (stored arity cell roof).apply (move.line point)
  natural point sub := ((stored arity cell roof).natural (move.line point) sub.lift).trans
    (congrArg (stored arity cell roof).apply (move.natural point sub))

theorem sweep_at (side : Bool) :
    (sweep arity cell roof move).thenMap (endpoint (paths Y.total) side) =
      (move.atEnd side).value.thenMap (stored arity cell roof) :=
  Map.equal_of_apply_eq fun point => (stored arity cell roof).natural (move.line point) (CubeSub.close side)

variable (starts : (move.atEnd false).value = geometricName arity cell roof)

include starts in
/-- Before normalization the stored path is constant at the actual
    right image of the original whole name. -/
theorem sweep_graph :
    (sweep arity cell roof move).thenMap (endpoint (paths Y.total) false) =
      ((rawName arity cell roof.apex).thenMap roof.right.value).thenMap (constant Y.total) :=
  (sweep_at arity cell roof move false).trans (congrArg (fun name => name.thenMap (stored arity cell roof)) starts)

/-- The upper endpoint of the stored path stays fixed throughout the
    normalization, as a whole named cube. -/
theorem sweep_upper :
    (sweep arity cell roof move).thenMap (applyPaths (endpoint Y.total true)) =
      ((rawName arity cell roof.apex).thenMap roof.right.value).thenMap (constant Y.total) := by
  apply Map.equal_of_apply_eq
  intro d point
  have read := congrArg (fun pair => pair.val.1.val.1) (move.lineAt point)
  have graphRead := congrArg (fun map : Map roof.apex.total Y.total => map.apply ((rawName arity cell roof.apex).apply point))
    (graph_right roof.right.display.value)
  exact read.trans (congrArg (fun value => Y.total.restrict value CubeSub.weaken) graphRead)

/-- The remaining face is precisely the normalization projected to the
    original apex and then sent along its literal right leg. -/
theorem sweep_lower :
    (sweep arity cell roof move).thenMap (applyPaths (endpoint Y.total false)) =
      (⟨move.line, move.natural⟩ : Map (source arity cell roof) (paths (physical arity cell roof))).thenMap
        (applyPaths ((forget roof.right.display.value).thenMap roof.right.value)) :=
  Map.equal_of_apply_eq fun point => congrArg (fun request => request.val.1) (move.line point).property

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentNormalizedTrack
