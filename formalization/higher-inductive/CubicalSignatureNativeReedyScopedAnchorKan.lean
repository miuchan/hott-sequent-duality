import CubicalSignatureNativeReedyScopedRoofOperations
import CubicalSignatureNativeReedyOriginalAnchorChart

namespace NatCubical.Glue.Sections.SignatureNativeReedyScopedAnchorKan

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeRoofExteriorProfiles (category index move carriers profiles requests)
open SignatureNativeRelativeReedyReplacement (Entry predecessorShape freeRelative)
open SignatureNativeReedyRoofBoundaryKan (start complete)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownOutgoingMatchingKan (Assoc)
open BrownBoundaryAnchor (Cone)
open CubicalMaps (Iso)

universe u v

noncomputable section

private theorem transportedKan_eq_lift {Rows : Sort v} {Q : Context.{u}}
    {carrier : Rows → Context.{u}} (over : ∀ row, Map (carrier row) Q)
    {first next : Rows} (same : first = next) (chosen : Kan Cofibrations.original (over next))
    (family : FamilyMap (over first) (over next) (Map.identityMap Q)) (lift : family.Lift)
    (identityRead : HEq family.value (Map.identityMap (carrier next))) :
    (same.symm ▸ chosen : Kan Cofibrations.original (over first)) = lift.liftKan chosen := by
  subst first
  have h : family = FamilyMap.identityFamily (over next) := by
    cases family
    cases identityRead
    rfl
  subst family
  apply lift.liftKan_unique
  intro d box allowed
  rfl

private def readIso {E F : Context.{u}} (same : E = F) : Iso E F := by
  cases same
  exact ⟨Map.identityMap E, Map.identityMap E, fun _ => rfl, fun _ => rfl⟩

private theorem readIso_identity {E F : Context.{u}} (same : E = F) :
    HEq (readIso same).forward (Map.identityMap F) := by
  cases same
  rfl

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}
  (shape : BrownDiagramMatching.Shape (category arity cell X Y)) (assoc : Assoc shape) (cut extra : Nat)
  (bound : ∀ i, shape.rank i < cut+extra)
  {i : shape.Node} (cone : Cone (predecessorShape (complete arity cell shape cut extra) assoc (Nat.le_of_lt (bound i))) cut)

/-- The scoped operation at a held anchor equals the readback choice transported through
    the augmentation chart. This identifies the Kan operation on every box. -/
theorem anchored_parameterKan :
    SignatureNativeReedyScopedRoofOperations.parameterKan arity cell shape assoc cut extra bound i (.anchored cone) =
      SignatureNativeReedyOriginalAnchorChart.kan arity cell shape assoc cut extra bound cone := by
  let carrier := fun row : Entry shape (carriers arity cell X Y) (profiles arity cell X Y)
      (requests arity cell X Y) cone.anchor.1 =>
    row.over.pullback (move arity cell (shape.arrow cone.anchor.2))
  let over := fun row : Entry shape (carriers arity cell X Y) (profiles arity cell X Y)
      (requests arity cell X Y) cone.anchor.1 =>
    (row.over.pullbackProjection (move arity cell (shape.arrow cone.anchor.2))).thenMap (index arity cell (shape.sort i))
  let completed := (complete arity cell shape cut extra).entry cone.anchor.1 (bound cone.anchor.1)
  let original := (start arity cell shape cut).entry cone.anchor.1 cone.present
  have same : completed = original :=
    SignatureNativeReedyBoundaryCompletion.boundary_entry freeRelative (start arity cell shape cut) extra
      cone.anchor.1 cone.present
  let chosen := SignatureNativeRoofProfileBaseChange.chosen arity cell (shape.arrow cone.anchor.2)
  let family := SignatureNativeReedyOriginalAnchorChart.family arity cell shape assoc cut extra bound cone
  let lift := SignatureNativeReedyOriginalAnchorChart.lift arity cell shape assoc cut extra bound cone
  change (same.symm ▸ chosen : Kan Cofibrations.original (over completed)) = lift.liftKan chosen
  have identityRead : HEq family.value (Map.identityMap (carrier original)) := by
    change HEq (readIso (congrArg carrier same)).forward (Map.identityMap _)
    exact readIso_identity (congrArg carrier same)
  exact transportedKan_eq_lift over same chosen family lift identityRead

/-- The anchored chart preserves the exact scoped parameter operation. -/
theorem anchored_preserves : (SignatureNativeReedyOriginalAnchorChart.family arity cell shape assoc cut extra bound cone).Preserves
    (SignatureNativeReedyScopedRoofOperations.parameterKan arity cell shape assoc cut extra bound i (.anchored cone))
    (SignatureNativeRoofProfileBaseChange.chosen arity cell (shape.arrow cone.anchor.2)) := by
  rw [anchored_parameterKan arity cell shape assoc cut extra bound cone]
  exact SignatureNativeReedyOriginalAnchorChart.preserves arity cell shape assoc cut extra bound cone

end
end NatCubical.Glue.Sections.SignatureNativeReedyScopedAnchorKan
