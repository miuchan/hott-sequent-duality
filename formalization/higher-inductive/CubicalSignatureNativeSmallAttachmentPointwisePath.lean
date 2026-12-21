import CubicalSignatureNativeSmallAttachmentHomotopy
import CubicalSignatureNativeStationaryPathKan

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentPointwisePath

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativeStationaryPathKan (pointwise constant_preserves evaluate_preserves)
open SignatureNativeSmallAttachmentHomotopy (FixesAttachment)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths}
  (attached : Attachment arity) (X : Model attached)

private abbrev prior := SignatureNativeSmallAttachmentHomotopy.pathModel attached X

/-- Install the pointwise composition on the same small stationary
    path display, retaining the entire original constant name. -/
def model : Model attached :=
  ⟨⟨X.old, pointwise X.family⟩, (prior attached X).name⟩

def constant : Arrow X (model attached X) :=
  let arrow := SignatureNativeSmallAttachmentHomotopy.constantArrow attached X
  ⟨⟨arrow.old, arrow.display.value⟩, arrow.reads⟩

def evaluate (side : Bool) : Arrow (model attached X) X :=
  let arrow := SignatureNativeSmallAttachmentHomotopy.endpointArrow attached X side
  ⟨⟨arrow.old, arrow.display.value⟩, arrow.reads⟩

theorem evaluate_marked (side : Bool) : Marked attached (evaluate attached X side) :=
  SignatureNativeSmallAttachmentHomotopy.endpointMarked attached X side

theorem split (side : Bool) : Arrow.thenDo (constant attached X) (evaluate attached X side) = Arrow.id X :=
  Arrow.ext (P.models.id_then _) (SignatureNativeCheckedLoopHomotopy.constant_evaluate X.family side)

private theorem transport_preserves {E F Q : Context.{u}} {a : Map E Q} {b : Map F Q}
    {kanA : Kan Cofibrations.original a} {kanB : Kan Cofibrations.original b}
    {change : Map Q Q} (move : FamilyMap a b change) (same : change = Map.identityMap Q)
    (idMove : FamilyMap a b (Map.identityMap Q)) (value : move.value = idMove.value)
    (preserves : idMove.Preserves kanA kanB) : move.Preserves kanA kanB := by
  cases same
  have exact : move = idMove := FamilyMap.equal_of_value_eq fun point =>
    congrArg (fun map => map.apply point) value
  cases exact
  intro d box allowed
  exact preserves box allowed

theorem constant_kan : (constant attached X).display.value.Preserves X.family.kan (model attached X).family.kan :=
  transport_preserves (constant attached X).display.value (arity.change_id X.old)
    (SignatureNativeCheckedLoopHomotopy.constantFamily X.family) rfl (constant_preserves X.family)

theorem evaluate_kan (side : Bool) : (evaluate attached X side).display.value.Preserves
    (model attached X).family.kan X.family.kan :=
  transport_preserves (evaluate attached X side).display.value (arity.change_id X.old)
    (SignatureNativeCheckedLoopHomotopy.evaluateFamily X.family side) rfl (evaluate_preserves X.family side)

variable {Y : Model attached} (base : P.models.Hom Y.old X.old)
  (line : RelativeMapHomotopy (Y.project.thenMap (arity.change base)) X.project)
  (fixed : FixesAttachment attached X base line)

/-- A stationary named relative map path reads as a strict arrow into
    the new pointwise path display. -/
def witness : Arrow Y (model attached X) :=
  let arrow := SignatureNativeSmallAttachmentHomotopy.witness attached X base line fixed
  ⟨⟨arrow.old, arrow.display.value⟩, arrow.reads⟩

theorem witness_evaluate (side : Bool) (arrow : Arrow Y X) (earlier : arrow.old = base)
    (reads : arrow.value = (line.atEnd side).value) :
    Arrow.thenDo (witness attached X base line fixed) (evaluate attached X side) = arrow :=
  Arrow.ext ((P.models.then_id base).trans earlier.symm)
    ((SignatureNativeSmallAttachmentHomotopy.witness_evaluate attached X base line fixed side).trans reads.symm)

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentPointwisePath
