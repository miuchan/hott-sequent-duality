import CubicalSignatureNativeMarkedSpanTargetChange
import CubicalSignatureNativeUnrestrictedSpanArrowLifts

namespace NatCubical.Glue.Sections.SignatureNativeCoarseSpanReindexTargetMark

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativeVaryingReedySpans (JointSpan)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills)
open SignatureNativeUnrestrictedSpanArrowLifts (arrows reindex reindex_earlier toTarget)
open SignatureNativeJointSpanMatching (JointMarked)
open SignatureNativeMarkedSpanTargetChange (jointMarkedOfJointTarget)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S)
  (fills : RelativeEndpointFills ends)
  {a b : (arrows ends).Obj} (move : (arrows ends).Hom a b)

private abbrev spans := SignatureNativeVaryingReedySpans.category ends

/-- The actual functorial mixed reindexing preserves the stronger matching
    mark on a moving target when the original source square is identity. -/
theorem jointMarked (same : a.source = b.source) (identity : HEq move.source ((spans ends).id a.source))
    (marked : JointMarked move.target) : JointMarked ((reindex ends fills).map move) := by
  rcases a with ⟨aSource, aTarget, aValue, aWeak⟩
  rcases b with ⟨bSource, bTarget, bValue, bWeak⟩
  change aSource = bSource at same
  subst bSource
  have sourceId : move.source = (spans ends).id aSource := eq_of_heq identity
  have oldId : ((reindex ends fills).map move).middle.old = P.models.id aSource.span.middle.old :=
    (reindex_earlier ends fills move).trans (congrArg (fun f => f.middle.old) sourceId)
  have sides : P.models.thenDo aValue.middle.old move.target.middle.old =
      P.models.thenDo (P.models.id aSource.span.middle.old) bValue.middle.old :=
    (congrArg (fun arrow : (spans ends).Hom aSource bTarget => arrow.middle.old) move.commutes).trans
      (congrArg (fun old => P.models.thenDo old bValue.middle.old)
        (congrArg (fun f : (spans ends).Hom aSource aSource => f.middle.old) sourceId))
  have changed := (P.models.id_then bValue.middle.old).symm.trans sides.symm
  exact jointMarkedOfJointTarget ends move.target aValue.middle.old bValue.middle.old changed fills aWeak bWeak
    ((reindex ends fills).map move) oldId ((toTarget ends fills).natural move) marked

end
end NatCubical.Glue.Sections.SignatureNativeCoarseSpanReindexTargetMark
