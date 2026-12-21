import CubicalSignatureNativeAttachmentRoofCompletion
import CubicalSignatureNativeExpandedPointLoopRoofTransfer

namespace NatCubical.Glue.Sections.SignatureNativeExpandedPointLoopDerivedInitiality

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeCheckedGuardedTelescope (Stage)
open SignatureNativeExpandedAttachmentDownstream (Reflexive)
open SignatureNativeExpandedPointLoopWrite (native)
open SignatureNativeExpandedRawCircleInitiality (circle model)
open SignatureNativeEmptySeedContinuationExample (site)
open SignatureNativeCheckedLoopKanCompletion (raw_small)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallAttachmentModels (Marked)
open SignatureCocycleNerveInitiality (InitialAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedDerivedInitiality (Initial)

universe u

noncomputable section

variable {B : Context.{u}} (P : Prefix B)

private theorem smallPoint (_ : P.models.Obj) : Small.{u} onePoint.{u+1} :=
  fun _ => ⟨⟨PUnit.{u+1}, fun _ => PUnit.unit, by rintro ⟨⟩; exact ⟨PUnit.unit, rfl⟩⟩⟩

/-- The actual inhabited completed circle has a contraction of every
    literal marked roof nerve over a strictly initial earlier model. -/
def rawInitial {start : P.models.Obj} (earlier : Initial (D := P.models) start) :
    InitialAt (Marked (circle P)) (model P start) :=
  SignatureNativeAttachmentRoofCompletion.contractCandidate (smallPoint P) earlier (raw_small (site P) start (smallPoint P start))

/-- The full all-degree contraction transports to the original checked
    point and loop, with its actual compiled source and native marks. -/
def checkedInitial (stage : Stage (B := B)) (host : Host.{u}) (reflexive : Reflexive host)
    (earlier : Initial (D := stage.old.models) stage.center) :
    InitialAt (native stage.old host reflexive).Marked (SignatureNativeExpandedPointLoopInitiality.model stage host reflexive) :=
  SignatureNativeExpandedPointLoopRoofTransfer.checkedInitial stage host reflexive (rawInitial stage.old earlier)

end
end NatCubical.Glue.Sections.SignatureNativeExpandedPointLoopDerivedInitiality
