import CubicalSignatureCocycleNerveInitiality
import CubicalSignatureNativeExpandedPointLoopInitiality
import CubicalSignatureNativeSmallAttachmentHypercovers

namespace NatCubical.Glue.Sections.SignatureNativeExpandedPointLoopRoofTransfer

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host)
open SignatureNativeCheckedGuardedTelescope (Stage)
open SignatureNativeExpandedAttachmentDownstream (Reflexive)
open SignatureNativeExpandedPointLoopWrite (native circle)
open SignatureNativeExpandedPointLoopEquivalence (equivalence realize_marks)
open SignatureNativeExpandedPointLoopGeometry (read_marks)
open SignatureNativeExpandedPointLoopRead (read_write)
open SignatureNativeSmallAttachmentModels (Marked)
open SignatureCocycleNerveInitiality (InitialAt transfer)

universe u

noncomputable section

variable {B : Context.{u}} (stage : Stage (B := B)) (host : Host.{u}) (reflexive : Reflexive host)

private abbrev raw := SignatureNativeExpandedRawCircleInitiality.model stage.old stage.center
private abbrev checked := SignatureNativeExpandedPointLoopInitiality.model stage host reflexive

/-- The comparison of native and literal point–loop models transports
    contractions of their actual marked cocycle nerves. -/
def checkedInitial
    (rawInitial : InitialAt (Marked (circle stage.old)) (raw stage)) :
    InitialAt (native stage.old host reflexive).Marked (checked stage host reflexive) := by
  intro target
  let eqv := equivalence stage.old host reflexive
  have starts : eqv.backward.obj (checked stage host reflexive) = raw stage :=
    read_write stage.old host reflexive (raw stage)
  exact transfer (Marked (circle stage.old)) (native stage.old host reflexive).Marked
    (native stage.old host reflexive).hypercovers eqv.forward eqv.backward
    (fun f marked => (realize_marks stage.old host reflexive f).mpr marked)
    (fun f marked => (read_marks stage.old host reflexive f).mp marked)
    eqv.counit (checked stage host reflexive) target
    ((native stage.old host reflexive).isoMarked (eqv.counitInverse (checked stage host reflexive)))
    (starts.symm ▸ rawInitial (eqv.backward.obj target))

end
end NatCubical.Glue.Sections.SignatureNativeExpandedPointLoopRoofTransfer
