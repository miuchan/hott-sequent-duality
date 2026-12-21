import CubicalSignatureNativeSmallAttachmentThinRoofs
import CubicalSignatureNativeExpandedPointLoopContraction
import CubicalSignatureNativePrefixExternalPiTerminal

namespace NatCubical.Glue.Sections.SignatureNativeExpandedPointLoopThinRoofs

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host)
open SignatureNativeCheckedGuardedTelescope (Stage)
open SignatureNativeExpandedAttachmentDownstream (Reflexive)
open SignatureNativeExpandedRawCircleInitiality (circle)
open SignatureNativeExpandedPointLoopWrite (native)
open SignatureNativeExpandedPointLoopEquivalence (equivalence realize_marks)
open SignatureNativeExpandedPointLoopGeometry (read_marks)
open SignatureNativeExpandedPointLoopRead (read_write)
open SignatureNativeSmallAttachmentModels (Model Marked)
open SignatureNativePrefixMemberIdentityTerminal (SingletonAlong)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedDerivedInitiality (Initial)
open OperationalHypercovers (Cocycle)
open SignatureCocycleNerveInitiality (Contraction transfer)
open BrownDenominators (ContractedFibres UniformFillers)

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {B : Context.{u}} (stage : Stage (B := B)) (host : Host.{u}) (reflexive : Reflexive host)

private abbrev checked := native stage.old host reflexive
private abbrev source := SignatureNativeExpandedPointLoopInitiality.model stage host reflexive
private abbrev reading := (equivalence stage.old host reflexive).backward

private theorem source_old : ((reading stage host reflexive).obj (source stage host reflexive)).old = stage.center :=
  congrArg Model.old (read_write stage.old host reflexive (SignatureNativeExpandedRawCircleInitiality.model stage.old stage.center))

private def transferRaw (target : (checked stage host reflexive).models.Obj)
    (raw : Contraction (SignatureNativeSmallAttachmentThinRoofs.Roofs (circle stage.old)
      ((reading stage host reflexive).obj (source stage host reflexive)) ((reading stage host reflexive).obj target))) :
    Contraction (Cocycle.category (D := (checked stage host reflexive).models) (checked stage host reflexive).Marked
      (source stage host reflexive) target) := by
  let same := equivalence stage.old host reflexive
  let face := checked stage host reflexive
  apply transfer (Marked (circle stage.old)) face.Marked face.hypercovers same.forward same.backward
    (fun arrow marked => (realize_marks stage.old host reflexive arrow).2 marked)
    (fun arrow marked => (read_marks stage.old host reflexive arrow).2 marked)
    same.counit (source stage host reflexive) target
    (face.isoMarked (same.counitInverse (source stage host reflexive)))
  exact raw

variable (earlier : Initial (D := stage.old.models) stage.center) (target : (checked stage host reflexive).models.Obj)

/-- For every singleton target the full marked roof nerve out of the
    original inhabited compiled point–loop model contracts. The checked
    and raw attachment model categories retain the same strict roofs. -/
def contract (singleton : SingletonAlong ((reading stage host reflexive).obj target).project (Map.identityMap _)) :=
  transferRaw stage host reflexive target
    (SignatureNativeSmallAttachmentThinRoofs.contract (circle stage.old) ((reading stage host reflexive).obj (source stage host reflexive))
      ((reading stage host reflexive).obj target) ((source_old stage host reflexive).symm ▸ earlier) singleton)

def contractUniform (uniform : UniformFillers (over := ((reading stage host reflexive).obj target).project) Cofibrations.original) :=
  transferRaw stage host reflexive target
    (SignatureNativeSmallAttachmentThinRoofs.contractUniform (circle stage.old)
      ((reading stage host reflexive).obj (source stage host reflexive)) ((reading stage host reflexive).obj target)
      ((source_old stage host reflexive).symm ▸ earlier) uniform)

def contractFibres (contracted : ContractedFibres ((reading stage host reflexive).obj target).project) :=
  contractUniform stage host reflexive earlier target
    (contracted.toUniformFillers ((reading stage host reflexive).obj target).family.kan)

private abbrev terminalRaw := SignatureNativeSmallAttachmentTerminal.model (circle stage.old)

abbrev terminalTarget : (checked stage host reflexive).models.Obj := (equivalence stage.old host reflexive).forward.obj (terminalRaw stage)

def contractTerminal (earlier : Initial (D := stage.old.models) stage.center) :
    Contraction (Cocycle.category (D := (checked stage host reflexive).models) (checked stage host reflexive).Marked
      (source stage host reflexive) (terminalTarget stage host reflexive)) :=
  contract stage host reflexive earlier (terminalTarget stage host reflexive)
    (cast (congrArg (fun (model : Model (circle stage.old)) => SingletonAlong model.project (Map.identityMap _))
      (read_write stage.old host reflexive (terminalRaw stage)).symm)
      (SignatureNativePrefixExternalPiTerminal.unit (terminalRaw stage).family rfl))

end
end NatCubical.Glue.Sections.SignatureNativeExpandedPointLoopThinRoofs
