import CubicalSignatureNativeExpandedAttachmentLoop
import CubicalSignatureNativeExpandedPointDisplay
import CubicalSignatureNativeCheckedLoopAttachmentModels

namespace NatCubical.Glue.Sections.SignatureNativeExpandedPointLoopWrite

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeEmptySeedContinuationExample (head site)
open SignatureNativeExpandedAttachmentDownstream (Reflexive selectedMember)
open SignatureNativeExpandedAttachmentIdentity (next)
open SignatureNativeExpandedPointDisplay (code out back natural out_over out_back back_over back_out selected_point)
open SignatureNativeExpandedPointModel (Pointed point pointRule fromPoint from_reads preserves_iff)
open SignatureNativeExpandedAttachmentLoop (fromLoop toLoop to_from)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativePrefixLoopAttachment (Loop mapAlong mapAlong_point vertex)
open SignatureNativeGuardedCellCorners (onePoint)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

private theorem restore_name {A E F : Context.{u}} {over : Map F A}
    (raw : FamilyMap (SignatureNativePrefixLoopAttachment.projection A) over (Map.identityMap A))
    {keeps : Loop over → Prop} (name : { l // keeps l }) (isNamed : keeps (Loop.read raw))
    (exact : name = ⟨Loop.read raw, isNamed⟩)
    (ambient : Map F E) (before : Map (SignatureNativePrefixLoopAttachment.attachment A) E)
    (reads : raw.value.thenMap ambient = before) :
    name.val.name.value.thenMap ambient = before :=
  (congrArg (fun l : { l // keeps l } => l.val.name.value.thenMap ambient) exact).trans
    ((congrArg (fun l => l.value.thenMap ambient) (Loop.name_read raw)).trans reads)

variable {B : Context.{u}} (P : Prefix B) (host : Host.{u}) (reflexive : Reflexive host)

private abbrev checked := head P host
def support : P.Supported (checked P host).result := P.generated_supported (site P).generated

abbrev native := next (checked P host) reflexive (support P host)
abbrev circle := SignatureNativeCheckedLoopAttachmentModels.attached (site P)
abbrev geometric := category (circle P)

variable (M : (geometric P).Obj)

abbrev chosenPoint := fromPoint P host M.display
  ⟨(Loop.read M.name).point, fun probe => congrArg (fun map => map.apply probe) (Loop.read M.name).pointOver⟩

def backCircle : FamilyMap ((circle P).project M.old)
    ((code P host).endpoint.family (chosenPoint P host M)).family.projection (Map.identityMap _) where
  value := M.name.value.thenMap (back P host (chosenPoint P host M))
  over probe := (congrArg (fun map => map.apply (M.name.value.apply probe)) (back_over P host (chosenPoint P host M))).trans
    (M.name.over probe)

private theorem back_point :
    (Loop.read (backCircle P host M)).point =
      (selectedMember (checked P host) reflexive).value.map (chosenPoint P host M) := by
  let X := chosenPoint P host M
  let member := (selectedMember (checked P host) reflexive).value.map X
  have earlier : (point P host X).value = (Loop.read M.name).point := rfl
  have later : member.thenMap (out P host X) = (point P host X).value := selected_point P host reflexive X
  exact (congrArg (fun map => map.thenMap (back P host X)) (earlier.symm.trans later.symm)).trans
    (congrArg member.thenMap (out_back P host X))

def nameLoop : SignatureNativeExpandedAttachmentLoop.RawLoop (checked P host) reflexive (chosenPoint P host M) :=
  ⟨Loop.read (backCircle P host M), back_point P host reflexive M⟩

/-- Every complete small circle attachment gives an actual checked
    model of the unannotated identity continuation over the empty-code point. -/
def write : (native P host reflexive).models.Obj :=
  fromLoop (checked P host) reflexive (chosenPoint P host M) (support P host) (nameLoop P host reflexive M)


theorem write_exact :
    toLoop (checked P host) reflexive (support P host) (write P host reflexive M) = nameLoop P host reflexive M :=
  to_from (checked P host) reflexive (support P host) (nameLoop P host reflexive M)

private theorem restore_ambient :
    (backCircle P host M).value.thenMap (out P host (chosenPoint P host M)) = M.name.value :=
  congrArg M.name.value.thenMap (back_out P host (chosenPoint P host M))

set_option maxHeartbeats 2300000 in
theorem writes_name :
    ((toLoop (checked P host) reflexive (support P host) (write P host reflexive M)).val.name.value).thenMap
      (out P host (chosenPoint P host M)) = M.name.value :=
  @restore_name onePoint.{u+1} M.total
    ((code P host).endpoint.family (chosenPoint P host M)).family.total
    ((code P host).endpoint.family (chosenPoint P host M)).family.projection (backCircle P host M)
    (fun l => l.point = (selectedMember (checked P host) reflexive).value.map (chosenPoint P host M))
    (toLoop (checked P host) reflexive (support P host) (write P host reflexive M))
    (back_point P host reflexive M) (write_exact P host reflexive M)
    (out P host (chosenPoint P host M)) M.name.value (restore_ambient P host M)

end
end NatCubical.Glue.Sections.SignatureNativeExpandedPointLoopWrite
