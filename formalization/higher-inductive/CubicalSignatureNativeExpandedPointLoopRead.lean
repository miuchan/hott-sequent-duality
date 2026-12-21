import CubicalSignatureNativeExpandedPointLoopWrite

namespace NatCubical.Glue.Sections.SignatureNativeExpandedPointLoopRead

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeEmptySeedContinuationExample (head)
open SignatureNativeExpandedAttachmentDownstream (Reflexive selectedMember)
open SignatureNativeExpandedAttachmentLoop (RawLoop toLoop)
open SignatureNativeExpandedPointLoopWrite (native circle geometric support write chosenPoint backCircle nameLoop write_exact)
open SignatureNativeExpandedPointDisplay (code out out_over back_out selected_point)
open SignatureNativeExpandedPointModel (Pointed point)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativePrefixLoopAttachment (Loop vertex)
open SignatureNativeGuardedCellCorners (onePoint)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section
set_option maxHeartbeats 1000000

variable {B : Context.{u}} (P : Prefix B) (host : Host.{u}) (reflexive : Reflexive host)

private abbrev checked := head P host
private abbrev Names (X : Pointed P host) := RawLoop (checked P host) reflexive X

/-- Read an entire named loop in the original chosen point display. -/
def readName (X : Pointed P host) (l : Names P host reflexive X) :
    FamilyMap ((circle P).project X.old) X.project (Map.identityMap _) where
  value := l.val.name.value.thenMap (out P host X)
  over probe := (congrArg (fun map => map.apply (l.val.name.value.apply probe)) (out_over P host X)).trans (l.val.name.over probe)

def readAt (X : Pointed P host) (l : Names P host reflexive X) : (geometric P).Obj :=
  ⟨X.display, readName P host reflexive X l⟩

private abbrev named (Y : (native P host reflexive).models.Obj) := toLoop (checked P host) reflexive (support P host) Y

/-- The actual installed proof reads in the literal cubical circle. -/
def read (Y : (native P host reflexive).models.Obj) : (geometric P).Obj :=
  readAt P host reflexive Y.old (named P host reflexive Y)

theorem readAt_point (X : Pointed P host) (l : Names P host reflexive X) :
    (vertex onePoint.{u+1}).thenMap (readAt P host reflexive X l).name.value = (point P host X).value :=
  (congrArg (fun m => m.thenMap (out P host X)) (l.val.name_point.trans l.property)).trans
    (selected_point P host reflexive X)

/-- The circle's vertex reads the actual earlier constructor. -/
theorem read_point (Y : (native P host reflexive).models.Obj) :
    (vertex onePoint.{u+1}).thenMap (read P host reflexive Y).name.value = (point P host Y.old).value :=
  readAt_point P host reflexive Y.old (named P host reflexive Y)

private theorem reads_back (M : (geometric P).Obj) :
    readAt P host reflexive (chosenPoint P host M) (nameLoop P host reflexive M) = M := by
  let X := chosenPoint P host M
  let fold := readName P host reflexive X (nameLoop P host reflexive M)
  have value : fold.value = M.name.value :=
    (congrArg (fun packet => packet.value.thenMap (out P host X)) (Loop.name_read (backCircle P host M))).trans
      (congrArg M.name.value.thenMap (back_out P host X))
  change Model.mk M.display fold = M
  have same : fold = M.name := FamilyMap.equal_of_value_eq fun {_} probe =>
    congrArg (fun map => map.apply probe) value
  exact (congrArg (Model.mk M.display) same).trans (by cases M; rfl)

/-- Whole native readback preserves the original circle display and
    its precise folding map on every probe. -/
theorem read_write (M : (geometric P).Obj) : read P host reflexive (write P host reflexive M) = M := by
  let X := chosenPoint P host M
  have exact := write_exact P host reflexive M
  have comparison := congrArg (readAt P host reflexive X) exact
  exact comparison.trans (reads_back P host reflexive M)

end
end NatCubical.Glue.Sections.SignatureNativeExpandedPointLoopRead
