import CubicalSignatureNativeExpandedPointLoopInitiality
import CubicalSignatureNativeSmallAttachmentSectionChoices

namespace NatCubical.Glue.Sections.SignatureNativeExpandedPointLoopSectionChoices

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host)
open SignatureNativeCheckedGuardedTelescope (Stage)
open SignatureNativeExpandedAttachmentDownstream (Reflexive)
open SignatureNativeExpandedPointLoopWrite (native circle)
open SignatureNativeExpandedPointLoopRead (read)
open SignatureNativeExpandedPointLoopGeometry (readArrow writeArrow read_writeArrow write_readArrow read_marks)
open SignatureNativeExpandedRawCircleInitiality (model)
open SignatureNativeEmptySeedContinuationExample (site)
open SignatureNativeCheckedLoopKanCompletion (raw_small)
open SignatureNativeSmallAttachmentModels (Arrow Marked)
open SignatureNativeSmallAttachmentSectionChoices (sections sectionProjection contracted markedSection markedSection_splits)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativeRelativeKanSmallness (Small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedDerivedInitiality (Initial)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators (ContractedFibres)

universe u

noncomputable section
set_option maxHeartbeats 1900000

variable {B : Context.{u}} (stage : Stage (B := B)) (host : Host.{u}) (reflexive : Reflexive host)

private abbrev checked := (native stage.old host reflexive).models
private abbrev free := SignatureNativeExpandedPointLoopInitiality.model stage host reflexive
private abbrev geometry := circle stage.old
private abbrev rawFree := model stage.old stage.center

private abbrev smallBase (_ : stage.old.models.Obj) : Small.{u} onePoint.{u+1} :=
  fun _ => ⟨⟨PUnit.{u+1}, fun _ => PUnit.unit, by rintro ⟨⟩; exact ⟨PUnit.unit, rfl⟩⟩⟩

private abbrev size := raw_small (site stage.old) stage.center (smallBase stage stage.center)

private def changeTarget {X Y Z : SignatureNativeSmallAttachmentModels.Model (geometry stage)} (same : Y = Z)
    (arrow : Arrow X Y) : Arrow X Z := same ▸ arrow

private def changeSource {X Y Z : SignatureNativeSmallAttachmentModels.Model (geometry stage)} (same : X = Y)
    (arrow : Arrow X Z) : Arrow Y Z := same ▸ arrow

private theorem changeTarget_marked {X Y Z : SignatureNativeSmallAttachmentModels.Model (geometry stage)} (same : Y = Z)
    (arrow : Arrow X Y) (marked : Marked (geometry stage) arrow) : Marked (geometry stage) (changeTarget stage same arrow) := by
  cases same
  exact marked

private theorem undo_split {X Y Z : SignatureNativeSmallAttachmentModels.Model (geometry stage)} (same : X = Y)
    (left : Arrow Z X) (right : Arrow Y Z) (split : right.thenDo (changeTarget stage same left) = Arrow.id Y) :
    (changeSource stage same.symm right).thenDo left = Arrow.id X := by
  cases same
  exact split

private abbrev free_reads := SignatureNativeExpandedPointLoopInitiality.reads stage host reflexive

variable {apex : (checked stage host reflexive).Obj} (leg : (checked stage host reflexive).Hom apex (free stage host reflexive))

def rawLeg : Arrow (read stage.old host reflexive apex) (rawFree stage) :=
  changeTarget stage (free_reads stage host reflexive) (readArrow stage.old host reflexive leg)

variable (oldInitial : Initial (D := stage.old.models) stage.center)

private abbrev oldSection := oldInitial.arrow (read stage.old host reflexive apex).old

private theorem oldSplit : stage.old.models.thenDo (oldSection stage host reflexive oldInitial) (rawLeg stage host reflexive leg).old =
    stage.old.models.id stage.center :=
  (oldInitial.unique _ _).trans (oldInitial.unique _ (stage.old.models.id stage.center)).symm

/-- Cubes of sections of the original native left leg, via its exact
readback. The strict initial earlier model fixes the earlier section. -/
abbrev choices := sections (smallBase stage) (size stage) (rawLeg stage host reflexive leg)
  (oldSection stage host reflexive oldInitial) (oldSplit stage host reflexive leg oldInitial)

abbrev projection := sectionProjection (smallBase stage) (size stage) (rawLeg stage host reflexive leg)
  (oldSection stage host reflexive oldInitial) (oldSplit stage host reflexive leg oldInitial)

private theorem raw_marked (marked : (native stage.old host reflexive).Marked leg) : Marked (geometry stage) (rawLeg stage host reflexive leg) :=
  changeTarget_marked stage (free_reads stage host reflexive) _ ((read_marks stage.old host reflexive leg).2 marked)

/-- Every cube degree of original left-leg sections admits the natural
contraction while retaining the whole written point and loop. -/
def contraction (marked : (native stage.old host reflexive).Marked leg) :
    ContractedFibres (projection stage host reflexive leg oldInitial) :=
  contracted (smallBase stage) (size stage) (rawLeg stage host reflexive leg) (oldSection stage host reflexive oldInitial)
    (oldSplit stage host reflexive leg oldInitial) (raw_marked stage host reflexive leg marked)

private abbrev rawSection (marked : (native stage.old host reflexive).Marked leg) :=
  markedSection (smallBase stage) (size stage) (rawLeg stage host reflexive leg) (oldSection stage host reflexive oldInitial)
    (oldSplit stage host reflexive leg oldInitial) (raw_marked stage host reflexive leg marked)

def nativeSection (marked : (native stage.old host reflexive).Marked leg) :
    (checked stage host reflexive).Hom (free stage host reflexive) apex :=
  writeArrow stage.old host reflexive (changeSource stage (free_reads stage host reflexive).symm
    (rawSection stage host reflexive leg oldInitial marked))

theorem nativeSection_splits (marked : (native stage.old host reflexive).Marked leg) :
    (checked stage host reflexive).thenDo (nativeSection stage host reflexive leg oldInitial marked) leg =
      (checked stage host reflexive).id (free stage host reflexive) := by
  let raw := SignatureNativeExpandedPointLoopEquivalence.forget stage.old host reflexive
  let sectionArrow := nativeSection stage host reflexive leg oldInitial marked
  let compose := (checked stage host reflexive).thenDo sectionArrow leg
  let identity := (checked stage host reflexive).id (free stage host reflexive)
  have sectionReads := read_writeArrow stage.old host reflexive (changeSource stage (free_reads stage host reflexive).symm
    (rawSection stage host reflexive leg oldInitial marked))
  have sectionSplits := markedSection_splits (smallBase stage) (size stage) (rawLeg stage host reflexive leg)
    (oldSection stage host reflexive oldInitial) (oldSplit stage host reflexive leg oldInitial)
    (raw_marked stage host reflexive leg marked)
  have exactRaw : raw.map compose = raw.map identity := (raw.map_comp sectionArrow leg).trans
    ((congrArg (fun move => move.thenDo (readArrow stage.old host reflexive leg)) sectionReads).trans
      ((undo_split stage (free_reads stage host reflexive) (readArrow stage.old host reflexive leg)
        (rawSection stage host reflexive leg oldInitial marked) sectionSplits).trans (raw.map_id _).symm))
  exact (write_readArrow stage.old host reflexive compose).symm.trans
    ((congrArg (writeArrow stage.old host reflexive) exactRaw).trans (write_readArrow stage.old host reflexive identity))

end
end NatCubical.Glue.Sections.SignatureNativeExpandedPointLoopSectionChoices
