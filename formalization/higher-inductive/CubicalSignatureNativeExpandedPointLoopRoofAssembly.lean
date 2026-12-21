import CubicalSignatureNativeExpandedPointLoopRoofTransfer
import CubicalSignatureNativeSmallAttachmentRoofAssembly

namespace NatCubical.Glue.Sections.SignatureNativeExpandedPointLoopRoofAssembly

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host)
open SignatureNativeCheckedGuardedTelescope (Stage)
open SignatureNativeExpandedAttachmentDownstream (Reflexive)
open SignatureNativeExpandedPointLoopWrite (native circle geometric)
open SignatureNativeExpandedPointLoopEquivalence (equivalence realize_marks)
open SignatureNativeExpandedPointLoopGeometry (read_marks)
open SignatureNativeExpandedPointLoopRead (read_write)
open SignatureNativeSmallAttachmentModels (Marked)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativeCheckedLoopKanCompletion (raw_small)
open SignatureNativeEmptySeedContinuationExample (site)
open SignatureNativeSmallAttachmentRoofAssembly (comparisons evaluateNerve)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedDerivedInitiality (Initial)

universe u

noncomputable section

variable {B : Context.{u}} (stage : Stage (B := B)) (host : Host.{u}) (reflexive : Reflexive host)

private abbrev raw := SignatureNativeExpandedRawCircleInitiality.model stage.old stage.center
private abbrev checked := SignatureNativeExpandedPointLoopInitiality.model stage host reflexive
private abbrev modelComparison := equivalence stage.old host reflexive

private theorem smallClock (_ : stage.old.models.Obj) : Small.{u} onePoint.{u+1} :=
  fun _ => ⟨⟨PUnit.{u+1}, fun _ => PUnit.unit, by rintro ⟨⟩; exact ⟨PUnit.unit, rfl⟩⟩⟩

private abbrev smallName := raw_small (site stage.old) stage.center (smallClock stage stage.center)

theorem rawSource :
    (modelComparison stage host reflexive).backward.obj (checked stage host reflexive) = raw stage :=
  read_write stage.old host reflexive (raw stage)

/-- The actual checked roof nerve retracts, up to a whole simplicial
    homotopy, through the raw roof nerve on the corresponding endpoints. -/
def nativeComparison (target : (native stage.old host reflexive).models.Obj) :=
  let eqv := modelComparison stage host reflexive
  SignatureCocycleNerveInitiality.comparison (Marked (circle stage.old)) (native stage.old host reflexive).Marked
    (native stage.old host reflexive).hypercovers eqv.forward eqv.backward
    (fun f marked => (realize_marks stage.old host reflexive f).mpr marked)
    (fun f marked => (read_marks stage.old host reflexive f).mp marked)
    eqv.counit (checked stage host reflexive) target
    ((native stage.old host reflexive).isoMarked (eqv.counitInverse (checked stage host reflexive)))

variable (oldInitial : Initial (D := stage.old.models) stage.center)

/-- The three verified comparisons on the genuine completed raw circle
    towards the checked target's original literal attachment. -/
def rawComparisons (target : (native stage.old host reflexive).models.Obj) :=
  comparisons (smallClock stage) (smallName stage) oldInitial
    ((modelComparison stage host reflexive).backward.obj target)

def rawEvaluation (target : (native stage.old host reflexive).models.Obj) (degree : Nat) :=
  evaluateNerve (smallClock stage) (smallName stage) oldInitial
    ((modelComparison stage host reflexive).backward.obj target) degree

end
end NatCubical.Glue.Sections.SignatureNativeExpandedPointLoopRoofAssembly
