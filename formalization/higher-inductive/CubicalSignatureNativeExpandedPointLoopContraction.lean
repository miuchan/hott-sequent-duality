import CubicalSignatureNativeAttachmentChosenRoofs
import CubicalSignatureNativeAttachmentMappingContraction
import CubicalSignatureNativeExpandedPointLoopInitiality

namespace NatCubical.Glue.Sections.SignatureNativeExpandedPointLoopContraction

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeExpandedAttachmentDownstream (Reflexive)
open SignatureNativeExpandedPointLoopWrite (native)
open SignatureNativeExpandedPointLoopEquivalence (realize realize_marks)
open SignatureNativeExpandedRawCircleInitiality (circle)
open SignatureNativeEmptySeedContinuationExample (site)
open SignatureNativeCheckedLoopKanCompletion (raw_small)
open SignatureNativeCheckedGuardedTelescope (Stage)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativeSmallAttachmentModels (Model Marked)
open SignatureNativeAttachmentChosenRoofs (Chosen center forget Mark contractThrough)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativePrefixLoopAttachment (Loop)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u

noncomputable section

variable {B : Context.{u}} (P : Prefix B) (start : P.models.Obj)

private theorem baseSmall (_ : P.models.Obj) : Small.{u} onePoint.{u+1} :=
  fun _ => ⟨⟨PUnit.{u+1}, fun _ => PUnit.unit, by rintro ⟨⟩; exact ⟨PUnit.unit, rfl⟩⟩⟩

private abbrev seedSmall := raw_small (site P) start (baseSmall P start)

abbrev chosenCircle : Chosen (circle P) start := center (circle P) start (baseSmall P) (seedSmall P start)

theorem original_circle : (chosenCircle P start).native = SignatureNativeExpandedRawCircleInitiality.model P start := rfl

/-- These are the actual original point and both ends of its loop in the
    completed raw attachment, including the whole variable clock. -/
def signedLoop : Loop (chosenCircle P start).native.project := Loop.read (chosenCircle P start).native.name

def inhabited : (chosenCircle P start).native.total.At 0 := (signedLoop P start).point.apply PUnit.unit

variable (host : Host.{u}) (reflexive : Reflexive host)

/-- Realize the exact checked point-and-loop continuation on strict
    chosen-fill models, using its existing native marked equivalence. -/
def checkedView : Functor (SignatureNativeAttachmentChosenRoofs.category (circle P) start) (native P host reflexive).models :=
  (forget (circle P) start).comp (realize P host reflexive)

theorem actual_center (stage : Stage (B := B)) :
    (checkedView stage.old stage.center host reflexive).obj (chosenCircle stage.old stage.center) =
      SignatureNativeExpandedPointLoopInitiality.model stage host reflexive := rfl

def checkedRoofContraction (target : Chosen (circle P) start) :=
  contractThrough (circle P) start (baseSmall P) (seedSmall P start) (checkedView P start host reflexive)
    (native P host reflexive).Marked (fun arrow marked => (realize_marks P host reflexive arrow.native).2 marked) target

/-! The arbitrary strict mapping cubes also contract on the raw circle
    for any target and at any prescribed old model arrow. -/

abbrev MappingCubes (target : Model (circle P)) (old : P.models.Hom start target.old) :=
  SignatureNativeAttachmentMappingContraction.Maps (baseSmall P) (seedSmall P start) target old

def contractMappingCubes {d : Nat} (target : Model (circle P)) (old : P.models.Hom start target.old)
    (cube : (MappingCubes P start target old).At d) : (MappingCubes P start target old).At (d+1) :=
  SignatureNativeAttachmentMappingContraction.contract (baseSmall P) (seedSmall P start) target old cube

end
end NatCubical.Glue.Sections.SignatureNativeExpandedPointLoopContraction
