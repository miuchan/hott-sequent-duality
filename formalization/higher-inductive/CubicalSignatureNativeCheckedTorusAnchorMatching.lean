import CubicalSignatureNativeSmallAttachmentAnchorConnector
import CubicalSignatureNativeCheckedTorusJointReplacement
import CubicalSignatureNativeTorusHornReads

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusAnchorMatching

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeCheckedTorusFifthStrict (CheckedBoundary)
open SignatureNativeCheckedTorusHornReplacement (Original Q atQ)
open SignatureNativeCheckedTorusRecordedGuard (Recorded horns seedIn)
open SignatureNativeCheckedTorusJointReplacement (Compatible selected_leg)
open SignatureNativeTorusHornAttachment (Names namedWedge)
open SignatureNativeTorusCheckedHornNames (selected_reads)
open SignatureNativeTorusHornReads (ambientRead agree_iff)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentRoofConnector (Roof)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallAttachmentAnchorConnector
  (apex Joint joint jointKan jointIndex joint_index jointNew jointOld jointPath joint_coordinates)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)} {R : Roof arity cell (X := X) (Y := Y)}
  (M : ReifiedMotion arity cell R) (smallOld : Small.{u} R.apex.total) (smallRight : Small.{u} Y.total)
  (S : CheckedBoundary.{u}) (physical : Iso S.E (apex arity cell M smallOld smallRight).total)

abbrev together : Map S.E (Joint (R := R)) := physical.forward.thenMap (joint arity cell M smallOld smallRight)

def kan : Kan Cofibrations.original (together arity cell M smallOld smallRight S physical) :=
  (physical.symm.backwardLift (joint arity cell M smallOld smallRight)).liftKan (jointKan arity cell M smallOld smallRight)

variable (before : Original S)

private abbrev expected := horns S
private abbrev named := (atQ S seedIn).thenMap before.map.value
private abbrev raw := together arity cell M smallOld smallRight S physical

/-- All three exact visible readings suffice for joint compatibility.
    The third reading is the entire comparison path, in every degree. -/
theorem compatible_iff : Compatible S before (raw arity cell M smallOld smallRight S physical) ↔
    ((expected S).thenMap (raw arity cell M smallOld smallRight S physical)).thenMap (jointNew arity cell M) =
      ((named S before).thenMap (raw arity cell M smallOld smallRight S physical)).thenMap (jointNew arity cell M) ∧
    ((expected S).thenMap (raw arity cell M smallOld smallRight S physical)).thenMap (jointOld (R := R)) =
      ((named S before).thenMap (raw arity cell M smallOld smallRight S physical)).thenMap (jointOld (R := R)) ∧
    ((expected S).thenMap (raw arity cell M smallOld smallRight S physical)).thenMap (jointPath (R := R)) =
      ((named S before).thenMap (raw arity cell M smallOld smallRight S physical)).thenMap (jointPath (R := R)) := by
  constructor
  · intro same
    exact ⟨congrArg (fun map => map.thenMap (jointNew arity cell M)) same,
      congrArg (fun map => map.thenMap (jointOld (R := R))) same,
      congrArg (fun map => map.thenMap (jointPath (R := R))) same⟩
  · rintro ⟨norm, orig, path⟩
    apply Map.equal_of_apply_eq
    intro d p
    exact joint_coordinates arity cell M (congrArg (fun map => map.apply p) norm)
      (congrArg (fun map => map.apply p) orig) (congrArg (fun map => map.apply p) path)

private abbrev compareObservation :=
  (raw arity cell M smallOld smallRight S physical).thenMap (jointPath (R := R))

private abbrev constantObservation :=
  ((raw arity cell M smallOld smallRight S physical).thenMap (jointOld (R := R))).thenMap
    (R.right.value.thenMap (BrownMappingPaths.constant Y.total))

/-- Once the original named comparison is stationary, and the old
    coordinate is read exactly, only the two actual checked expanded
    J-box outputs need to be tested for stationarity in the path leg. -/
theorem compare_iff
    (oldReads : ((expected S).thenMap (raw arity cell M smallOld smallRight S physical)).thenMap (jointOld (R := R)) =
      ((named S before).thenMap (raw arity cell M smallOld smallRight S physical)).thenMap (jointOld (R := R)))
    (fixed : (named S before).thenMap (compareObservation arity cell M smallOld smallRight S physical) =
      (named S before).thenMap (constantObservation arity cell M smallOld smallRight S physical)) :
    (expected S).thenMap (compareObservation arity cell M smallOld smallRight S physical) =
        (named S before).thenMap (compareObservation arity cell M smallOld smallRight S physical) ↔
      ∀ order {d} (p : (Q S).At d),
        (compareObservation arity cell M smallOld smallRight S physical).apply (ambientRead S.reader order p) =
          (constantObservation arity cell M smallOld smallRight S physical).apply (ambientRead S.reader order p) := by
  have split :
      (named S before).thenMap (compareObservation arity cell M smallOld smallRight S physical) =
        (expected S).thenMap (constantObservation arity cell M smallOld smallRight S physical) :=
    fixed.trans ((congrArg (fun map => map.thenMap (R.right.value.thenMap (BrownMappingPaths.constant Y.total))) oldReads).symm)
  rw [split]
  have wedge := (congrArg Names.onWedge (selected_reads S.reader)).symm
  have sameWedge := wedge.trans before.wedge.symm
  have fixedWedge : _ :=
    (congrArg (fun map => map.thenMap (compareObservation arity cell M smallOld smallRight S physical)) sameWedge).trans
      ((congrArg ((atQ S namedWedge).thenMap) fixed).trans
        ((congrArg (fun map => map.thenMap (constantObservation arity cell M smallOld smallRight S physical)) sameWedge).symm))
  exact (agree_iff S.reader _ _).trans (and_iff_right fixedWedge)

variable (parameter : Map (Joint (R := R)) (Q S))
  (baseReads : (together arity cell M smallOld smallRight S physical).thenMap parameter = S.projection)
  (fits : Compatible S before (together arity cell M smallOld smallRight S physical))

/-- Reselect the actual J horns over the fixed normalized, original,
    and comparison coordinates simultaneously. -/
def selected : Recorded S :=
  SignatureNativeCheckedTorusJointReplacement.selected S before (together arity cell M smallOld smallRight S physical)
    (kan arity cell M smallOld smallRight S physical) fits parameter baseReads

variable {T : Context.{u}} (read : Map (Joint (R := R)) T)

theorem selected_reads :
    (selected arity cell M smallOld smallRight S physical before parameter baseReads fits).map.value.thenMap
      ((together arity cell M smallOld smallRight S physical).thenMap read) =
    before.map.value.thenMap ((together arity cell M smallOld smallRight S physical).thenMap read) :=
  selected_leg S before (together arity cell M smallOld smallRight S physical)
    (kan arity cell M smallOld smallRight S physical) fits parameter baseReads read

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusAnchorMatching
