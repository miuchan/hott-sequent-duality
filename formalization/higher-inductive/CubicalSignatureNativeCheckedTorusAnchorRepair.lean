import CubicalSignatureNativeCheckedTorusAnchorMatching
import CubicalSignatureNativeStationaryNamedComparison

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusAnchorRepair

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeCheckedTorusFifthStrict (CheckedBoundary)
open SignatureNativeCheckedTorusHornReplacement (Original Q atQ)
open SignatureNativeCheckedTorusRecordedGuard (Recorded horns seedIn)
open SignatureNativeCheckedTorusJointReplacement
  (Compatible jointLine jointLine_end track_start end_preserved selected_leg)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentRoofConnector (Roof)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallAttachmentAnchorConnector
  (apex BoundaryTarget sharedBoundary sharedBoundaryKan boundaryNew boundaryOld boundaryEnds boundary_coordinates
    compare compare_lower_reads sharedBoundary_ends originalRight)
open SignatureNativeUniformNameMotion (LiftsUniform trajectory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)} {R : Roof arity cell (X := X) (Y := Y)}
  (M : ReifiedMotion arity cell R) (smallOld : Small.{u} R.apex.total) (smallRight : Small.{u} Y.total)
  (S : CheckedBoundary.{u}) (physical : Iso S.E (apex arity cell M smallOld smallRight).total)
  (before : Original S)

abbrev together : Map S.E (BoundaryTarget (R := R)) := physical.forward.thenMap (sharedBoundary arity cell M smallOld smallRight)

def kan : Kan Cofibrations.original (together arity cell M smallOld smallRight S physical) :=
  (physical.symm.backwardLift _).liftKan (sharedBoundaryKan arity cell M smallOld smallRight)

private abbrev expected := horns S
private abbrev original := (atQ S seedIn).thenMap before.map.value
private abbrev joint := together arity cell M smallOld smallRight S physical

/-- In the repair method only the two prescribed apex reads are used
    for reselection. The comparison path then moves within its fibre. -/
theorem compatible_iff : Compatible S before (joint arity cell M smallOld smallRight S physical) ↔
    ((expected S).thenMap (joint arity cell M smallOld smallRight S physical)).thenMap (boundaryNew arity cell M) =
      ((original S before).thenMap (joint arity cell M smallOld smallRight S physical)).thenMap (boundaryNew arity cell M) ∧
    ((expected S).thenMap (joint arity cell M smallOld smallRight S physical)).thenMap (boundaryOld (R := R)) =
      ((original S before).thenMap (joint arity cell M smallOld smallRight S physical)).thenMap (boundaryOld (R := R)) := by
  constructor
  · intro same
    exact ⟨congrArg (fun map => map.thenMap (boundaryNew arity cell M)) same,
      congrArg (fun map => map.thenMap (boundaryOld (R := R))) same⟩
  · rintro ⟨norm, orig⟩
    apply Map.equal_of_apply_eq
    intro d p
    exact boundary_coordinates arity cell M (congrArg (fun map => map.apply p) norm)
      (congrArg (fun map => map.apply p) orig)

variable (fits : Compatible S before (together arity cell M smallOld smallRight S physical))
  (parameter : Map (BoundaryTarget (R := R)) (Q S))
  (baseReads : (together arity cell M smallOld smallRight S physical).thenMap parameter = S.projection)

/-- Select the checked name while retaining the images in the original
    and normalized apices. -/
def selected : Recorded S :=
  SignatureNativeCheckedTorusJointReplacement.selected S before (together arity cell M smallOld smallRight S physical)
    (kan arity cell M smallOld smallRight S physical) fits parameter baseReads

private abbrev selectedLocal := (selected arity cell M smallOld smallRight S physical before fits parameter baseReads).map.value
abbrev selectedPhysical := (selectedLocal arity cell M smallOld smallRight S physical before fits parameter baseReads).thenMap physical.forward
abbrev originalPhysical := before.map.value.thenMap physical.forward

private abbrev boundary := sharedBoundary arity cell M smallOld smallRight
private abbrev line := compare arity cell M smallOld smallRight

private theorem same_boundary :
    (selectedPhysical arity cell M smallOld smallRight S physical before fits parameter baseReads).thenMap
      (boundary arity cell M smallOld smallRight) =
    (originalPhysical arity cell M smallOld smallRight S physical before).thenMap (boundary arity cell M smallOld smallRight) :=
  end_preserved S before (together arity cell M smallOld smallRight S physical)
    (kan arity cell M smallOld smallRight S physical) fits true

private abbrev backwards := (jointLine S before (together arity cell M smallOld smallRight S physical)
  (kan arity cell M smallOld smallRight S physical) fits).reverse

private def backwardsPhysical : RelativeMapHomotopy
    ((selectedPhysical arity cell M smallOld smallRight S physical before fits parameter baseReads).thenMap
      (boundary arity cell M smallOld smallRight)) (boundary arity cell M smallOld smallRight) where
  line p := physical.forward.apply ((backwards arity cell M smallOld smallRight S physical before fits).line p)
  natural p sub := (physical.forward.natural _ sub.lift).trans
    (congrArg physical.forward.apply ((backwards arity cell M smallOld smallRight S physical before fits).natural p sub))
  lineAt p := ((backwards arity cell M smallOld smallRight S physical before fits).lineAt p).trans
    (congrArg (fun map => (BoundaryTarget (R := R)).restrict (map.apply p) CubeSub.weaken)
      (same_boundary arity cell M smallOld smallRight S physical before fits parameter baseReads).symm)

private theorem backwards_end (side : Bool) :
    ((backwardsPhysical arity cell M smallOld smallRight S physical before fits parameter baseReads).atEnd side).value =
      (if side then (originalPhysical arity cell M smallOld smallRight S physical before) else
        selectedPhysical arity cell M smallOld smallRight S physical before fits parameter baseReads) := by
  apply Map.equal_of_apply_eq
  intro d p
  have exactEnd := (physical.forward.natural _ (CubeSub.close side)).trans
    (congrArg physical.forward.apply ((jointLine S before (together arity cell M smallOld smallRight S physical)
      (kan arity cell M smallOld smallRight S physical) fits).reverse_end p side))
  cases side
  · exact exactEnd.trans (congrArg (fun map => physical.forward.apply (map.apply p))
      (jointLine_end S before (together arity cell M smallOld smallRight S physical)
        (kan arity cell M smallOld smallRight S physical) fits true))
  · exact exactEnd.trans (congrArg (fun map => physical.forward.apply (map.apply p))
      ((jointLine_end S before (together arity cell M smallOld smallRight S physical)
        (kan arity cell M smallOld smallRight S physical) fits false).trans
          (track_start S before (together arity cell M smallOld smallRight S physical)
            (kan arity cell M smallOld smallRight S physical) fits)))

private abbrev constantOn (name : Map (SignatureNativePrefixRelativeMapSpaces.Product
    SignatureNativeTorusRecordedModels.Globular.{u} (Q S)) (apex arity cell M smallOld smallRight).total) :=
  (name.thenMap ((line arity cell M smallOld smallRight).atEnd false).value).thenMap (BrownMappingPaths.constant Y.total)

/-- If the reselected physical name lifts against uniform maps, the
    actual relative comparison becomes stationary with both endpoints
    unchanged, using only the two exact apex horn reads. -/
theorem repair
    (lifting : LiftsUniform (selectedPhysical arity cell M smallOld smallRight S physical before fits parameter baseReads))
    (fixed : (originalPhysical arity cell M smallOld smallRight S physical before).thenMap (trajectory (line arity cell M smallOld smallRight)) =
      constantOn arity cell M smallOld smallRight S (originalPhysical arity cell M smallOld smallRight S physical before)) :
    ∃ repaired : RelativeMapHomotopy ((apex arity cell M smallOld smallRight).project.thenMap
      (arity.change (originalRight arity cell M smallOld smallRight).old)) Y.project,
      (∀ side, (repaired.atEnd side).value = ((line arity cell M smallOld smallRight).atEnd side).value) ∧
      (selectedPhysical arity cell M smallOld smallRight S physical before fits parameter baseReads).thenMap (trajectory repaired) =
        constantOn arity cell M smallOld smallRight S
          (selectedPhysical arity cell M smallOld smallRight S physical before fits parameter baseReads) := by
  let afterwards := selectedPhysical arity cell M smallOld smallRight S physical before fits parameter baseReads
  let backwards := backwardsPhysical arity cell M smallOld smallRight S physical before fits parameter baseReads
  have low := backwards_end arity cell M smallOld smallRight S physical before fits parameter baseReads false
  have up := backwards_end arity cell M smallOld smallRight S physical before fits parameter baseReads true
  have leftReads : ((line arity cell M smallOld smallRight).atEnd false).value =
      (boundary arity cell M smallOld smallRight).thenMap ((boundaryOld (R := R)).thenMap R.right.value) :=
    compare_lower_reads arity cell M smallOld smallRight
  have constant_eq : constantOn arity cell M smallOld smallRight S afterwards =
      constantOn arity cell M smallOld smallRight S (originalPhysical arity cell M smallOld smallRight S physical before) := by
    unfold constantOn
    rw [leftReads]
    exact congrArg (fun map => (map.thenMap ((boundaryOld (R := R)).thenMap R.right.value)).thenMap
      (BrownMappingPaths.constant Y.total)) (same_boundary arity cell M smallOld smallRight S physical before fits parameter baseReads)
  exact SignatureNativeStationaryNamedComparison.repair (line arity cell M smallOld smallRight)
    (boundary arity cell M smallOld smallRight) (boundaryEnds (R := R))
    (sharedBoundary_ends arity cell M smallOld smallRight) afterwards backwards low lifting Y.family.kan
    ((congrArg (fun map => map.thenMap (trajectory (line arity cell M smallOld smallRight))) up).trans
      (fixed.trans constant_eq.symm))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusAnchorRepair
