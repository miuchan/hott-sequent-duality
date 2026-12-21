import CubicalSignatureNativeCylinderLeftLifting
import CubicalSignatureNativeKanLeftLifting
import CubicalSignatureNativePrefixCellAttachmentCubes

namespace NatCubical.Glue.Sections.SignatureNativeTorusAttachmentLifting

open SignatureIdentityCompiler (Context)
open SignatureNativePathInputRule (Clock clockGuard)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open SignatureNativePrefixCellAttachment (seed cell glue)
open SignatureNativePrefixCellAttachmentCubes (descendProduct descendProduct_seed descendProduct_cell product_ext)
open SignatureNativeTorusHornAttachment (FilledWedge horn hornInclusion capName)
open SignatureNativeRawTorusProduct (Boundary ClockSquare squareBoundary boundaryInclusion signed)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativeTorusCommonAttachments (base faceMap faceMotion faceMotion_end clockFace squareEnd Attach Sweep
  atEnd atEnd_seed atEnd_square)
open SignatureNativeCylinderLeftLifting (extend)
open SignatureNativeKanLeftLifting (Lifts flipTensor)

universe u

noncomputable section

private abbrev Edges := SignatureNativeTorusCells.Boundary (d := 0) (base FilledWedge.{u})
  (PUnit.unit : SignatureNativeGuardedCellCorners.onePoint.{u+1}.At 0)

variable {before after : Edges.{u}} (motion : SignatureNativeTorusCells.BoundaryMotion before after)
  (side : Bool) (Q : Context.{u})

private abbrev b := faceMap (if side then after else before)
private abbrev moving := tensor boundaryInclusion.{u} (Map.identityMap Clock.{u})
private abbrev onSeed := seed boundaryInclusion (b (before := before) (after := after) side)
private abbrev onCell := cell boundaryInclusion (b (before := before) (after := after) side)
private abbrev moveSeed := seed moving (faceMotion motion)
private abbrev moveCell := cell moving (faceMotion motion)
private abbrev withQ {X Y : Context.{u}} (map : Map X Y) := tensor map (Map.identityMap Q)

/-- Attaching the whole sweep from either endpoint has the relative
    left lifting property under every actual parameter presheaf. -/
theorem endpointLifts : Lifts (tensor (atEnd motion side) (Map.identityMap Q)) := by
  intro U V over kan old new fits
  let seedLift := (withQ Q (onSeed (before := before) (after := after) side)).thenMap old
  let cap := (withQ Q (onCell (before := before) (after := after) side)).thenMap old
  let walls := (withQ Q (faceMotion motion)).thenMap seedLift
  let request := (withQ Q (moveCell motion)).thenMap new
  have seedAgrees : seedLift.thenMap over = (withQ Q (moveSeed motion)).thenMap new :=
    (congrArg (withQ Q (onSeed (before := before) (after := after) side)).thenMap fits).trans
      (congrArg (fun map => (withQ Q map).thenMap new) (atEnd_seed motion side))
  have capAgrees : cap.thenMap over = (withQ Q (squareEnd side)).thenMap request :=
    (congrArg (withQ Q (onCell (before := before) (after := after) side)).thenMap fits).trans
      (congrArg (fun map => (withQ Q map).thenMap new) (atEnd_square motion side))
  have wallsAgree : walls.thenMap over = (withQ Q moving).thenMap request :=
    (congrArg (withQ Q (faceMotion motion)).thenMap seedAgrees).trans
      (congrArg (fun map => (withQ Q map).thenMap new) (glue moving (faceMotion motion)))
  have capFits : (withQ Q boundaryInclusion).thenMap cap = (withQ Q (clockFace side)).thenMap walls :=
    (congrArg (fun map => (withQ Q map).thenMap old) (glue boundaryInclusion (b (before := before) (after := after) side)).symm).trans
      (congrArg (fun map => (withQ Q map).thenMap seedLift) (faceMotion_end motion side).symm)
  obtain ⟨lifted, projected, fixedWalls, fixedCap⟩ := extend squareBoundary over request walls wallsAgree side cap capAgrees capFits kan
  let exposed := descendProduct moving (faceMotion motion) Q seedLift lifted fixedWalls.symm
  have onSeed_read : (withQ Q (moveSeed motion)).thenMap exposed = seedLift := descendProduct_seed _ _ _ _ _ _
  have onCell_read : (withQ Q (moveCell motion)).thenMap exposed = lifted := descendProduct_cell _ _ _ _ _ _
  refine ⟨exposed, ?_, ?_⟩
  · apply product_ext boundaryInclusion (b (before := before) (after := after) side) Q
    · exact (congrArg (fun map => (withQ Q map).thenMap exposed) (atEnd_seed motion side)).trans onSeed_read
    · exact (congrArg (fun map => (withQ Q map).thenMap exposed) (atEnd_square motion side)).trans
        ((congrArg (withQ Q (squareEnd side)).thenMap onCell_read).trans fixedCap)
  · apply product_ext moving (faceMotion motion) Q
    · exact (congrArg (fun map => map.thenMap over) onSeed_read).trans seedAgrees
    · exact (congrArg (fun map => map.thenMap over) onCell_read).trans projected

theorem indexedEndpointLifts : Lifts (tensor (Map.identityMap Q) (atEnd motion side)) :=
  flipTensor (atEnd motion side) Q (endpointLifts motion side Q)

private def hornWall : Map (Product (faceContext clockGuard.{u}) Clock.{u}) (faceContext horn.{u}) where
  apply point := ⟨(point.1.val, point.2), .inl point.1.property⟩
  natural _ _ := Subtype.ext rfl

/-- The three prescribed faces of the written composition horn extend
    across its whole square at any actual exterior parameter. -/
theorem hornLifts (Q : Context.{u}) : Lifts (tensor hornInclusion.{u} (Map.identityMap Q)) := by
  intro U V over kan old whole fits
  let walls := (withQ Q hornWall.{u}).thenMap old
  let cap := (withQ Q capName.{u}).thenMap old
  have wallsOver : walls.thenMap over = (withQ Q (tensor (inclusion clockGuard.{u}) (Map.identityMap Clock.{u}))).thenMap whole :=
    congrArg (withQ Q hornWall.{u}).thenMap fits
  have capOver : cap.thenMap over = (withQ Q (SignatureNativeTorusSweepMaps.insertEnd Clock.{u} false)).thenMap whole :=
    congrArg (withQ Q capName.{u}).thenMap fits
  obtain ⟨lifted, overRead, wallRead, capRead⟩ := extend clockGuard over whole walls wallsOver false cap capOver rfl kan
  refine ⟨lifted, ?_, overRead⟩
  apply Map.equal_of_apply_eq
  rintro d ⟨⟨⟨x, y⟩, active⟩, q⟩
  cases active with
  | inl wall => exact congrArg (fun map => map.apply ((⟨x, wall⟩, y), q)) wallRead
  | inr bottom =>
    have actual : y = signed false := congrArg ULift.up ((SignatureNativePrefixSignedClockSystems.single_holds false y).mp bottom)
    have reads := congrArg (fun map => map.apply (x, q)) capRead
    have named : (((x, y), q) : (Product ClockSquare.{u} Q).At d) = ((x, signed false), q) :=
      Prod.ext (Prod.ext rfl actual) rfl
    have source : ((capName.{u}.apply x, q) : (Product (faceContext horn.{u}) Q).At d) =
        (⟨(x, y), .inr bottom⟩, q) := Prod.ext (Subtype.ext (Prod.ext rfl actual.symm)) rfl
    exact (congrArg lifted.apply named).trans (reads.trans (congrArg old.apply source))

theorem indexedHornLifts (Q : Context.{u}) : Lifts (tensor (Map.identityMap Q) hornInclusion.{u}) :=
  flipTensor hornInclusion Q (hornLifts Q)

end
end NatCubical.Glue.Sections.SignatureNativeTorusAttachmentLifting
