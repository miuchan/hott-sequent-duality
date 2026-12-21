import CubicalSignatureNativeTorusHornAttachment
import CubicalSignatureNativeCheckedTorusMappingSpaces

namespace NatCubical.Glue.Sections.SignatureNativeTorusCommonAttachments

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeGuardedCellCorners (onePoint Goal)
open SignatureNativeGuardedCellFilling (faceContext)
open SignatureNativePathInputRule (Clock)
open SignatureNativeTorusHornAttachment (FilledWedge point edge filler edge_end filler_method filler_wall namedWedge filledSmall)
open SignatureNativeRawTorusProduct (Boundary ClockSquare geometricSquare squareGuardIso boundaryInclusion boundaryToWedge
  kFace jFace squareGenerator loopGenerator signed liftedCubeMap geometricSquare_k geometricSquare_j signed_onFace clock clock_end)
open SignatureNativeTorusCells (Loops CompositeFiller)
open SignatureNativeTorusCells.SquareBoundaryChart (guardCube guardCube_j guardCube_k goal goal_change_with)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open SignatureNativePrefixCellAttachment (pushout seed cell)
open SignatureNativeRelativeKanSmallness (Small pushout_small)

universe u

noncomputable section

abbrev base (D : Context.{u}) : Map D onePoint.{u+1} := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩

private theorem clock_end_at (side : Bool) : Clock.{u}.restrict loopGenerator (CubeSub.close side) = signed side := by
  refine (congrArg ULift.up (Russell.generic_restrict (CubeSub.close side))).trans ?_
  cases side <;> exact congrArg ULift.up (congrArg (Quot.mk _) (funext (Fin.cases rfl (fun name => name.elim0))))

def loops : Loops (d := 0) (base FilledWedge.{u}) (PUnit.unit : onePoint.{u+1}.At 0) where
  point := point.apply PUnit.unit
  pointAt := rfl
  first := (edge false).apply loopGenerator
  next := (edge true).apply loopGenerator
  firstAt := rfl
  nextAt := rfl
  firstEnd side := ((edge false).natural loopGenerator (CubeSub.close side)).trans
    ((congrArg (edge false).apply (clock_end_at side)).trans (edge_end false side))
  nextEnd side := ((edge true).natural loopGenerator (CubeSub.close side)).trans
    ((congrArg (edge true).apply (clock_end_at side)).trans (edge_end true side))

private theorem square_face_at (sub : CubeSub 2 1) (face : Map Clock.{u} ClockSquare.{u})
    (reads : face.thenMap geometricSquare.forward = liftedCubeMap sub) :
    ClockSquare.restrict squareGenerator sub = face.apply loopGenerator := by
  let chart := geometricSquare.{u}
  have left : chart.forward.apply (ClockSquare.restrict squareGenerator sub) = ⟨Quot.mk _ sub⟩ :=
    (chart.forward.natural squareGenerator sub).symm.trans
      ((congrArg (fun value => (SignatureNativeTorusSquareCubeChart.ClockSquare.{u+1}).restrict value sub)
        (chart.forward_backward ⟨genericCube 2⟩)).trans
        (congrArg ULift.up ((Russell.generic_restrict sub).trans (congrArg (Quot.mk _) (cube_right_identity sub)))))
  have right : chart.forward.apply (face.apply loopGenerator) = ⟨Quot.mk _ sub⟩ :=
    (congrArg (fun map => map.apply loopGenerator) reads).trans
      (congrArg ULift.up (congrArg (Quot.mk _) (cube_right_identity sub)))
  exact (chart.backward_forward _).symm.trans ((congrArg chart.backward.apply (left.trans right.symm)).trans (chart.backward_forward _))

private theorem square_k_at : ClockSquare.{u}.restrict squareGenerator (CubeSub.close false) = (kFace false).apply loopGenerator :=
  square_face_at (CubeSub.close false) (kFace false) (geometricSquare_k false)

private theorem square_j_at (side : Bool) : ClockSquare.{u}.restrict squareGenerator (SquareAxes.closeJ 0 side) =
    (jFace side).apply loopGenerator := square_face_at (SquareAxes.closeJ 0 side) (jFace side) (geometricSquare_j side)

private theorem universal_method (order : Bool) :
    FilledWedge.{u}.restrict ((filler order).apply squareGenerator) (CubeSub.close false) = (edge order).apply loopGenerator :=
  ((filler order).natural squareGenerator (CubeSub.close false)).trans
    ((congrArg (filler order).apply square_k_at).trans (congrArg (fun map => map.apply loopGenerator) (filler_method order)))

private theorem universal_sides (order side : Bool) :
    FilledWedge.{u}.restrict ((filler order).apply squareGenerator) (SquareAxes.closeJ 0 side) =
      if side then (edge (!order)).apply loopGenerator else FilledWedge.restrict loops.point CubeSub.weaken := by
  refine ((filler order).natural squareGenerator (SquareAxes.closeJ 0 side)).trans
    ((congrArg (filler order).apply (square_j_at side)).trans ?_)
  have read := congrArg (fun map => map.apply loopGenerator) (filler_wall.{u} order side)
  cases side <;> exact read

/-- The independent universal squares are whole composition fillers
    for the two orders, with both exact signed walls. -/
def first : CompositeFiller loops.{u} :=
  ⟨(filler false).apply squareGenerator, rfl, universal_method false, universal_sides false⟩

def second : CompositeFiller loops.{u}.swap :=
  ⟨(filler true).apply squareGenerator, rfl, universal_method true, universal_sides true⟩

abbrev geometric := SignatureNativeTorusCells.BoundaryMotion.original loops.{u}
abbrev adjacent := SignatureNativeTorusCells.BoundaryMotion.adjacent first.{u} second.{u}
abbrev globular := SignatureNativeTorusCells.BoundaryMotion.globular first.{u} second.{u}
abbrev collapse := SignatureNativeTorusCells.BoundaryMotion.collapse first.{u} second.{u}
abbrev rotate := SignatureNativeTorusCells.BoundaryMotion.rotate first.{u} second.{u}

def faceMap (b : SignatureNativeTorusCells.Boundary (d := 0) (base FilledWedge.{u}) (PUnit.unit : onePoint.{u+1}.At 0)) :
    Map Boundary.{u} FilledWedge.{u} where
  apply value := (guardCube b).apply (squareGuardIso.forward.apply value, Quot.mk _ Fin.elim0)
  natural value sub := by
    refine ((guardCube b).natural (squareGuardIso.forward.apply value, Quot.mk _ Fin.elim0) sub).trans ?_
    apply congrArg (guardCube b).apply
    exact Prod.ext (squareGuardIso.forward.natural value sub) (congrArg (Quot.mk _) (funext fun index => index.elim0))

/-- Both sweeps are literal maps of the original four-face boundary
    times the interval into the common two-horn object. -/
def faceMotion {before after : SignatureNativeTorusCells.Boundary (d := 0) (base FilledWedge.{u}) (PUnit.unit : onePoint.{u+1}.At 0)}
    (motion : SignatureNativeTorusCells.BoundaryMotion before after) : Map (Product Boundary.{u} Clock.{u}) FilledWedge.{u} :=
  ⟨fun value => (guardCube motion.atTime).apply (squareGuardIso.forward.apply value.1, value.2.down), fun value sub =>
    ((guardCube motion.atTime).natural (squareGuardIso.forward.apply value.1, value.2.down) sub).trans
      (congrArg (guardCube motion.atTime).apply (Prod.ext (squareGuardIso.forward.natural value.1 sub) rfl))⟩

def clockFace (side : Bool) : Map Boundary.{u} (Product Boundary.{u} Clock.{u}) :=
  ⟨fun input => (input, signed side), fun _ sub => Prod.ext rfl (SignatureNativeRawTorusProduct.signed_restrict side sub)⟩

theorem faceMotion_end {before after : SignatureNativeTorusCells.Boundary (d := 0) (base FilledWedge.{u}) (PUnit.unit : onePoint.{u+1}.At 0)}
    (motion : SignatureNativeTorusCells.BoundaryMotion before after) (side : Bool) :
    (clockFace side).thenMap (faceMotion motion) = faceMap (if side then after else before) := by
  have reads : (Goal SignatureNativeTorusCells.SquareBoundaryChart.face.{u} (base FilledWedge.{u})).restrict
      (goal motion.atTime) (CubeSub.close side) = goal (if side then after else before) := by
    cases side
    · exact goal_change_with motion.atTime (CubeSub.close false) rfl before
        (fun edge => motion.atTime_k_end edge false) (fun edge => motion.atTime_j_end edge false)
    · exact goal_change_with motion.atTime (CubeSub.close true) rfl after
        (fun edge => motion.atTime_k_end edge true) (fun edge => motion.atTime_j_end edge true)
  apply Map.equal_of_apply_eq
  intro d point
  have selected := congrArg (fun data => data.val.2.apply (squareGuardIso.forward.apply point, Quot.mk _ Fin.elim0)) reads
  refine Eq.trans ?_ selected
  exact congrArg (fun name => (guardCube motion.atTime).apply (squareGuardIso.forward.apply point, name))
    (congrArg (Quot.mk _) (funext (Fin.cases (by cases side <;> rfl) (fun name => name.elim0))))

private abbrev Edges := SignatureNativeTorusCells.Boundary (d := 0) (base FilledWedge.{u}) PUnit.unit

private def onK (side : Bool) : Map Clock.{u} Boundary.{u} where
  apply clock := ⟨(kFace side).apply clock, .inr (signed_onFace.{u} side)⟩
  natural clock sub := Subtype.ext ((kFace side).natural clock sub)

private def onJ (side : Bool) : Map Clock.{u} Boundary.{u} where
  apply clock := ⟨(jFace side).apply clock, .inl (signed_onFace.{u} side)⟩
  natural clock sub := Subtype.ext ((jFace side).natural clock sub)

private theorem zeroJoin {d : Nat} (tick : CubeSub 1 d) :
    SignatureNativeUniverseCotensors.join (n := 0) tick (Fin.elim0 : CubeSub 0 d) = tick :=
  funext (Fin.cases rfl (fun name => name.elim0))

theorem faceMap_k (b : Edges.{u}) (side : Bool) {d : Nat} (tick : CubeSub 1 d) :
    (faceMap b).apply ((onK side).apply ⟨Quot.mk _ tick⟩) = FilledWedge.restrict (b.k side) tick := by
  let site := (onK.{u} side).apply ⟨Quot.mk _ tick⟩
  have read : (squareGuardIso.forward.apply site).val = ⟨Quot.mk _ ((CubeSub.close side : CubeSub 2 1).thenDo tick)⟩ :=
    (congrArg (fun map => map.apply site) SignatureNativeRawTorusProduct.squareGuardIso_inclusion).trans
      (congrArg (fun map => map.apply ⟨Quot.mk _ tick⟩) (geometricSquare_k side))
  have active := read ▸ (squareGuardIso.forward.apply site).property
  exact (congrArg (fun name => (guardCube b).apply (name, Quot.mk _ Fin.elim0)) (Subtype.ext read)).trans
    ((guardCube_k b side tick Fin.elim0 active).trans (congrArg (FilledWedge.restrict (b.k side)) (zeroJoin tick)))

theorem faceMap_j (b : Edges.{u}) (side : Bool) {d : Nat} (tick : CubeSub 1 d) :
    (faceMap b).apply ((onJ side).apply ⟨Quot.mk _ tick⟩) = FilledWedge.restrict (b.j side) tick := by
  let site := (onJ.{u} side).apply ⟨Quot.mk _ tick⟩
  have read : (squareGuardIso.forward.apply site).val = ⟨Quot.mk _ ((SquareAxes.closeJ 0 side).thenDo tick)⟩ :=
    (congrArg (fun map => map.apply site) SignatureNativeRawTorusProduct.squareGuardIso_inclusion).trans
      (congrArg (fun map => map.apply ⟨Quot.mk _ tick⟩) (geometricSquare_j side))
  have active := read ▸ (squareGuardIso.forward.apply site).property
  exact (congrArg (fun name => (guardCube b).apply (name, Quot.mk _ Fin.elim0)) (Subtype.ext read)).trans
    ((guardCube_j b side tick Fin.elim0 active).trans (congrArg (FilledWedge.restrict (b.j side)) (zeroJoin tick)))

private theorem edge_read (order : Bool) {d : Nat} (tick : CubeSub 1 d) :
    FilledWedge.{u}.restrict ((edge order).apply loopGenerator) tick = (edge order).apply ⟨Quot.mk _ tick⟩ :=
  ((edge order).natural loopGenerator tick).trans
    (congrArg (edge order).apply (congrArg ULift.up ((Russell.generic_restrict tick).trans (congrArg (Quot.mk _) (cube_right_identity tick)))))

/-- At the geometric end the four walls are exactly the four raw
    attaching faces, even on probes lying on multiple faces. -/
theorem geometric_reads : faceMap geometric.{u} = boundaryToWedge.thenMap namedWedge := by
  apply Map.equal_of_apply_eq
  rintro d ⟨⟨x, y⟩, visible⟩
  rcases visible with onJFace | onKFace
  · obtain ⟨side, read⟩ := (SignatureNativeClockEndpoints.clockGuard_iff.{u} x.down).mp onJFace
    have names : x = signed side := congrArg ULift.up read
    rcases y with ⟨y⟩
    induction y using Quot.ind with
    | mk y =>
      let shell := (onJ.{u} side).apply ⟨Quot.mk _ y⟩
      have same : (⟨(x, ⟨Quot.mk _ y⟩), .inl onJFace⟩ : Boundary.{u}.At d) = shell := Subtype.ext (Prod.ext names rfl)
      have boundary : boundaryToWedge.apply shell = (SignatureNativeRawTorusProduct.clock.thenMap SignatureNativeRawTorusProduct.secondAxis).apply ⟨Quot.mk _ y⟩ :=
        Subtype.ext (Prod.ext (clock_end.{u} side) rfl)
      exact (congrArg (faceMap geometric).apply same).trans
        ((faceMap_j geometric side y).trans ((edge_read true y).trans
          ((congrArg namedWedge.apply boundary).symm.trans (congrArg (boundaryToWedge.thenMap namedWedge).apply same.symm))))
  · obtain ⟨side, read⟩ := (SignatureNativeClockEndpoints.clockGuard_iff.{u} y.down).mp onKFace
    have names : y = signed side := congrArg ULift.up read
    rcases x with ⟨x⟩
    induction x using Quot.ind with
    | mk x =>
      let shell := (onK.{u} side).apply ⟨Quot.mk _ x⟩
      have same : (⟨(⟨Quot.mk _ x⟩, y), .inr onKFace⟩ : Boundary.{u}.At d) = shell := Subtype.ext (Prod.ext rfl names)
      have boundary : boundaryToWedge.apply shell = (SignatureNativeRawTorusProduct.clock.thenMap SignatureNativeRawTorusProduct.firstAxis).apply ⟨Quot.mk _ x⟩ :=
        Subtype.ext (Prod.ext rfl (clock_end.{u} side))
      exact (congrArg (faceMap geometric).apply same).trans
        ((faceMap_k geometric side x).trans ((edge_read false x).trans
          ((congrArg namedWedge.apply boundary).symm.trans (congrArg (boundaryToWedge.thenMap namedWedge).apply same.symm))))

abbrev Attach (b : Edges.{u}) := pushout boundaryInclusion (faceMap b)

abbrev Sweep {before after : Edges.{u}} (motion : SignatureNativeTorusCells.BoundaryMotion before after) :=
  pushout (tensor boundaryInclusion (Map.identityMap Clock.{u})) (faceMotion motion)

def squareEnd (side : Bool) : Map ClockSquare.{u} (Product ClockSquare.{u} Clock.{u}) :=
  ⟨fun tick => (tick, signed side), fun _ sub => Prod.ext rfl (SignatureNativeRawTorusProduct.signed_restrict side sub)⟩

/-- The endpoint inclusions keep the same two whole recorded fillers.
    They vary only by the explicit motion of the exposed final square. -/
def atEnd {before after : Edges.{u}} (motion : SignatureNativeTorusCells.BoundaryMotion before after) (side : Bool) :
    Map (Attach (if side then after else before)) (Sweep motion) :=
  SignatureNativePrefixCellAttachment.descend boundaryInclusion (faceMap (if side then after else before))
    (seed (tensor boundaryInclusion (Map.identityMap Clock)) (faceMotion motion))
    ((squareEnd side).thenMap (cell (tensor boundaryInclusion (Map.identityMap Clock)) (faceMotion motion)))
    ((congrArg (fun map => map.thenMap (seed (tensor boundaryInclusion (Map.identityMap Clock)) (faceMotion motion)))
      (faceMotion_end motion side).symm).trans
      (congrArg (clockFace side).thenMap
        (SignatureNativePrefixCellAttachment.glue (tensor boundaryInclusion (Map.identityMap Clock)) (faceMotion motion))))

theorem atEnd_seed {before after : Edges.{u}} (motion : SignatureNativeTorusCells.BoundaryMotion before after) (side : Bool) :
    (seed boundaryInclusion (faceMap (if side then after else before))).thenMap (atEnd motion side) =
      seed (tensor boundaryInclusion (Map.identityMap Clock)) (faceMotion motion) := rfl

theorem atEnd_square {before after : Edges.{u}} (motion : SignatureNativeTorusCells.BoundaryMotion before after) (side : Bool) :
    (cell boundaryInclusion (faceMap (if side then after else before))).thenMap (atEnd motion side) =
      (squareEnd side).thenMap (cell (tensor boundaryInclusion (Map.identityMap Clock)) (faceMotion motion)) := rfl

theorem attachSmall (b : Edges.{u}) : Small.{u} (Attach b) :=
  let clock := SignatureNativeRawTorusInitiality.clockSmall.{u}
  pushout_small boundaryInclusion (faceMap b) filledSmall (fun d => (clock d).product (clock d))

theorem sweepSmall {before after : Edges.{u}} (motion : SignatureNativeTorusCells.BoundaryMotion before after) :
    Small.{u} (Sweep motion) :=
  let clock := SignatureNativeRawTorusInitiality.clockSmall.{u}
  pushout_small (tensor boundaryInclusion (Map.identityMap Clock)) (faceMotion motion) filledSmall
    (fun d => ((clock d).product (clock d)).product (clock d))

end
end NatCubical.Glue.Sections.SignatureNativeTorusCommonAttachments
