import CubicalSignatureNativeCheckedTorusMovingJoint
import CubicalSignatureNativeFilledWedgeChoices

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusMovingChoices

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeCheckedTorusFifthStrict (CheckedBoundary)
open SignatureNativeCheckedTorusHornReplacement (Original Q atQ hornEnd wedgeIn originalWedge)
open SignatureNativeCheckedTorusRecordedGuard (Recorded horns seedIn cellIn)
open SignatureNativeCheckedTorusMovingJoint (Target hornRequest fixedWedge hornRequestFits guardRoom cellCap)
open SignatureNativeRawTorusProduct (Wedge ClockSquare Boundary squareBoundary boundaryInclusion signed signed_restrict)
open SignatureNativeTorusCommonAttachments (globular faceMap)
open SignatureNativeTorusHornAttachment (FilledWedge namedWedge)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativePathInputRule (Clock evaluateCube evaluateCube_map evaluateCube_natural evaluateCube_endpoint
  evaluateCube_constant)
open SignatureNativePrefixRelativeMapSpaces (Product tensor snd)
open SignatureNativePrefixCellAttachment (glue)
open SignatureNativePrefixCellAttachmentCubes (descendProduct descendProduct_seed descendProduct_cell product_ext)
open SignatureNativeTorusSweepMaps (insertEnd)
open SignatureAlgebraMapCubes (Parameters forget time)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPathFibration (relativeEnds relativeEndsMap relativeEndsKan)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable (S : CheckedBoundary.{u}) (before : Original S) {V : Context.{u}} (joint : Map S.E V)
  (target : Target S before joint)

open SignatureNativeFilledWedgeChoices in
abbrev HornChoices := Choices (relativeEndsMap joint) (hornRequest S before joint target) (fixedWedge S before)
  (hornRequestFits S before joint target)

open SignatureNativeFilledWedgeChoices in
abbrev hornProjection := projection (relativeEndsMap joint) (hornRequest S before joint target) (fixedWedge S before)
  (hornRequestFits S before joint target)

def hornUniform (kan : Kan Cofibrations.original joint) :
    UniformFillers (over := hornProjection S before joint target) Cofibrations.original :=
  SignatureNativeFilledWedgeChoices.uniform (relativeEndsMap joint)
    (hornRequest S before joint target) (fixedWedge S before) (hornRequestFits S before joint target)
    (relativeEndsKan joint kan)

private abbrev guard := faceMap globular.{u}
private abbrev changeAt {A B : Context.{u}} (d : Nat) (map : Map (Product A (Q S)) B) :
    Map (Product A (Parameters (Q S) d)) B :=
  (tensor (Map.identityMap A) (forget (Q S) d)).thenMap map

variable {d : Nat} (chosen : (HornChoices S before joint target).At d)

open SignatureNativeFilledWedgeChoices in
abbrev readHorns := fill (relativeEndsMap joint) (hornRequest S before joint target) (fixedWedge S before)
  (hornRequestFits S before joint target) chosen

open SignatureNativeFilledWedgeChoices in
private abbrev horns_read := fill_over (relativeEndsMap joint) (hornRequest S before joint target) (fixedWedge S before)
  (hornRequestFits S before joint target) chosen

private abbrev targetAt := changeAt S d (guardRoom S before joint target)
private abbrev capAt := changeAt S d (cellCap S before)

/-- Incorporate the actual varying horn cube into the cell's walls. -/
def wallsAt : Map (Product (Product Boundary.{u} Clock.{u}) (Parameters (Q S) d)) S.E where
  apply point := evaluateCube S.E
    ((readHorns S before joint target chosen).apply (guard.apply point.1.1, point.2)) point.1.2.down
  natural point sub := (evaluateCube_natural S.E
      ((readHorns S before joint target chosen).apply (guard.apply point.1.1, point.2))
      point.1.2.down sub).trans
    (congrArg (fun line => evaluateCube S.E line ((representable 1).restrict point.1.2.down sub))
      (((readHorns S before joint target chosen).natural (guard.apply point.1.1, point.2) sub).trans
        (congrArg (readHorns S before joint target chosen).apply (Prod.ext (guard.natural point.1.1 sub) rfl))))

private abbrev along {A B : Context.{u}} (move : Map A B) :=
  tensor move (Map.identityMap (Parameters (Q S) d))

private theorem wallsExact :
    (wallsAt S before joint target chosen).thenMap joint =
      (along S (SignatureNativeCylinderLeftLifting.walls squareBoundary.{u})).thenMap (targetAt S before joint target) := by
  apply Map.equal_of_apply_eq
  rintro e ⟨⟨shape, tick⟩, parameter⟩
  have pathsRead := congrArg (fun map : Map _ (relativeEnds joint) =>
    (map.apply (guard.apply shape, parameter)).named) (horns_read S before joint target chosen)
  exact (evaluateCube_map joint ((readHorns S before joint target chosen).apply (guard.apply shape, parameter))
    tick.down).trans ((congrArg (fun line => evaluateCube V line tick.down) pathsRead).trans
      (congrArg (fun cell => evaluateCube V (target.line.value (cell, parameter.1)) tick.down)
        (congrArg (fun map => map.apply shape) (glue boundaryInclusion.{u} guard))))

private theorem lowerExact (rank : Nat) :
    (capAt (d := rank) S before).thenMap joint =
      (along (d := rank) S (insertEnd ClockSquare.{u} false)).thenMap (targetAt (d := rank) S before joint target) := by
  apply Map.equal_of_apply_eq
  rintro e ⟨shape, parameter⟩
  exact ((evaluateCube_endpoint V (target.line.value (cellIn.apply shape, parameter.1)) false).trans
    ((target.line.end_at (cellIn.apply shape, parameter.1) false).trans
      (congrArg (fun map => map.apply (cellIn.apply shape, parameter.1)) target.starts))).symm

private theorem capFits :
    (along S boundaryInclusion.{u}).thenMap (capAt S before) =
      (along S (insertEnd Boundary.{u} false)).thenMap (wallsAt S before joint target chosen) := by
  apply Map.equal_of_apply_eq
  rintro e ⟨shape, parameter⟩
  have faceReads : cellIn.apply (boundaryInclusion.apply shape) = seedIn.apply (guard.apply shape) :=
    (congrArg (fun map => map.apply shape) (glue boundaryInclusion.{u} guard)).symm
  have endReads := congrArg (fun map : Map _ (relativeEnds joint) =>
    (map.apply (guard.apply shape, parameter)).point false) (horns_read S before joint target chosen)
  exact (congrArg (fun cell => before.map.value.apply (cell, parameter.1)) faceReads).trans
    (((evaluateCube_endpoint S.E ((readHorns S before joint target chosen).apply (guard.apply shape, parameter)) false).trans
      endReads).symm)

open SignatureNativeFilledWedgeChoices in
private theorem wallsRestrict {e : Nat} (sub : CubeSub d e) :
    (tensor (Map.identityMap (Product Boundary.{u} Clock.{u})) (time (Q S) sub)).thenMap
      (wallsAt S before joint target chosen) =
    wallsAt S before joint target ((HornChoices S before joint target).restrict chosen sub) := by
  have reads := fill_restrict (relativeEndsMap joint)
    (hornRequest S before joint target) (fixedWedge S before) (hornRequestFits S before joint target) chosen sub
  apply Map.equal_of_apply_eq
  rintro n ⟨⟨shape, tick⟩, parameter⟩
  exact congrArg (fun map => evaluateCube S.E (map.apply (guard.apply shape, parameter)) tick.down) reads

open SignatureNativeCylinderLeftLifting in
private abbrev problemAt :=
  problem squareBoundary.{u} joint (targetAt S before joint target) (wallsAt S before joint target chosen)
    (wallsExact S before joint target chosen) (capAt S before) (lowerExact S before joint target d)
    (capFits S before joint target chosen)

open SignatureNativeCylinderLeftLifting in
private theorem problemRestrict {e : Nat} (sub : CubeSub d e) :
    (time (Q S) sub).thenMap (problemAt S before joint target chosen) =
      problemAt S before joint target ((HornChoices S before joint target).restrict chosen sub) := by
  exact (problem_change squareBoundary.{u} joint (targetAt S before joint target) (wallsAt S before joint target chosen)
    (wallsExact S before joint target chosen) (capAt S before) (lowerExact S before joint target d)
    (capFits S before joint target chosen) (time (Q S) sub)).symm.trans
    (problem_congr _ _ _ _ _ _ _ _ rfl (wallsRestrict S before joint target chosen sub) rfl
      (wallsExact S before joint target _) (lowerExact S before joint target e) (capFits S before joint target _))

open SignatureNativeCylinderLeftLifting in
/-- Sending each simultaneous horn choice to the original fifth-cell
    problem is a map of cubical presheaves. -/
def problems : Map (HornChoices S before joint target)
    (SignatureNativePointedChoiceFilling.maps (Q S) (Problems squareBoundary.{u} joint)) where
  apply cube := problemAt S before joint target cube
  natural cube sub := problemRestrict S before joint target cube sub

open SignatureNativeCylinderLeftLifting in
abbrev Choices := DependentChoices squareBoundary.{u} joint (problems S before joint target)

open SignatureNativeCylinderLeftLifting in
abbrev toHorns := dependentProjection squareBoundary.{u} joint (problems S before joint target)

open SignatureNativeCylinderLeftLifting in
def cellUniform (kan : Kan Cofibrations.original joint) :
    UniformFillers (over := toHorns S before joint target) Cofibrations.original :=
  dependentUniform squareBoundary.{u} joint kan (problems S before joint target)

/-- Fill all exterior boundaries simultaneously for both original horns
    and the entire fifth-cell motion, over the prescribed target. -/
def uniform (kan : Kan Cofibrations.original joint) :
    UniformFillers (over := (toHorns S before joint target).thenMap (hornProjection S before joint target))
      Cofibrations.original :=
  (cellUniform S before joint target kan).compose (hornUniform S before joint target kan)

abbrev contracted (kan : Kan Cofibrations.original joint) :=
  (uniform S before joint target kan).contractedFibres

open SignatureNativeCylinderLeftLifting in
def readCell (cube : (Choices S before joint target).At d) :
    Extension squareBoundary.{u} joint (targetAt S before joint target) (wallsAt S before joint target cube.val.1)
      false (capAt S before) :=
  readProblem squareBoundary.{u} joint (targetAt S before joint target) (wallsAt S before joint target cube.val.1)
    (wallsExact S before joint target cube.val.1) (capAt S before) (lowerExact S before joint target d)
    (capFits S before joint target cube.val.1) cube.val.2 cube.property

section WholeTrack

variable (cube : (Choices S before joint target).At d)

private abbrev Wide := Product Clock.{u} (Parameters (Q S) d)

private def regroup {A P : Context.{u}} : Map (Product A (Product Clock.{u} P)) (Product (Product A Clock.{u}) P) where
  apply p := ((p.1, p.2.1), p.2.2)
  natural _ _ := rfl

private def seedSweep : Map (Product FilledWedge.{u} (Wide S (d := d))) S.E where
  apply point := evaluateCube S.E
    ((readHorns S before joint target cube.val.1).apply (point.1, point.2.2)) point.2.1.down
  natural point sub := (evaluateCube_natural S.E
    ((readHorns S before joint target cube.val.1).apply (point.1, point.2.2)) point.2.1.down sub).trans
    (congrArg (fun line => evaluateCube S.E line ((representable 1).restrict point.2.1.down sub))
      ((readHorns S before joint target cube.val.1).natural (point.1, point.2.2) sub))

private abbrev cellSweep := regroup.thenMap (readCell S before joint target cube).track

private theorem sweep_agrees :
    (tensor guard (Map.identityMap (Wide S (d := d)))).thenMap (seedSweep S before joint target cube) =
    (tensor boundaryInclusion.{u} (Map.identityMap (Wide S (d := d)))).thenMap (cellSweep S before joint target cube) := by
  apply Map.equal_of_apply_eq
  rintro e ⟨shape, tick, parameter⟩
  exact (congrArg (fun map => map.apply ((shape, tick), parameter)) (readCell S before joint target cube).wall).symm

/-- The actual full globular name, including both checker horns and
    the fifth cell, over the entire exterior cube of choices. -/
def readTrack : Map (Product Globular.{u} (Wide S (d := d))) S.E :=
  descendProduct boundaryInclusion.{u} guard (Wide S (d := d)) (seedSweep S before joint target cube)
    (cellSweep S before joint target cube) (sweep_agrees S before joint target cube)

private theorem track_seed :
    (tensor seedIn (Map.identityMap (Wide S (d := d)))).thenMap (readTrack S before joint target cube) =
    seedSweep S before joint target cube :=
  descendProduct_seed boundaryInclusion.{u} guard _ _ _ _

private theorem track_cell :
    (tensor cellIn (Map.identityMap (Wide S (d := d)))).thenMap (readTrack S before joint target cube) =
    cellSweep S before joint target cube :=
  descendProduct_cell boundaryInclusion.{u} guard _ _ _ _

private def targetSweep : Map (Product Globular.{u} (Wide S (d := d))) V where
  apply point := evaluateCube V (target.line.value (point.1, point.2.2.1)) point.2.1.down
  natural point sub := (evaluateCube_natural V (target.line.value (point.1, point.2.2.1)) point.2.1.down sub).trans
    (congrArg (fun line => evaluateCube V line ((representable 1).restrict point.2.1.down sub))
      (target.line.natural (point.1, point.2.2.1) sub))

/-- The lifted name projects to the whole given downstream trajectory,
    including all exterior parameters. -/
theorem track_projects : (readTrack S before joint target cube).thenMap joint = targetSweep (d := d) S before joint target := by
  apply product_ext boundaryInclusion.{u} guard (Wide S (d := d))
  · refine (congrArg (fun map => map.thenMap joint) (track_seed S before joint target cube)).trans ?_
    apply Map.equal_of_apply_eq
    rintro e ⟨shape, tick, parameter⟩
    have pathRead := congrArg (fun map : Map _ (relativeEnds joint) =>
      (map.apply (shape, parameter)).named) (horns_read S before joint target cube.val.1)
    exact (evaluateCube_map joint ((readHorns S before joint target cube.val.1).apply (shape, parameter)) tick.down).trans
      (congrArg (fun line => evaluateCube V line tick.down) pathRead)
  · exact (congrArg (fun map => map.thenMap joint) (track_cell S before joint target cube)).trans
      (congrArg regroup.thenMap (readCell S before joint target cube).base)

private def closeTime (side : Bool) {A : Context.{u}} : Map (Product A (Parameters (Q S) d)) (Product A (Wide S (d := d))) where
  apply point := (point.1, (signed side, point.2))
  natural _ sub := Prod.ext rfl (Prod.ext (signed_restrict side sub) rfl)

private theorem horn_endpoint (side : Bool) :
    (closeTime (d := d) S side).thenMap (seedSweep S before joint target cube) = changeAt S d (hornEnd S before side) := by
  apply Map.equal_of_apply_eq
  rintro e ⟨shape, parameter⟩
  have endRead := congrArg (fun map : Map _ (relativeEnds joint) =>
    (map.apply (shape, parameter)).point side) (horns_read S before joint target cube.val.1)
  exact (evaluateCube_endpoint S.E ((readHorns S before joint target cube.val.1).apply (shape, parameter)) side).trans endRead

theorem track_start :
    (closeTime (d := d) S false).thenMap (readTrack S before joint target cube) = changeAt S d before.map.value := by
  apply product_ext boundaryInclusion.{u} guard (Parameters (Q S) d)
  · exact (congrArg (closeTime (d := d) S false).thenMap (track_seed S before joint target cube)).trans
      (horn_endpoint S before joint target cube false)
  · exact (congrArg (closeTime (d := d) S false).thenMap (track_cell S before joint target cube)).trans
      (readCell S before joint target cube).cap

/-- At the upper time face the whole two-horn seed is exactly the
    checker-selected seed, even with exterior parameters. -/
theorem track_upper_horns :
    (tensor seedIn (Map.identityMap (Parameters (Q S) d))).thenMap
      ((closeTime (d := d) S true).thenMap (readTrack S before joint target cube)) = changeAt S d (horns S) :=
  (congrArg (closeTime (d := d) S true).thenMap (track_seed S before joint target cube)).trans
    (horn_endpoint S before joint target cube true)

private def wedgeSweep : Map (Product Wedge.{u} (Wide S (d := d))) S.E where
  apply point := (originalWedge S before).apply (point.1, point.2.2.1)
  natural point sub := (originalWedge S before).natural (point.1, point.2.2.1) sub

/-- The original wedge stays stationary during the whole family of
    name movements. -/
theorem track_wedge :
    (tensor wedgeIn (Map.identityMap (Wide S (d := d)))).thenMap (readTrack S before joint target cube) =
    wedgeSweep (d := d) S before := by
  refine (congrArg (tensor namedWedge (Map.identityMap (Wide S (d := d)))).thenMap
    (track_seed S before joint target cube)).trans ?_
  apply Map.equal_of_apply_eq
  rintro e ⟨shape, tick, parameter⟩
  have held := SignatureNativeFilledWedgeChoices.fill_wedge (relativeEndsMap joint)
    (hornRequest S before joint target) (fixedWedge S before) (hornRequestFits S before joint target) cube.val.1
  exact (congrArg (fun map => evaluateCube S.E (map.apply (shape, parameter)) tick.down) held).trans
    (evaluateCube_constant S.E ((originalWedge S before).apply (shape, parameter.1)) tick.down)

private theorem cell_restrict {e : Nat} (sub : CubeSub d e) :
    (tensor (Map.identityMap ClockSquare.{u}) (tensor (Map.identityMap Clock.{u}) (time (Q S) sub))).thenMap
      (cellSweep S before joint target cube) =
    cellSweep S before joint target ((Choices S before joint target).restrict cube sub) := rfl

/-- Restriction in any exterior coordinate gives the same complete
    reassembled track as reading after that restriction. -/
theorem track_restrict {e : Nat} (sub : CubeSub d e) :
    (tensor (Map.identityMap Globular.{u}) (tensor (Map.identityMap Clock.{u}) (time (Q S) sub))).thenMap
      (readTrack S before joint target cube) =
    readTrack S before joint target ((Choices S before joint target).restrict cube sub) := by
  let restricted := (Choices S before joint target).restrict cube sub
  apply product_ext boundaryInclusion.{u} guard (Wide S (d := e))
  · refine (congrArg (tensor (Map.identityMap FilledWedge.{u}) (tensor (Map.identityMap Clock.{u})
      (time (Q S) sub))).thenMap (track_seed S before joint target cube)).trans ?_
    refine Eq.trans ?_ (track_seed S before joint target restricted).symm
    apply Map.equal_of_apply_eq
    rintro n ⟨shape, tick, parameter⟩
    have reads := SignatureNativeFilledWedgeChoices.fill_restrict (relativeEndsMap joint)
      (hornRequest S before joint target) (fixedWedge S before) (hornRequestFits S before joint target)
      cube.val.1 sub
    exact congrArg (fun map => evaluateCube S.E (map.apply (shape, parameter)) tick.down) reads
  · exact (congrArg (tensor (Map.identityMap ClockSquare.{u}) (tensor (Map.identityMap Clock.{u})
      (time (Q S) sub))).thenMap (track_cell S before joint target cube)).trans
      ((cell_restrict S before joint target cube sub).trans (track_cell S before joint target restricted).symm)

variable (index : Map V (Q S)) (baseRead : joint.thenMap index = S.projection)
  (targetIndex : ∀ {e} (point : (Product Globular.{u} (Q S)).At e),
    index.apply (target.line.value point) = (Q S).restrict point.2 CubeSub.weaken)

include baseRead targetIndex in
/-- Read the source arity throughout the entire lifted track when it is
    held by the prescribed joint motion. -/
theorem track_over :
    (readTrack S before joint target cube).thenMap S.projection =
      (snd Globular.{u} (Wide S (d := d))).thenMap
        ((snd Clock.{u} (Parameters (Q S) d)).thenMap (forget (Q S) d)) := by
  refine (congrArg (readTrack S before joint target cube).thenMap baseRead).symm.trans ?_
  refine (congrArg (fun map => map.thenMap index) (track_projects S before joint target cube)).trans ?_
  apply Map.equal_of_apply_eq
  rintro e ⟨shape, tick, parameter⟩
  exact (evaluateCube_map index (target.line.value (shape, parameter.1)) tick.down).trans
    ((congrArg (fun line => evaluateCube (Q S) line tick.down) (targetIndex (shape, parameter.1))).trans
      (evaluateCube_constant (Q S) parameter.1 tick.down))

end WholeTrack

section Vertices

private def noExterior : Map (Q S) (Parameters (Q S) 0) where
  apply point := (point, Quot.mk _ Fin.elim0)
  natural _ _ := Prod.ext rfl (congrArg (Quot.mk _) (funext fun i => Fin.elim0 i))

variable (vertex : (Choices S before joint target).At 0)
  (index : Map V (Q S)) (baseRead : joint.thenMap index = S.projection)
  (targetIndex : ∀ {e} (point : (Product Globular.{u} (Q S)).At e),
    index.apply (target.line.value point) = (Q S).restrict point.2 CubeSub.weaken)

private abbrev asVertex {A : Context.{u}} : Map (Product A (Q S)) (Product A (Parameters (Q S) 0)) :=
  tensor (Map.identityMap A) (noExterior S)

private abbrev upperVertex := (asVertex S).thenMap
  ((closeTime (d := 0) S true).thenMap (readTrack S before joint target vertex))

/-- Every vertex yields an actual selected recorded fifth name, with
    the checker-selected seed and the original source arity. -/
def selectedVertex : Recorded S where
  map := ⟨upperVertex S before joint target vertex, fun point =>
    congrArg (fun map => map.apply ((closeTime (d := 0) S true).apply ((asVertex S).apply point)))
      (track_over S before joint target vertex index baseRead (@targetIndex))⟩
  selected_seed := congrArg (asVertex S).thenMap (track_upper_horns S before joint target vertex)

theorem selectedVertex_projects :
    (selectedVertex S before joint target vertex index baseRead (@targetIndex)).map.value.thenMap joint =
    target.line.endpoint true := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (fun map => map.apply ((closeTime (d := 0) S true).apply ((asVertex S).apply point)))
    (track_projects S before joint target vertex)).trans
      ((evaluateCube_endpoint V (target.line.value point) true).trans (target.line.end_at point true))

end Vertices

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusMovingChoices
