import CubicalSignatureNativeTorusCommonAttachments

namespace NatCubical.Glue.Sections.SignatureNativeTorusSweepMaps

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePathInputRule (Clock)
open SignatureNativeGuardedCellCorners (onePoint Goal corner precompose)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open SignatureNativePointedChoiceFilling (Cube maps restrict)
open SignatureNativeUniverseCotensors (exterior clocks)
open SignatureNativeTorusSquareCubeChart (fuse fuse_restrict fuse_tick fuse_exterior fuse_split)
open SignatureNativeRawTorusProduct (Boundary ClockSquare squareBoundary boundaryInclusion signed)
open SignatureNativeTorusCommonAttachments (base faceMap faceMotion Attach Sweep atEnd atEnd_seed atEnd_square)
open SignatureNativeTorusHornAttachment (FilledWedge)
open SignatureNativePrefixCellAttachment (seed cell glue)
open SignatureNativeAttachmentMappingFamilies (joinCube joinCube_seed joinCube_cell joinCube_ext)
open SignatureAlgebraMapCubes (forget)
open ConstructorIdentityIntegration (NamedLine)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths)
open BrownDenominators (UniformFillers ContractedFibres)
open CubicalMaps (Iso)

universe u

noncomputable section

section Tick

variable {S E : Context.{u}} {rank : Nat}

def curryTick (cube : Cube (Product S Clock.{u}) E rank) : Cube S E (rank+1) where
  apply point := cube.apply ((point.1, ⟨(cubeMap (exterior rank 1)).apply point.2⟩),
    (cubeMap (clocks rank 1)).apply point.2)
  natural point sub := (cube.natural _ sub).trans (congrArg cube.apply
    (Prod.ext (Prod.ext rfl (congrArg ULift.up ((cubeMap (exterior rank 1)).natural point.2 sub)))
      ((cubeMap (clocks rank 1)).natural point.2 sub)))

def uncurryTick (cube : Cube S E (rank+1)) : Cube (Product S Clock.{u}) E rank where
  apply point := cube.apply (point.1.1, fuse point.1.2.down point.2)
  natural point sub := (cube.natural _ sub).trans
    (congrArg cube.apply (Prod.ext rfl (fuse_restrict point.1.2.down point.2 sub)))

theorem uncurry_curry (cube : Cube (Product S Clock.{u}) E rank) : uncurryTick (curryTick cube) = cube :=
  Map.equal_of_apply_eq fun point =>
    congrArg cube.apply (Prod.ext (Prod.ext rfl (congrArg ULift.up (fuse_tick point.1.2.down point.2)))
      (fuse_exterior point.1.2.down point.2))

theorem curry_uncurry (cube : Cube S E (rank+1)) : curryTick (uncurryTick cube) = cube :=
  Map.equal_of_apply_eq fun point => congrArg cube.apply (Prod.ext rfl (fuse_split point.2))

theorem curry_restrict (cube : Cube (Product S Clock.{u}) E rank) {smaller : Nat} (sub : CubeSub rank smaller) :
    restrict (curryTick cube) sub.lift = curryTick (restrict cube sub) := by
  apply Map.equal_of_apply_eq
  rintro d ⟨site, probe⟩
  induction probe using Quot.ind with
  | mk names =>
    change cube.apply ((site, ⟨Quot.mk _ ((exterior rank 1).thenDo (sub.lift.thenDo names))⟩),
          Quot.mk _ ((clocks rank 1).thenDo (sub.lift.thenDo names))) =
      cube.apply ((site, ⟨Quot.mk _ ((exterior smaller 1).thenDo names)⟩),
        Quot.mk _ (sub.thenDo ((clocks smaller 1).thenDo names)))
    have tick : (exterior rank 1).thenDo sub.lift = exterior smaller 1 :=
      funext (Fin.cases rfl (fun name => name.elim0))
    have outer : (clocks rank 1).thenDo sub.lift = sub.thenDo (clocks smaller 1) :=
      weaken_lift sub
    rw [← cube_compose, ← cube_compose (clocks rank 1), tick, outer, cube_compose]

theorem uncurry_restrict (cube : Cube S E (rank+1)) {smaller : Nat} (sub : CubeSub rank smaller) :
    uncurryTick (restrict cube sub.lift) = restrict (uncurryTick cube) sub := by
  calc
    _ = uncurryTick (restrict (curryTick (uncurryTick cube)) sub.lift) :=
      congrArg (fun value => uncurryTick (restrict value sub.lift)) (curry_uncurry cube).symm
    _ = _ := by rw [curry_restrict, uncurry_curry]

def insertEnd (S : Context.{u}) (side : Bool) : Map S (Product S Clock.{u}) :=
  ⟨fun point => (point, signed side), fun _ sub => Prod.ext rfl (SignatureNativeRawTorusProduct.signed_restrict side sub)⟩

theorem curry_end (cube : Cube (Product S Clock.{u}) E rank) (side : Bool) :
    restrict (curryTick cube) (CubeSub.close side) = (precompose (insertEnd S side) E).apply cube := by
  apply Map.equal_of_apply_eq
  rintro d ⟨site, probe⟩
  induction probe using Quot.ind with
  | mk names =>
    change cube.apply ((site, ⟨Quot.mk _ ((exterior rank 1).thenDo ((CubeSub.close side).thenDo names))⟩),
      Quot.mk _ ((clocks rank 1).thenDo ((CubeSub.close side).thenDo names))) =
        cube.apply ((site, signed side), Quot.mk _ names)
    apply congrArg cube.apply
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · apply congrArg ULift.up
      apply congrArg (Quot.mk _)
      funext index
      refine Fin.cases ?_ (fun impossible => nomatch impossible) index
      cases side <;> rfl
    · apply congrArg (Quot.mk _)
      rw [← cube_compose]
      exact congrArg (fun sub : CubeSub rank rank => sub.thenDo names) (weaken_close rank side) |>.trans
        (cube_left_identity names)

end Tick


section Held

variable {K D S E : Context.{u}}

def held (map : Map S E) (rank : Nat) : Cube S E rank := (forget S rank).thenMap map

def heldCubes (map : Map S E) : Map onePoint.{u+1} (maps S E) where
  apply {rank} _ := held map rank
  natural _ _ := rfl

variable (guard : Map K D) (boundary : Map K S) (original : Map S E)

/-- Actual maps out of the parameterized pushout with the entire
    original seed map held constant at every exterior rank. -/
abbrev HeldMaps := (precompose (seed guard boundary) E).pullback (heldCubes original)

abbrev takenCell {rank : Nat} (point : (HeldMaps guard boundary original).At rank) : Cube D E rank :=
  (precompose (cell guard boundary) E).apply point.val.2

theorem taken_guard {rank : Nat} (point : (HeldMaps guard boundary original).At rank) :
    (precompose guard E).apply (takenCell guard boundary original point) =
      held (boundary.thenMap original) rank := by
  have named := congrArg (precompose boundary E).apply point.property
  apply Eq.trans ?_ named
  apply Map.equal_of_apply_eq
  intro d probe
  exact congrArg (fun site => point.val.2.apply (site, probe.2))
    (congrArg (fun map => map.apply probe.1) (glue guard boundary)).symm

variable {rank : Nat} (parameter : onePoint.{u+1}.At rank) (cube : Cube D E rank)
  (fits : (precompose guard E).apply cube = held (boundary.thenMap original) rank)

private def attachCube : (HeldMaps guard boundary original).At rank :=
  ⟨(parameter, joinCube guard boundary (held original rank) cube fits.symm),
    joinCube_seed guard boundary (held original rank) cube fits.symm⟩

private theorem attachCube_cell :
    takenCell guard boundary original (attachCube guard boundary original parameter cube fits) = cube :=
  joinCube_cell guard boundary (held original rank) cube fits.symm

private theorem attachCube_taken (point : (HeldMaps guard boundary original).At rank) :
    attachCube guard boundary original point.val.1 (takenCell guard boundary original point)
      (taken_guard guard boundary original point) = point :=
  Subtype.ext (Prod.ext rfl (joinCube_ext guard boundary
    ((attachCube guard boundary original _ _ _).property.trans point.property.symm)
    (attachCube_cell guard boundary original _ _ _)))

private theorem attachCube_restrict {smaller : Nat} (sub : CubeSub rank smaller)
    (movedFits : (precompose guard E).apply (restrict cube sub) = held (boundary.thenMap original) smaller) :
    (HeldMaps guard boundary original).restrict (attachCube guard boundary original parameter cube fits) sub =
      attachCube guard boundary original (onePoint.restrict parameter sub) (restrict cube sub) movedFits := by
  apply Subtype.ext
  refine Prod.ext rfl (joinCube_ext guard boundary ?_ ?_)
  · exact (congrArg (fun value => restrict value sub) (attachCube guard boundary original _ _ _).property).trans
      (attachCube guard boundary original _ _ _).property.symm
  · exact (congrArg (fun value => restrict value sub) (attachCube_cell guard boundary original _ _ _)).trans
      (attachCube_cell guard boundary original _ _ _).symm

end Held

variable {E : Context.{u}} (original : Map FilledWedge.{u} E)

private abbrev EdgeBoundary :=
  SignatureNativeTorusCells.Boundary (d := 0) (base FilledWedge.{u}) (PUnit.unit : onePoint.{u+1}.At 0)

variable {before after : EdgeBoundary.{u}}
  (motion : SignatureNativeTorusCells.BoundaryMotion before after)

private abbrev movingGuard := tensor boundaryInclusion (Map.identityMap Clock.{u})

abbrev AttachmentMaps (boundary : EdgeBoundary.{u}) :=
  HeldMaps boundaryInclusion (faceMap boundary) original

abbrev SweepMaps := HeldMaps movingGuard (faceMotion motion) original

abbrev squareCorner := corner squareBoundary.{u} (base E)

private def goalOf {rank : Nat} (guard : Cube Boundary.{u} E rank) :
    (Goal squareBoundary.{u} (base E)).At rank :=
  ⟨(held (base ClockSquare.{u}) rank, guard), rfl⟩

def endRequest (boundary : EdgeBoundary.{u}) : Map onePoint.{u+1} (Goal squareBoundary.{u} (base E)) where
  apply {rank} _ := goalOf (held ((faceMap boundary).thenMap original) rank)
  natural _ _ := Subtype.ext rfl

/-- The written sweep is the whole path of requests in the corner
    for the original geometric square and its actual four-face union. -/
def requestLine : NamedLine onePoint.{u+1} (Goal squareBoundary.{u} (base E)) where
  value {rank} _ := goalOf (curryTick (held ((faceMotion motion).thenMap original) rank))
  natural _ sub := Subtype.ext (Prod.ext rfl (curry_restrict _ sub))
  endpoint side := endRequest original (if side then after else before)
  end_at {rank} _ side := Subtype.ext (Prod.ext rfl
    ((curry_end _ side).trans (congrArg (fun (map : Map Boundary.{u} FilledWedge.{u}) => held (map.thenMap original) rank)
      (SignatureNativeTorusCommonAttachments.faceMotion_end motion side))))


abbrev LiftSpan := SignatureNativePathLiftSpans.Lifts (squareCorner (E := E)) (requestLine original motion)
abbrev LiftEnd (side : Bool) := SignatureNativePathLiftSpans.End (squareCorner (E := E)) (requestLine original motion) side

def readSweep : Map (SweepMaps original motion) (LiftSpan original motion) where
  apply point := ⟨(point.val.1, curryTick (takenCell movingGuard (faceMotion motion) original point)),
    Subtype.ext (Prod.ext rfl (congrArg curryTick (taken_guard movingGuard (faceMotion motion) original point)))⟩
  natural point sub := Subtype.ext (Prod.ext rfl (curry_restrict (takenCell movingGuard (faceMotion motion) original point) sub))

private theorem sweep_fits {rank : Nat} (point : (LiftSpan original motion).At rank) :
    (precompose movingGuard E).apply (uncurryTick point.val.2) = held ((faceMotion motion).thenMap original) rank := by
  have guard : (precompose boundaryInclusion E).apply point.val.2 =
      curryTick (held ((faceMotion motion).thenMap original) rank) :=
    congrArg (fun goal : (Goal squareBoundary (base E)).At (rank+1) => goal.val.2) point.property
  exact (congrArg uncurryTick guard).trans (uncurry_curry (held ((faceMotion motion).thenMap original) rank))

def nameSweep : Map (LiftSpan original motion) (SweepMaps original motion) where
  apply point := attachCube movingGuard (faceMotion motion) original point.val.1
    (uncurryTick point.val.2) (sweep_fits original motion point)
  natural point sub := by
    apply Subtype.ext
    refine Prod.ext rfl (joinCube_ext movingGuard (faceMotion motion) ?_ ?_)
    · exact (congrArg (fun value => restrict value sub)
        (attachCube movingGuard (faceMotion motion) original _ _ _).property).trans
        (attachCube movingGuard (faceMotion motion) original _ _ _).property.symm
    · exact ((congrArg (fun value => restrict value sub)
        (attachCube_cell movingGuard (faceMotion motion) original _ _ _)).trans
          (uncurry_restrict point.val.2 sub).symm).trans
        (attachCube_cell movingGuard (faceMotion motion) original _ _ _).symm

/-- A map from the actual sweep with both horns held is exactly a
    whole lift of the original path of square-boundary requests. -/
def sweepIso : Iso (SweepMaps original motion) (LiftSpan original motion) where
  forward := readSweep original motion
  backward := nameSweep original motion
  backward_forward point := by
    apply Subtype.ext
    refine Prod.ext rfl (joinCube_ext movingGuard (faceMotion motion) ?_ ?_)
    · exact ((nameSweep original motion).apply ((readSweep original motion).apply point)).property.trans point.property.symm
    · let mapped := (readSweep original motion).apply point
      exact (attachCube_cell movingGuard (faceMotion motion) original mapped.val.1
        (uncurryTick mapped.val.2) (sweep_fits original motion mapped)).trans
          (uncurry_curry (takenCell movingGuard (faceMotion motion) original point))
  forward_backward point :=
    Subtype.ext (Prod.ext rfl ((congrArg curryTick
      (attachCube_cell movingGuard (faceMotion motion) original point.val.1 (uncurryTick point.val.2)
        (sweep_fits original motion point))).trans (curry_uncurry point.val.2)))

variable (side : Bool)

private abbrev sideBoundary := if side then after else before

def readEnd : Map (AttachmentMaps original (sideBoundary (before := before) (after := after) side)) (LiftEnd original motion side) where
  apply point := ⟨(point.val.1, takenCell boundaryInclusion (faceMap (sideBoundary side)) original point),
    Subtype.ext (Prod.ext rfl (taken_guard boundaryInclusion (faceMap (sideBoundary side)) original point))⟩
  natural _ _ := Subtype.ext rfl

private theorem end_fits {rank : Nat} (point : (LiftEnd original motion side).At rank) :
    (precompose boundaryInclusion E).apply point.val.2 =
      held ((faceMap (sideBoundary (before := before) (after := after) side)).thenMap original) rank :=
  congrArg (fun goal => goal.val.2) point.property

def nameEnd : Map (LiftEnd original motion side) (AttachmentMaps original (sideBoundary (before := before) (after := after) side)) where
  apply point := attachCube boundaryInclusion (faceMap (sideBoundary side)) original point.val.1 point.val.2
    (end_fits original motion side point)
  natural point sub := attachCube_restrict boundaryInclusion (faceMap (sideBoundary side)) original _ _ _ sub
    (end_fits original motion side ((LiftEnd original motion side).restrict point sub))

/-- Both end attachments give the literal fibres of the prescribed
    square path at its actual signed ends. -/
def endIso : Iso (AttachmentMaps original (sideBoundary (before := before) (after := after) side)) (LiftEnd original motion side) where
  forward := readEnd original motion side
  backward := nameEnd original motion side
  backward_forward := attachCube_taken boundaryInclusion (faceMap (sideBoundary side)) original
  forward_backward point := Subtype.ext (Prod.ext rfl (attachCube_cell boundaryInclusion (faceMap (sideBoundary side))
    original point.val.1 point.val.2 (end_fits original motion side point)))

/-- Restriction along the actual signed attaching map outside the
    fixed pair of recorded horns. -/
def restrictEnd : Map (SweepMaps original motion) (AttachmentMaps original (sideBoundary (before := before) (after := after) side)) where
  apply point := ⟨(point.val.1, (precompose (atEnd motion side) E).apply point.val.2),
    (congrArg (fun map => (precompose map E).apply point.val.2) (atEnd_seed motion side)).trans point.property⟩
  natural _ _ := Subtype.ext rfl

theorem restrictEnd_commutes :
    (sweepIso original motion).forward.thenMap (SignatureNativePathLiftSpans.atEnd _ (requestLine original motion) side) =
      (restrictEnd original motion side).thenMap (endIso original motion side).forward := by
  apply Map.equal_of_apply_eq
  intro rank point
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change restrict (curryTick (takenCell movingGuard (faceMotion motion) original point)) (CubeSub.close side) =
    takenCell boundaryInclusion (faceMap (sideBoundary side)) original ((restrictEnd original motion side).apply point)
  refine (curry_end (takenCell movingGuard (faceMotion motion) original point) side).trans ?_
  exact (congrArg (fun map => (precompose map E).apply point.val.2) (atEnd_square motion side)).symm

/-- Each restriction along the actual sweep attachment has original
    uniform lifting at all exterior ranks, transferred along the exact
    chart of mapping presheaves. -/
def uniform (kan : Kan Cofibrations.original (base E)) :
    UniformFillers (over := restrictEnd original motion side) Cofibrations.original :=
  let whole := sweepIso original motion
  let endChart := endIso original motion side
  let liftedEnd := SignatureNativePathLiftSpans.atEnd _ (requestLine original motion) side
  let commute := restrictEnd_commutes original motion side
  UniformFillers.retract (larger := liftedEnd)
    { intoDomain := whole.forward
      backDomain := whole.backward
      intoBase := endChart.forward
      backBase := endChart.backward
      intoSquare := fun point => congrArg (fun map => map.apply point) commute
      backSquare := fun point =>
        (endChart.backward_forward ((restrictEnd original motion side).apply (whole.backward.apply point))).symm.trans
          ((congrArg endChart.backward.apply (congrArg (fun map => map.apply (whole.backward.apply point)) commute).symm).trans
            (congrArg (fun value => endChart.backward.apply (liftedEnd.apply value)) (whole.forward_backward point)))
      domainCancel := whole.backward_forward
      baseCancel := endChart.backward_forward }
    (SignatureNativePathLiftSpans.uniform _ (requestLine original motion)
      (SignatureNativeGuardedCellCornerKan.kan _ _ kan) side)

def contracted (kan : Kan Cofibrations.original (base E)) :
    ContractedFibres (restrictEnd original motion side) :=
  (uniform original motion side kan).contractedFibres

end
end NatCubical.Glue.Sections.SignatureNativeTorusSweepMaps
