import CubicalSignatureNativeCheckedTorusJointReplacement

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusMovingJoint

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open ConstructorIdentityIntegration (NamedLine)
open SignatureNativeCheckedTorusFifthStrict (CheckedBoundary)
open SignatureNativeCheckedTorusRecordedGuard (horns seedIn cellIn Recorded)
open SignatureNativeCheckedTorusHornReplacement (Original Q atQ wedgeIn hornEnd originalWedge)
open SignatureNativeTorusHornAttachment (FilledWedge namedWedge hornInclusion boundary)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeRawTorusProduct (Wedge ClockSquare Boundary squareBoundary boundaryInclusion)
open SignatureNativeTorusCommonAttachments (globular faceMap)
open SignatureNativePathInputRule (Clock evaluateCube evaluateCube_constant evaluateCube_generic evaluateCube_map
  evaluateCube_natural evaluateCube_endpoint newestClock)
open SignatureNativePrefixRelativeMapSpaces (Product tensor fst snd)
open SignatureNativePrefixCellAttachment (seed glue)
open SignatureNativePrefixCellAttachmentCubes (descendProduct product_ext)
open SignatureNativeKanLeftLifting (Lifts comp productPushout)
open SignatureNativeTorusAttachmentLifting (hornLifts)
open SignatureNativeGuardedCellFilling (pathRequest)
open SignatureMixedFramePullbacks (constantLine)
open SignatureNativeAttachmentCylinder (atClock)
open SignatureNativeTorusSweepMaps (insertEnd)
open SignatureNativeCodeLinePullbacks (Cylinder readLine)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPathFibration (relativeEndsMap relativeEndsKan RelativeEnds)
open BrownMappingPaths (paths constant)

universe u

noncomputable section

section Cylinder

variable {A E : Context.{u}} (line : NamedLine A E)

/-- Interpret a named line at an arbitrary actual clock. -/
def cylinder : Map (Product A Clock.{u}) E where
  apply point := evaluateCube E (line.value point.1) point.2.down
  natural point sub := (evaluateCube_natural E (line.value point.1) point.2.down sub).trans
    (congrArg (fun path => evaluateCube E path ((representable 1).restrict point.2.down sub)) (line.natural point.1 sub))

theorem cylinder_end (side : Bool) : (atClock A side).thenMap (cylinder line) = line.endpoint side :=
  Map.equal_of_apply_eq fun point => (evaluateCube_endpoint E (line.value point) side).trans (line.end_at point side)

end Cylinder

private theorem wedge_lifts (arity : Context.{u}) : Lifts (tensor namedWedge.{u} (Map.identityMap arity)) := by
  let first := seed hornInclusion.{u} (boundary false)
  let second := (boundary true).thenMap first
  have lifted : Lifts ((tensor first (Map.identityMap arity)).thenMap
      (tensor (seed hornInclusion.{u} second) (Map.identityMap arity))) :=
    comp (productPushout hornInclusion.{u} (boundary false) arity (hornLifts arity))
      (productPushout hornInclusion.{u} second arity (hornLifts arity))
  have reads : (tensor first (Map.identityMap arity)).thenMap
      (tensor (seed hornInclusion.{u} second) (Map.identityMap arity)) = tensor namedWedge.{u} (Map.identityMap arity) := rfl
  rw [← reads]
  intro E B over kan start goal fits
  exact lifted over kan start goal fits

variable (S : CheckedBoundary.{u}) (before : Original S) {V : Context.{u}} (joint : Map S.E V)

private abbrev attachmentDomain := Product Globular.{u} (Q S)
private abbrev seedDomain := Product FilledWedge.{u} (Q S)
private abbrev wedgeDomain := Product Wedge.{u} (Q S)

/-- The downstream diagram supplies the whole joint line. Its lower
    name, upper checker horns, and stationary wedge are prescribed. -/
structure Target where
  line : NamedLine (attachmentDomain S) V
  starts : line.endpoint false = before.map.value.thenMap joint
  ends : (atQ S seedIn).thenMap (line.endpoint true) = (horns S).thenMap joint
  wedge : ∀ {d} (point : (wedgeDomain S).At d),
    line.value ((atQ S wedgeIn).apply point) =
      V.restrict (joint.apply ((originalWedge S before).apply point)) CubeSub.weaken

/-- The fixed joint name is the constant-trajectory case. -/
def stationaryTarget (compatible : SignatureNativeCheckedTorusJointReplacement.Compatible S before joint) :
    Target S before joint where
  line := constantLine (before.map.value.thenMap joint)
  starts := rfl
  ends := compatible.symm
  wedge _ := rfl

variable (target : Target S before joint) (kan : Kan Cofibrations.original joint)

private abbrev seedLine := target.line.substitute (atQ S seedIn)

private theorem horn_caps (side : Bool) : (hornEnd S before side).thenMap joint =
    (seedLine S before joint target).endpoint side := by
  cases side
  · exact congrArg (atQ S seedIn).thenMap target.starts.symm
  · exact target.ends.symm

private abbrev request := pathRequest joint (seedLine S before joint target) (hornEnd S before)
  (horn_caps S before joint target)

private abbrev fixed := (originalWedge S before).thenMap (constant S.E)

private theorem cap_wedge (side : Bool) :
    (atQ S namedWedge).thenMap (hornEnd S before side) = originalWedge S before := by
  cases side
  · rfl
  · exact before.wedge.symm

private theorem wedge_fits : (fixed S before).thenMap (relativeEndsMap joint) =
    (atQ S namedWedge).thenMap (request S before joint target) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply RelativeEnds.ext joint
  · exact (joint.natural ((originalWedge S before).apply point) CubeSub.weaken).symm.trans (target.wedge point).symm
  · funext side
    exact (restrict_weaken_close S.E ((originalWedge S before).apply point) side).trans
      ((congrArg (fun name => name.apply point) (cap_wedge S before side)).symm)

/-- The prescribed joint request for both horn caps and the fixed wedge. -/
abbrev hornRequest := request S before joint target
abbrev fixedWedge := fixed S before
abbrev hornRequestFits := wedge_fits S before joint target

include kan in
private theorem horn_exists : ∃ lift : Map (seedDomain S) (paths S.E),
    (atQ S namedWedge).thenMap lift = fixed S before ∧
      lift.thenMap (relativeEndsMap joint) = request S before joint target :=
  wedge_lifts (Q S) (relativeEndsMap joint) (relativeEndsKan joint kan)
    (fixed S before) (request S before joint target) (wedge_fits S before joint target)

private abbrev hornPath := Classical.choose (horn_exists S before joint target kan)
private abbrev hornPath_spec := Classical.choose_spec (horn_exists S before joint target kan)

/-- Lift both actual checker horns along the given joint trajectory. -/
def hornLine : NamedLine (seedDomain S) S.E where
  value := (hornPath S before joint target kan).apply
  natural := (hornPath S before joint target kan).natural
  endpoint := hornEnd S before
  end_at point side := congrArg (fun name => (name.apply point).point side) (hornPath_spec S before joint target kan).2

theorem horn_projects {d : Nat} (point : (seedDomain S).At d) :
    joint.apply ((hornLine S before joint target kan).value point) = (seedLine S before joint target).value point :=
  congrArg (fun name => (name.apply point).named) (hornPath_spec S before joint target kan).2

theorem horn_wedge {d : Nat} (point : (wedgeDomain S).At d) :
    (hornLine S before joint target kan).value ((atQ S namedWedge).apply point) =
      S.E.restrict ((originalWedge S before).apply point) CubeSub.weaken :=
  congrArg (fun name => name.apply point) (hornPath_spec S before joint target kan).1

private def moveParameter {A B : Context.{u}} : Map (Product (Product A Clock.{u}) B) (Product (Product A B) Clock.{u}) where
  apply point := ((point.1.1, point.2), point.1.2)
  natural _ _ := rfl

private def regroup {A B : Context.{u}} : Map (Product A (Product Clock.{u} B)) (Product (Product A Clock.{u}) B) where
  apply point := ((point.1, point.2.1), point.2.2)
  natural _ _ := rfl

private def arrange {A B : Context.{u}} : Map (Product (Product A B) Clock.{u}) (Product A (Product Clock.{u} B)) where
  apply point := (point.1.1, (point.2, point.1.2))
  natural _ _ := rfl

private abbrev guard := faceMap globular.{u}
private abbrev wallIn := tensor boundaryInclusion.{u} (Map.identityMap Clock.{u})
private abbrev cap := (atQ S cellIn).thenMap before.map.value

private abbrev walls := moveParameter.thenMap
  ((tensor (atQ S guard) (Map.identityMap Clock.{u})).thenMap (cylinder (hornLine S before joint target kan)))

private abbrev room := moveParameter.thenMap
  ((tensor (atQ S cellIn) (Map.identityMap Clock.{u})).thenMap (cylinder target.line))

/-- The whole prescribed target of the fifth cylinder and its original lower cap. -/
abbrev guardRoom := room S before joint target
abbrev cellCap := cap S before

private theorem walls_over : (walls S before joint target kan).thenMap joint = (atQ S wallIn).thenMap (room S before joint target) := by
  apply Map.equal_of_apply_eq
  rintro d ⟨⟨shape, tick⟩, parameter⟩
  exact (evaluateCube_map joint ((hornLine S before joint target kan).value (guard.apply shape, parameter)) tick.down).trans
    ((congrArg (fun line => evaluateCube V line tick.down) (horn_projects S before joint target kan (guard.apply shape, parameter))).trans
      (congrArg (fun cell => evaluateCube V (target.line.value (cell, parameter)) tick.down)
        (congrArg (fun m => m.apply shape) (glue boundaryInclusion.{u} guard))))

private theorem cap_over : (cap S before).thenMap joint =
    (atQ S (insertEnd ClockSquare.{u} false)).thenMap (room S before joint target) := by
  apply Map.equal_of_apply_eq
  rintro d ⟨shape, parameter⟩
  exact ((evaluateCube_endpoint V (target.line.value (cellIn.apply shape, parameter)) false).trans
    ((target.line.end_at (cellIn.apply shape, parameter) false).trans
      (congrArg (fun map => map.apply (cellIn.apply shape, parameter)) target.starts))).symm

private theorem cap_fits : (atQ S boundaryInclusion.{u}).thenMap (cap S before) =
    (atQ S (insertEnd Boundary.{u} false)).thenMap (walls S before joint target kan) := by
  apply Map.equal_of_apply_eq
  rintro d ⟨shape, parameter⟩
  have faceReads : cellIn.apply (boundaryInclusion.apply shape) = seedIn.apply (guard.apply shape) :=
    (congrArg (fun map : Map Boundary.{u} Globular.{u} => map.apply shape) (glue boundaryInclusion.{u} guard)).symm
  exact (congrArg (fun cell => before.map.value.apply (cell, parameter)) faceReads).trans
    (((evaluateCube_endpoint S.E ((hornLine S before joint target kan).value (guard.apply shape, parameter)) false).trans
      ((hornLine S before joint target kan).end_at (guard.apply shape, parameter) false)).symm)

/-- All choices of the fifth cylinder over the prescribed downstream
    line, with the lifted horn walls and lower cap fixed. -/
abbrev cellChoices := SignatureNativeCylinderLeftLifting.Choices squareBoundary.{u} joint
  (room S before joint target) (walls S before joint target kan) (walls_over S before joint target kan)
  false (cap S before) (cap_over S before joint target) (cap_fits S before joint target kan)

abbrev cellChoicesContracted := SignatureNativeCylinderLeftLifting.choicesContracted squareBoundary.{u} joint
  (room S before joint target) (walls S before joint target kan) (walls_over S before joint target kan)
  false (cap S before) (cap_over S before joint target) (cap_fits S before joint target kan) kan

abbrev readCellChoice {d : Nat} (cube : (cellChoices S before joint target kan).At d) :=
  SignatureNativeCylinderLeftLifting.readCube squareBoundary.{u} joint
    (room S before joint target) (walls S before joint target kan) (walls_over S before joint target kan)
    false (cap S before) (cap_over S before joint target) (cap_fits S before joint target kan) cube

abbrev readCellChoice_restrict {d e : Nat} (cube : (cellChoices S before joint target kan).At d) (sub : CubeSub d e) :=
  SignatureNativeCylinderLeftLifting.readCube_restrict squareBoundary.{u} joint
    (room S before joint target) (walls S before joint target kan) (walls_over S before joint target kan)
    false (cap S before) (cap_over S before joint target) (cap_fits S before joint target kan) cube sub

include kan in
private theorem cell_exists : ∃ chosen : Map (Product (Product ClockSquare.{u} Clock.{u}) (Q S)) S.E,
    chosen.thenMap joint = room S before joint target ∧
      (atQ S wallIn).thenMap chosen = walls S before joint target kan ∧
      (atQ S (insertEnd ClockSquare.{u} false)).thenMap chosen = cap S before :=
  SignatureNativeCylinderLeftLifting.extend squareBoundary.{u} joint (room S before joint target)
    (walls S before joint target kan) (walls_over S before joint target kan) false (cap S before)
    (cap_over S before joint target) (cap_fits S before joint target kan) kan

private abbrev cellBody := Classical.choose (cell_exists S before joint target kan)
private abbrev cellBody_spec := Classical.choose_spec (cell_exists S before joint target kan)
private abbrev wide := Product Clock.{u} (Q S)
private abbrev wideSeed := regroup.thenMap (moveParameter.thenMap (cylinder (hornLine S before joint target kan)))
private abbrev wideCell := regroup.thenMap (cellBody S before joint target kan)

private theorem agree : (tensor guard (Map.identityMap (wide S))).thenMap (wideSeed S before joint target kan) =
    (tensor boundaryInclusion.{u} (Map.identityMap (wide S))).thenMap (wideCell S before joint target kan) := by
  apply Map.equal_of_apply_eq
  rintro d ⟨shape, tick, parameter⟩
  exact (congrArg (fun map => map.apply ((shape, tick), parameter)) (cellBody_spec S before joint target kan).2.1).symm

private abbrev whole := descendProduct boundaryInclusion.{u} guard (wide S)
  (wideSeed S before joint target kan) (wideCell S before joint target kan) (agree S before joint target kan)

/-- Lift the entire prescribed downstream name motion, with the original
    source wedge and the selected two upper checker horns held as data. -/
def track : Map (Product (attachmentDomain S) Clock.{u}) S.E :=
  arrange.thenMap (whole S before joint target kan)

private theorem whole_over : (whole S before joint target kan).thenMap joint =
    regroup.thenMap (moveParameter.thenMap (cylinder target.line)) := by
  apply product_ext boundaryInclusion.{u} guard (wide S)
  · apply Map.equal_of_apply_eq
    rintro d ⟨shape, tick, parameter⟩
    exact (evaluateCube_map joint ((hornLine S before joint target kan).value (shape, parameter)) tick.down).trans
      (congrArg (fun line => evaluateCube V line tick.down) (horn_projects S before joint target kan (shape, parameter)))
  · apply Map.equal_of_apply_eq
    rintro d ⟨shape, tick, parameter⟩
    exact congrArg (fun map => map.apply ((shape, tick), parameter)) (cellBody_spec S before joint target kan).1

theorem track_over : (track S before joint target kan).thenMap joint = cylinder target.line :=
  congrArg arrange.thenMap (whole_over S before joint target kan)

abbrev trackEnd (side : Bool) := (atClock (attachmentDomain S) side).thenMap (track S before joint target kan)

theorem track_seed (side : Bool) : (atQ S seedIn).thenMap (trackEnd S before joint target kan side) = hornEnd S before side :=
  Map.equal_of_apply_eq fun point => congrArg (fun map => map.apply point) (cylinder_end (hornLine S before joint target kan) side)

theorem track_start : trackEnd S before joint target kan false = before.map.value := by
  apply product_ext boundaryInclusion.{u} guard (Q S)
  · exact track_seed S before joint target kan false
  · apply Map.equal_of_apply_eq
    rintro d ⟨shape, parameter⟩
    exact congrArg (fun map => map.apply (shape, parameter)) (cellBody_spec S before joint target kan).2.2

theorem track_wedge : (tensor (atQ S wedgeIn) (Map.identityMap Clock.{u})).thenMap (track S before joint target kan) =
    (fst (wedgeDomain S) Clock.{u}).thenMap (originalWedge S before) := by
  apply Map.equal_of_apply_eq
  rintro d ⟨⟨shape, parameter⟩, tick⟩
  exact (congrArg (fun line => evaluateCube S.E line tick.down) (horn_wedge S before joint target kan (shape, parameter))).trans
    (evaluateCube_constant S.E ((originalWedge S before).apply (shape, parameter)) tick.down)

theorem track_end_over (side : Bool) : (trackEnd S before joint target kan side).thenMap joint = target.line.endpoint side :=
  (congrArg (atClock (attachmentDomain S) side).thenMap (track_over S before joint target kan)).trans
    (cylinder_end target.line side)

private def liftClock (A : Context.{u}) : Map (Cylinder A) (Product A Clock.{u}) where
  apply point := (point.1, ⟨point.2⟩)
  natural _ _ := rfl

/-- Read the lifted cylinder as a whole cubical line with its two literal endpoints. -/
def namedTrack : NamedLine (attachmentDomain S) S.E :=
  readLine ((liftClock (attachmentDomain S)).thenMap (track S before joint target kan))

theorem namedTrack_start : (namedTrack S before joint target kan).endpoint false = before.map.value :=
  track_start S before joint target kan

theorem namedTrack_seed (side : Bool) : (atQ S seedIn).thenMap ((namedTrack S before joint target kan).endpoint side) =
    hornEnd S before side := by
  cases side
  · exact track_seed S before joint target kan false
  · exact track_seed S before joint target kan true

theorem namedTrack_wedge {d : Nat} (point : (wedgeDomain S).At d) :
    (namedTrack S before joint target kan).value ((atQ S wedgeIn).apply point) =
      S.E.restrict ((originalWedge S before).apply point) CubeSub.weaken := by
  let probe : (Product (wedgeDomain S) Clock.{u}).At (d+1) :=
    ⟨(wedgeDomain S).restrict point CubeSub.weaken, ⟨newestClock d⟩⟩
  have located : (⟨(attachmentDomain S).restrict ((atQ S wedgeIn).apply point) CubeSub.weaken,
        ⟨newestClock d⟩⟩ : (Product (attachmentDomain S) Clock.{u}).At (d+1)) =
      (tensor (atQ S wedgeIn) (Map.identityMap Clock.{u})).apply probe :=
    Prod.ext ((atQ S wedgeIn).natural point CubeSub.weaken) rfl
  exact (congrArg (track S before joint target kan).apply located).trans
    ((congrArg (fun map => map.apply probe) (track_wedge S before joint target kan)).trans
      ((originalWedge S before).natural point CubeSub.weaken).symm)

private theorem named_ext {A E : Context.{u}} {one two : NamedLine A E}
    (whole : ∀ {d} (point : A.At d), one.value point = two.value point)
    (ends : ∀ side, one.endpoint side = two.endpoint side) : one = two := by
  have same : @one.value = @two.value := funext fun d => funext fun point => @whole d point
  have endpoints := funext ends
  cases one
  cases two
  cases same
  cases endpoints
  rfl

/-- The lifted named line projects to the prescribed downstream line in
    every exterior cubical degree, including its two endpoint maps. -/
theorem namedTrack_projects : (namedTrack S before joint target kan).map joint = target.line := by
  apply named_ext
  · intro d point
    let probe : (Product (attachmentDomain S) Clock.{u}).At (d+1) :=
      ⟨(attachmentDomain S).restrict point CubeSub.weaken, ⟨newestClock d⟩⟩
    exact (congrArg (fun map => map.apply probe) (track_over S before joint target kan)).trans
      ((congrArg (fun line => evaluateCube V line (newestClock d)) (target.line.natural point CubeSub.weaken).symm).trans
        (evaluateCube_generic V (target.line.value point)))
  · intro side
    cases side
    · exact track_end_over S before joint target kan false
    · exact track_end_over S before joint target kan true

variable (parameter : Map V (Q S)) (projects : joint.thenMap parameter = S.projection)
  (upper_parameter : (target.line.endpoint true).thenMap parameter = snd Globular.{u} (Q S))

/-- The lifted upper member is accepted by the actual checker over all
    prescribed moving downstream values. -/
def selected : Recorded S where
  map := ⟨trackEnd S before joint target kan true, fun point =>
    (congrArg (fun map => map.apply ((trackEnd S before joint target kan true).apply point)) projects).symm.trans
      ((congrArg (fun map => parameter.apply (map.apply point)) (track_end_over S before joint target kan true)).trans
        (congrArg (fun map => map.apply point) upper_parameter))⟩
  selected_seed := track_seed S before joint target kan true

theorem selected_reads : (selected S before joint target kan parameter projects upper_parameter).map.value.thenMap joint =
    target.line.endpoint true := track_end_over S before joint target kan true

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusMovingJoint
