import CubicalSignatureNativeCheckedTorusHornReplacement
import CubicalSignatureNativeCheckedTorusRecordedArrows
import CubicalSignatureNativeJointMappingPathFactorization

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusJointReplacement

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeCheckedTorusFifthStrict (CheckedBoundary Diagram)
open SignatureNativeCheckedTorusRecordedGuard (horns seedIn cellIn Recorded)
open SignatureNativeCheckedTorusHornReplacement (Original Q atQ wedgeIn hornEnd originalWedge)
open SignatureNativeTorusHornAttachment (FilledWedge namedWedge hornInclusion boundary)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeRawTorusProduct (Wedge ClockSquare Boundary squareBoundary boundaryInclusion)
open SignatureNativeTorusCommonAttachments (globular faceMap)
open SignatureNativePathInputRule (Clock evaluateCube evaluateCube_constant newestClock)
open SignatureNativePrefixRelativeMapSpaces (Product tensor fst snd)
open SignatureNativePrefixCellAttachment (seed glue)
open SignatureNativePrefixCellAttachmentCubes (descendProduct product_ext)
open SignatureNativeKanLeftLifting (Lifts comp productPushout)
open SignatureNativeTorusAttachmentLifting (hornLifts)
open SignatureNativeGuardedCellFilling (pathRequest)
open SignatureMixedFramePullbacks (constantLine)
open SignatureNativeAttachmentCylinder (atClock fromMotion fromMotion_over fromMotion_end)
open SignatureNativeTorusSweepMaps (insertEnd)
open SignatureNativeCodeLinePullbacks (Cylinder readLine)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPathFibration (relativeEndsMap relativeEndsKan RelativeEnds)
open BrownMappingPaths (paths constant)

universe u x y

noncomputable section

private theorem wedge_lifts (Q : Context.{u}) : Lifts (tensor namedWedge.{u} (Map.identityMap Q)) := by
  let first := seed hornInclusion.{u} (boundary false)
  let later := (boundary true).thenMap first
  have fact : Lifts ((tensor first (Map.identityMap Q)).thenMap
      (tensor (seed hornInclusion.{u} later) (Map.identityMap Q))) :=
    comp (productPushout hornInclusion.{u} (boundary false) Q (hornLifts Q))
      (productPushout hornInclusion.{u} later Q (hornLifts Q))
  have reads : (tensor first (Map.identityMap Q)).thenMap
      (tensor (seed hornInclusion.{u} later) (Map.identityMap Q)) = tensor namedWedge.{u} (Map.identityMap Q) := rfl
  rw [← reads]
  intro U V over kan start goal fits
  exact fact over kan start goal fits

variable (S : CheckedBoundary.{u}) (old : Original S)
  {V : Context.{u}} (joint : Map S.E V) (kan : Kan Cofibrations.original joint)

abbrev destination := old.map.value.thenMap joint
private abbrev seedGoal := (atQ S seedIn).thenMap (destination S old joint)

/-- A joint comparison can keep the recorded target seed fixed exactly
    when the selected original checker seed has the prescribed image. -/
abbrev Compatible := (horns S).thenMap joint = seedGoal S old joint

variable (compatible : Compatible S old joint)

include compatible in
private theorem horn_over (sign : Bool) : (hornEnd S old sign).thenMap joint = seedGoal S old joint := by
  cases sign
  · rfl
  · exact compatible

private theorem horn_wedge (sign : Bool) : (atQ S namedWedge).thenMap (hornEnd S old sign) = originalWedge S old := by
  cases sign
  · rfl
  · exact old.wedge.symm

private abbrev goal := pathRequest joint (constantLine (seedGoal S old joint)) (hornEnd S old)
  (horn_over S old joint compatible)

private abbrev fixed := (originalWedge S old).thenMap (constant S.E)

private theorem wedge_fits : (fixed S old).thenMap (relativeEndsMap joint) =
    (atQ S namedWedge).thenMap (goal S old joint compatible) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply RelativeEnds.ext joint
  · exact (joint.natural ((originalWedge S old).apply point) CubeSub.weaken).symm
  · funext sign
    exact (restrict_weaken_close S.E ((originalWedge S old).apply point) sign).trans
      ((congrArg (fun name => name.apply point) (horn_wedge S old sign)).symm)

include kan in
private theorem horn_exists : ∃ path : Map (Product FilledWedge.{u} (Q S)) (paths S.E),
    (atQ S namedWedge).thenMap path = fixed S old ∧
      path.thenMap (relativeEndsMap joint) = goal S old joint compatible :=
  wedge_lifts (Q S) (relativeEndsMap joint) (relativeEndsKan joint kan)
    (fixed S old) (goal S old joint compatible) (wedge_fits S old joint compatible)

private abbrev hornPath := Classical.choose (horn_exists S old joint kan compatible)
private abbrev hornPath_spec := Classical.choose_spec (horn_exists S old joint kan compatible)

/-- Both actual checker horns move inside the fibre of the whole
    joint target name, holding the original wedge stationary. -/
def hornTrack : RelativeMapHomotopy (seedGoal S old joint) joint where
  line := (hornPath S old joint kan compatible).apply
  natural := (hornPath S old joint kan compatible).natural
  lineAt point := congrArg (fun map => (map.apply point).named) (hornPath_spec S old joint kan compatible).2

theorem hornTrack_end (sign : Bool) : ((hornTrack S old joint kan compatible).atEnd sign).value = hornEnd S old sign :=
  Map.equal_of_apply_eq fun point => congrArg (fun map => (map.apply point).point sign) (hornPath_spec S old joint kan compatible).2

private theorem hornTrack_wedge {d : Nat} (point : (Product Wedge.{u} (Q S)).At d) :
    (hornTrack S old joint kan compatible).line ((atQ S namedWedge).apply point) =
      S.E.restrict ((originalWedge S old).apply point) CubeSub.weaken :=
  congrArg (fun map => map.apply point) (hornPath_spec S old joint kan compatible).1

private def moveClock {Z A : Context.{u}} : Map (Product (Product Z Clock.{u}) A) (Product (Product Z A) Clock.{u}) where
  apply x := ((x.1.1, x.2), x.1.2)
  natural _ _ := rfl

private def regroup {Z A : Context.{u}} : Map (Product Z (Product Clock.{u} A)) (Product (Product Z Clock.{u}) A) where
  apply x := ((x.1, x.2.1), x.2.2)
  natural _ _ := rfl

private def arrange {Z A : Context.{u}} : Map (Product (Product Z A) Clock.{u}) (Product Z (Product Clock.{u} A)) where
  apply x := (x.1.1, (x.2, x.1.2))
  natural _ _ := rfl

private abbrev constantTarget {Z A V : Context.{u}} (name : Map (Product Z A) V) : Map (Product (Product Z Clock.{u}) A) V :=
  (moveClock.thenMap (fst (Product Z A) Clock)).thenMap name

private abbrev hornBody := moveClock.thenMap (fromMotion (hornTrack S old joint kan compatible))

private theorem hornBody_over : (hornBody S old joint kan compatible).thenMap joint = constantTarget (seedGoal S old joint) :=
  congrArg moveClock.thenMap (fromMotion_over (hornTrack S old joint kan compatible))

private theorem hornBody_end (sign : Bool) :
    (atQ S (insertEnd FilledWedge.{u} sign)).thenMap (hornBody S old joint kan compatible) = hornEnd S old sign :=
  (fromMotion_end (hornTrack S old joint kan compatible) sign).trans (hornTrack_end S old joint kan compatible sign)

private theorem hornBody_wedge :
    (atQ S (tensor namedWedge.{u} (Map.identityMap Clock.{u}))).thenMap (hornBody S old joint kan compatible) =
      constantTarget (originalWedge S old) := by
  apply Map.equal_of_apply_eq
  rintro d ⟨⟨wedge, clock⟩, point⟩
  exact (congrArg (fun line => evaluateCube S.E line clock.down) (hornTrack_wedge S old joint kan compatible (wedge, point))).trans
    (evaluateCube_constant S.E ((originalWedge S old).apply (wedge, point)) clock.down)

private abbrev guard := faceMap globular.{u}
private abbrev wholeGuard := tensor guard (Map.identityMap Clock.{u})
private abbrev wallIn := tensor boundaryInclusion.{u} (Map.identityMap Clock.{u})
private abbrev walls := (atQ S wholeGuard).thenMap (hornBody S old joint kan compatible)
private abbrev cap := (atQ S cellIn).thenMap old.map.value
private abbrev room := constantTarget ((atQ S cellIn).thenMap (destination S old joint))

private theorem walls_over : (walls S old joint kan compatible).thenMap joint = (atQ S wallIn).thenMap (room S old joint) :=
  (congrArg (atQ S wholeGuard).thenMap (hornBody_over S old joint kan compatible)).trans
    (congrArg (fun name => constantTarget ((atQ S name).thenMap (destination S old joint)))
      (glue boundaryInclusion.{u} guard))

private theorem cap_fits : (atQ S boundaryInclusion.{u}).thenMap (cap S old) =
    (atQ S (insertEnd Boundary.{u} false)).thenMap (walls S old joint kan compatible) :=
  (congrArg (fun name => (atQ S name).thenMap old.map.value) (glue boundaryInclusion.{u} guard).symm).trans
    (congrArg (atQ S guard).thenMap (hornBody_end S old joint kan compatible false).symm)

private theorem cell_exists :
    ∃ track : Map (Product (Product ClockSquare.{u} Clock.{u}) (Q S)) S.E,
      track.thenMap joint = room S old joint ∧
      (atQ S wallIn).thenMap track = walls S old joint kan compatible ∧
      (atQ S (insertEnd ClockSquare.{u} false)).thenMap track = cap S old :=
  SignatureNativeCylinderLeftLifting.extend squareBoundary.{u} joint (room S old joint)
    (walls S old joint kan compatible) (walls_over S old joint kan compatible)
    false (cap S old) rfl (cap_fits S old joint kan compatible) kan

private abbrev cellBody := Classical.choose (cell_exists S old joint kan compatible)
private abbrev cellBody_spec := Classical.choose_spec (cell_exists S old joint kan compatible)

private abbrev wide := Product Clock.{u} (Q S)
private abbrev wideSeed := regroup.thenMap (hornBody S old joint kan compatible)
private abbrev wideCell := regroup.thenMap (cellBody S old joint kan compatible)

private theorem agree :
    (tensor guard (Map.identityMap (wide S))).thenMap (wideSeed S old joint kan compatible) =
      (tensor boundaryInclusion.{u} (Map.identityMap (wide S))).thenMap (wideCell S old joint kan compatible) :=
  congrArg regroup.thenMap (cellBody_spec S old joint kan compatible).2.1.symm

private abbrev whole := descendProduct boundaryInclusion.{u} guard (wide S) (wideSeed S old joint kan compatible)
  (wideCell S old joint kan compatible) (agree S old joint kan compatible)

private theorem whole_over : (whole S old joint kan compatible).thenMap joint =
    (tensor (Map.identityMap Globular.{u}) (snd Clock.{u} (Q S))).thenMap (destination S old joint) := by
  apply product_ext boundaryInclusion.{u} guard (wide S)
  · exact congrArg regroup.thenMap (hornBody_over S old joint kan compatible)
  · exact congrArg regroup.thenMap (cellBody_spec S old joint kan compatible).1

/-- Rename the full apex while its images under the joint target map
    stay exactly those of the original recorded apex. -/
def track : Map (Product (Product Globular.{u} (Q S)) Clock.{u}) S.E :=
  arrange.thenMap (whole S old joint kan compatible)

theorem track_over : (track S old joint kan compatible).thenMap joint =
    (fst (Product Globular.{u} (Q S)) Clock.{u}).thenMap (destination S old joint) :=
  congrArg arrange.thenMap (whole_over S old joint kan compatible)

theorem track_wedge :
    (tensor (atQ S wedgeIn) (Map.identityMap Clock.{u})).thenMap (track S old joint kan compatible) =
      (fst (Product Wedge.{u} (Q S)) Clock.{u}).thenMap (originalWedge S old) :=
  congrArg (fun before => arrange.thenMap (regroup.thenMap before)) (hornBody_wedge S old joint kan compatible)

abbrev trackEnd (sign : Bool) := (atClock (Product Globular.{u} (Q S)) sign).thenMap (track S old joint kan compatible)

theorem end_horns (sign : Bool) : (atQ S seedIn).thenMap (trackEnd S old joint kan compatible sign) = hornEnd S old sign :=
  hornBody_end S old joint kan compatible sign

theorem track_start : trackEnd S old joint kan compatible false = old.map.value := by
  apply product_ext boundaryInclusion.{u} guard (Q S)
  · exact end_horns S old joint kan compatible false
  · exact (cellBody_spec S old joint kan compatible).2.2

theorem end_preserved (sign : Bool) : (trackEnd S old joint kan compatible sign).thenMap joint = destination S old joint :=
  congrArg (atClock (Product Globular.{u} (Q S)) sign).thenMap (track_over S old joint kan compatible)

private abbrev domain := Product Globular.{u} (Q S)

private def liftClock (A : Context.{u}) : Map (Cylinder A) (Product A Clock.{u}) where
  apply point := (point.1, ⟨point.2⟩)
  natural _ _ := rfl

private abbrev readTrack := readLine ((liftClock (domain S)).thenMap (track S old joint kan compatible))

/-- The common lifting is a relative path over the literal joint target. -/
def jointLine : RelativeMapHomotopy (destination S old joint) joint where
  line point := (readTrack S old joint kan compatible).value point
  natural point sub := (readTrack S old joint kan compatible).natural point sub
  lineAt {d} point :=
    (congrArg (fun map => map.apply ((domain S).restrict point CubeSub.weaken, ⟨newestClock d⟩))
      (track_over S old joint kan compatible)).trans ((destination S old joint).natural point CubeSub.weaken).symm

theorem jointLine_end (side : Bool) :
    ((jointLine S old joint kan compatible).atEnd side).value = trackEnd S old joint kan compatible side :=
  Map.equal_of_apply_eq fun point => (readTrack S old joint kan compatible).end_at point side

variable (parameter : Map V (Q S)) (keeps : joint.thenMap parameter = S.projection)

/-- The upper name belongs to the actual checked fifth code, retains
    its original display, and still targets the original whole joint name. -/
def selected : Recorded S where
  map := ⟨trackEnd S old joint kan compatible true, fun point =>
    (congrArg (fun map => map.apply ((trackEnd S old joint kan compatible true).apply point)) keeps).symm.trans
      ((congrArg (fun map => parameter.apply (map.apply point)) (end_preserved S old joint kan compatible true)).trans
        ((congrArg (fun map => map.apply (old.map.value.apply point)) keeps).trans (old.map.over point)))⟩
  selected_seed := end_horns S old joint kan compatible true

variable {T : Context.{u}} (leg : Map V T)

/-- Every recorded leg of the joint target remains strictly unchanged. -/
theorem selected_leg : (selected S old joint kan compatible parameter keeps).map.value.thenMap (joint.thenMap leg) =
    old.map.value.thenMap (joint.thenMap leg) :=
  congrArg (fun map => map.thenMap leg) (end_preserved S old joint kan compatible true)

/-- The same relative path over the original checked display projection. -/
def displayLine : RelativeMapHomotopy (snd Globular.{u} (Q S)) S.projection where
  line := (jointLine S old joint kan compatible).line
  natural := (jointLine S old joint kan compatible).natural
  lineAt point :=
    (congrArg (fun map => map.apply ((jointLine S old joint kan compatible).line point)) keeps).symm.trans
      ((congrArg parameter.apply ((jointLine S old joint kan compatible).lineAt point)).trans
        ((parameter.natural ((destination S old joint).apply point) CubeSub.weaken).symm.trans
          (congrArg (fun q => (Q S).restrict q CubeSub.weaken)
            ((congrArg (fun map => map.apply (old.map.value.apply point)) keeps).trans (old.map.over point)))))

theorem displayLine_start : ((displayLine S old joint kan compatible parameter keeps).atEnd false).value = old.map.value :=
  (jointLine_end S old joint kan compatible false).trans (track_start S old joint kan compatible)

theorem displayLine_selected : ((displayLine S old joint kan compatible parameter keeps).atEnd true).value =
    (selected S old joint kan compatible parameter keeps).map.value := jointLine_end S old joint kan compatible true

theorem displayLine_wedge {d : Nat} (point : (Product Wedge.{u} (Q S)).At d) :
    (displayLine S old joint kan compatible parameter keeps).line ((atQ S wedgeIn).apply point) =
      S.E.restrict ((originalWedge S old).apply point) CubeSub.weaken :=
  let probe : (Product (Product Wedge.{u} (Q S)) Clock.{u}).At (d+1) :=
    ⟨(Product Wedge.{u} (Q S)).restrict point CubeSub.weaken, ⟨newestClock d⟩⟩
  (congrArg (fun arg => (track S old joint kan compatible).apply (arg, ⟨newestClock d⟩))
    ((atQ S wedgeIn).natural point CubeSub.weaken)).trans
      ((congrArg (fun map => map.apply probe) (track_wedge S old joint kan compatible)).trans
        ((originalWedge S old).natural point CubeSub.weaken).symm)

theorem displayLine_leg {d : Nat} (point : (domain S).At d) :
    (joint.thenMap leg).apply ((displayLine S old joint kan compatible parameter keeps).line point) =
      T.restrict ((old.map.value.thenMap (joint.thenMap leg)).apply point) CubeSub.weaken :=
  (congrArg leg.apply ((jointLine S old joint kan compatible).lineAt point)).trans
    (leg.natural ((destination S old joint).apply point) CubeSub.weaken).symm

section RecordedRoof

open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow)

variable {C : SortCategory.{x,y}} (D : Diagram.{u,x,y} C) (apex : C.Obj)
  (before : Original (D.object apex)) (left right : RecordedModel D)
  (f : C.Hom apex left.old) (g : C.Hom apex right.old)

variable {Target : Context.{u}} (together : Map (D.object apex).E Target)
  (chosen : Kan Cofibrations.original together) (fits : Compatible (D.object apex) before together)
  (toApex : Map Target (Q (D.object apex))) (overApex : together.thenMap toApex = (D.object apex).projection)

/-- The middle object of a strict selected roof lifted on the original
    checked display. The base model has not been reselected. -/
def roofApex : RecordedModel D :=
  ⟨apex, selected (D.object apex) before together chosen fits toApex overApex⟩

variable (toLeft : Map Target (D.object left.old).E) (toRight : Map Target (D.object right.old).E)
  (leftComponent : together.thenMap toLeft = (D.family f).value)
  (rightComponent : together.thenMap toRight = (D.family g).value)

variable (leftRead : before.map.value.thenMap (D.family f).value =
    (tensor (Map.identityMap Globular.{u}) (D.base f)).thenMap left.geometry.map.value)
  (rightRead : before.map.value.thenMap (D.family g).value =
    (tensor (Map.identityMap Globular.{u}) (D.base g)).thenMap right.geometry.map.value)

/-- Lift the left leg with the original underlying arrow and the
    prescribed entire target name. -/
def liftLeft : RecordedArrow D (roofApex D apex before together chosen fits toApex overApex) left where
  old := f
  agrees :=
    let name := (roofApex D apex before together chosen fits toApex overApex).geometry.map.value
    (congrArg name.thenMap leftComponent.symm).trans
      ((selected_leg (D.object apex) before together chosen fits toApex overApex toLeft).trans
        ((congrArg before.map.value.thenMap leftComponent).trans leftRead))

/-- Lift the right leg in the very same selected apex. -/
def liftRight : RecordedArrow D (roofApex D apex before together chosen fits toApex overApex) right where
  old := g
  agrees :=
    let name := (roofApex D apex before together chosen fits toApex overApex).geometry.map.value
    (congrArg name.thenMap rightComponent.symm).trans
      ((selected_leg (D.object apex) before together chosen fits toApex overApex toRight).trans
        ((congrArg before.map.value.thenMap rightComponent).trans rightRead))

theorem liftLeft_old : (liftLeft D apex before left f together chosen fits toApex overApex toLeft leftComponent leftRead).old = f := rfl

theorem liftRight_old : (liftRight D apex before right g together chosen fits toApex overApex toRight rightComponent rightRead).old = g := rfl

end RecordedRoof

section LiteralMatchingRequests

open SignatureNativeCheckedTorusRecordedArrows (RecordedModel PreservesHorns)
open SignatureNativeTorusCheckedHornNames (selected_over)

variable {C : SortCategory.{x,y}} (D : Diagram.{u,x,y} C) {apex target : C.Obj} (arrow : C.Hom apex target)

private abbrev matching := (D.base arrow).pullback (D.object target).projection
private abbrev matchingBase := (D.base arrow).pullbackForget (D.object target).projection
private abbrev matchingValue := (D.base arrow).pullbackProjection (D.object target).projection

private def matchLeg : Map (D.object apex).E (matching D arrow) where
  apply point := ⟨((D.family arrow).value.apply point, (D.object apex).projection.apply point), ((D.family arrow).over point).symm⟩
  natural point sub := Subtype.ext (Prod.ext ((D.family arrow).value.natural point sub) ((D.object apex).projection.natural point sub))

variable {left right : RecordedModel D} (f : C.Hom apex left.old) (g : C.Hom apex right.old)

/-- The simultaneous request is the pullback of the two literal
    matching requests over the original apex arity. -/
abbrev JointTarget := (matchingBase D f).pullback (matchingBase D g)

def jointMap : Map (D.object apex).E (JointTarget D f g) where
  apply point := ⟨((matchLeg D g).apply point, (matchLeg D f).apply point), rfl⟩
  natural point sub := Subtype.ext (Prod.ext ((matchLeg D g).natural point sub) ((matchLeg D f).natural point sub))

def jointLeft : Map (JointTarget D f g) (D.object left.old).E :=
  ((matchingBase D f).pullbackForget (matchingBase D g)).thenMap (matchingValue D f)

def jointRight : Map (JointTarget D f g) (D.object right.old).E :=
  ((matchingBase D f).pullbackProjection (matchingBase D g)).thenMap (matchingValue D g)

def jointBase : Map (JointTarget D f g) (Q (D.object apex)) :=
  ((matchingBase D f).pullbackForget (matchingBase D g)).thenMap (matchingBase D f)

theorem joint_left : (jointMap D f g).thenMap (jointLeft D f g) = (D.family f).value := rfl

theorem joint_right : (jointMap D f g).thenMap (jointRight D f g) = (D.family g).value := rfl

theorem joint_base : (jointMap D f g).thenMap (jointBase D f g) = (D.object apex).projection := rfl

variable (before : Original (D.object apex))
  (leftRead : before.map.value.thenMap (D.family f).value =
    (tensor (Map.identityMap Globular.{u}) (D.base f)).thenMap left.geometry.map.value)
  (rightRead : before.map.value.thenMap (D.family g).value =
    (tensor (Map.identityMap Globular.{u}) (D.base g)).thenMap right.geometry.map.value)

include leftRead in
private theorem left_horns : (seedGoal (D.object apex) before (jointMap D f g)).thenMap (jointLeft D f g) =
    (tensor (Map.identityMap FilledWedge.{u}) (D.base f)).thenMap (horns (D.object left.old)) :=
  (congrArg ((atQ (D.object apex) seedIn).thenMap) leftRead).trans
    (congrArg (tensor (Map.identityMap FilledWedge.{u}) (D.base f)).thenMap left.geometry.selected_seed)

include rightRead in
private theorem right_horns : (seedGoal (D.object apex) before (jointMap D f g)).thenMap (jointRight D f g) =
    (tensor (Map.identityMap FilledWedge.{u}) (D.base g)).thenMap (horns (D.object right.old)) :=
  (congrArg ((atQ (D.object apex) seedIn).thenMap) rightRead).trans
    (congrArg (tensor (Map.identityMap FilledWedge.{u}) (D.base g)).thenMap right.geometry.selected_seed)

include leftRead rightRead in
/-- For an original roof with selected endpoints, compatibility with
    the joint target names is exactly strict preservation of both
    checker-selected two-horn seeds. -/
theorem joint_compatible_iff : Compatible (D.object apex) before (jointMap D f g) ↔
    PreservesHorns (D.object apex) (D.object left.old) (D.base f) (D.family f).value ∧
      PreservesHorns (D.object apex) (D.object right.old) (D.base g) (D.family g).value := by
  constructor
  · intro compatible
    exact ⟨(congrArg (fun map => map.thenMap (jointLeft D f g)) compatible).trans (left_horns D f g before leftRead),
      (congrArg (fun map => map.thenMap (jointRight D f g)) compatible).trans (right_horns D f g before rightRead)⟩
  · rintro ⟨leftFixed, rightFixed⟩
    apply Map.equal_of_apply_eq
    intro d point
    have base := (congrArg (fun map => map.apply point) (selected_over (D.object apex).reader)).trans
      (before.map.over (seedIn.apply point.1, point.2)).symm
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext (Prod.ext
        (congrArg (fun map => map.apply point) (rightFixed.trans (right_horns D f g before rightRead).symm)) base)
    · exact Subtype.ext (Prod.ext
        (congrArg (fun map => map.apply point) (leftFixed.trans (left_horns D f g before leftRead).symm)) base)

variable (jointKan : Kan Cofibrations.original (jointMap D f g))
  (leftFixed : PreservesHorns (D.object apex) (D.object left.old) (D.base f) (D.family f).value)
  (rightFixed : PreservesHorns (D.object apex) (D.object right.old) (D.base g) (D.family g).value)

private abbrev compatibleRoof := (joint_compatible_iff D f g before leftRead rightRead).mpr ⟨leftFixed, rightFixed⟩

abbrev canonicalApex := roofApex D apex before (jointMap D f g) jointKan
  (compatibleRoof D f g before leftRead rightRead leftFixed rightFixed) (jointBase D f g) (joint_base D f g)

abbrev canonicalLeft := liftLeft D apex before left f (jointMap D f g) jointKan
  (compatibleRoof D f g before leftRead rightRead leftFixed rightFixed) (jointBase D f g) (joint_base D f g)
  (jointLeft D f g) (joint_left D f g) leftRead

abbrev canonicalRight := liftRight D apex before right g (jointMap D f g) jointKan
  (compatibleRoof D f g before leftRead rightRead leftFixed rightFixed) (jointBase D f g) (joint_base D f g)
  (jointRight D f g) (joint_right D f g) rightRead

theorem canonical_left_old : (canonicalLeft D f g before leftRead rightRead jointKan leftFixed rightFixed).old = f := rfl

theorem canonical_right_old : (canonicalRight D f g before leftRead rightRead jointKan leftFixed rightFixed).old = g := rfl

end LiteralMatchingRequests

section PathRefinement

open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeJointMappingPathFactorization (Apex graph forget joint refinedLeft refinedRight simultaneousKan)
open BrownDenominators (UniformFillers)

variable {C : SortCategory.{x,y}} (D : Diagram.{u,x,y} C) {apex : C.Obj} {left right : RecordedModel D}
  (f : C.Hom apex left.old) (g : C.Hom apex right.old)

/-- The refined apex preserves the old parameter and adds only the
    vertical path for the right leg. -/
abbrev pathApex := Apex (D.family g)

abbrev jointPathMap : Map (pathApex D g) (JointTarget D f g) :=
  SignatureNativeJointMappingPathFactorization.joint (D.family f) (D.family g)

theorem graph_joint : (graph (D.family g)).thenMap (jointPathMap D f g) = jointMap D f g :=
  SignatureNativeJointMappingPathFactorization.graph_joint (D.family f) (D.family g)

variable (before : Original (D.object apex))

abbrev apexName := before.map.value.thenMap (graph (D.family g))

theorem apexName_joint : (apexName D g before).thenMap (jointPathMap D f g) = destination (D.object apex) before (jointMap D f g) :=
  congrArg before.map.value.thenMap (graph_joint D f g)

variable (leftUniform : UniformFillers (over := SignatureNativeJointMappingPathFactorization.matchLeft (D.family f)) Cofibrations.original)

private abbrev leftKan := SignatureNativeTorusCheckedFillers.ambient (D.object left.old).reader
private abbrev rightKan := SignatureNativeTorusCheckedFillers.ambient (D.object right.old).reader

def jointPathKan : Kan Cofibrations.original (jointPathMap D f g) :=
  SignatureNativeJointMappingPathFactorization.jointKan (D.family f) (D.family g) leftUniform (rightKan D)

/-- Choose a refined apex operation for which both actual displayed
    arrows preserve the unchanged target Kan choices. -/
abbrev pathChosen := simultaneousKan (D.family f) (D.family g) (leftKan D) (rightKan D) leftUniform

theorem pathChosen_left : (refinedLeft (D.family f) (D.family g)).Preserves (pathChosen D f g leftUniform) (leftKan D) :=
  SignatureNativeJointMappingPathFactorization.simultaneous_left (D.family f) (D.family g) (leftKan D) (rightKan D) leftUniform

theorem pathChosen_right : (refinedRight (D.family g)).Preserves (pathChosen D f g leftUniform) (rightKan D) :=
  SignatureNativeJointMappingPathFactorization.simultaneous_right (D.family f) (D.family g) (leftKan D) (rightKan D) leftUniform

end PathRefinement
end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusJointReplacement
