import CubicalSignatureNativeCheckedTorusRecordedGuard
import CubicalSignatureNativeTorusAttachmentLifting
import CubicalSignatureNativeAttachmentCylinderMaps
import CubicalSignatureMixedFramePullbacks

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusHornReplacement

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeCheckedTorusFifthStrict (CheckedBoundary)
open SignatureNativeCheckedTorusRecordedGuard (horns seedIn cellIn Recorded readMember present present_read)
open SignatureNativeTorusCheckedFillers (ambient)
open SignatureNativeTorusCheckedHornNames (selected_over)
open SignatureNativeTorusHornAttachment (FilledWedge namedWedge hornInclusion boundary)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeRawTorusProduct (Wedge ClockSquare Boundary squareBoundary boundaryInclusion)
open SignatureNativeTorusCommonAttachments (globular faceMap)
open SignatureNativePathInputRule (Clock evaluateCube evaluateCube_constant)
open SignatureNativePrefixRelativeMapSpaces (Product tensor fst snd)
open SignatureNativePrefixCellAttachment (seed cell glue)
open SignatureNativePrefixCellAttachmentCubes (descendProduct product_ext)
open SignatureNativeKanLeftLifting (Lifts comp productPushout)
open SignatureNativeTorusAttachmentLifting (hornLifts)
open SignatureNativeGuardedCellFilling (pathRequest)
open SignatureMixedFramePullbacks (constantLine)
open SignatureNativeAttachmentCylinder (atClock endpoint fromMotion fromMotion_over fromMotion_end)
open SignatureNativeTorusSweepMaps (insertEnd)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPathFibration (relativeEnds relativeEndsMap relativeEndsKan RelativeEnds)
open BrownMappingPaths (paths constant)

universe u

noncomputable section

variable (S : CheckedBoundary.{u})

abbrev Q := S.scope.total
abbrev atQ {A B : Context.{u}} (map : Map A B) := tensor map (Map.identityMap (Q S))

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
  intro V W over kan start goal fits
  exact fact over kan start goal fits

abbrev wedgeIn := namedWedge.thenMap seedIn

/-- An arbitrary literal recorded globular name on the matching checked
    display, with the original two loops and shared point fixed. -/
structure Original where
  map : FamilyMap (snd Globular.{u} (Q S)) S.projection (Map.identityMap _)
  wedge : (atQ S wedgeIn).thenMap map.value = (atQ S namedWedge).thenMap (horns S)

variable (old : Original S)

abbrev hornEnd (sign : Bool) : Map (Product FilledWedge.{u} (Q S)) S.E :=
  if sign then horns S else (atQ S seedIn).thenMap old.map.value

theorem hornEnd_over (sign : Bool) :
    (hornEnd S old sign).thenMap S.projection = snd FilledWedge.{u} (Q S) := by
  cases sign
  · exact Map.equal_of_apply_eq fun p => old.map.over (seedIn.apply p.1, p.2)
  · exact selected_over S.reader

abbrev originalWedge := (atQ S wedgeIn).thenMap old.map.value

private theorem wedge_read (sign : Bool) :
    (atQ S namedWedge).thenMap (hornEnd S old sign) = originalWedge S old := by
  cases sign
  · rfl
  · exact old.wedge.symm

private abbrev goal : Map (Product FilledWedge.{u} (Q S)) (relativeEnds S.projection) :=
  pathRequest S.projection (constantLine (snd FilledWedge.{u} (Q S))) (hornEnd S old) (hornEnd_over S old)

private abbrev fixed := (originalWedge S old).thenMap (constant S.E)

private theorem stationary_fits :
    (fixed S old).thenMap (relativeEndsMap S.projection) = (atQ S namedWedge).thenMap (goal S old) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply RelativeEnds.ext S.projection
  · exact ((S.projection.natural ((originalWedge S old).apply point) CubeSub.weaken).symm).trans
      (congrArg (fun index => (Q S).restrict index CubeSub.weaken)
        (old.map.over (wedgeIn.apply point.1, point.2)))
  · funext sign
    exact (restrict_weaken_close S.E ((originalWedge S old).apply point) sign).trans
      (congrArg (fun name => name.apply point) (wedge_read S old sign)).symm

private theorem exists_horn :
    ∃ path : Map (Product FilledWedge.{u} (Q S)) (paths S.E),
      (atQ S namedWedge).thenMap path = fixed S old ∧ path.thenMap (relativeEndsMap S.projection) = goal S old :=
  wedge_lifts (Q S) (relativeEndsMap S.projection) (relativeEndsKan S.projection (ambient S.reader))
    (fixed S old) (goal S old) (stationary_fits S old)

private abbrev chosenHorn := Classical.choose (exists_horn S old)
private abbrev chosenHorn_spec := Classical.choose_spec (exists_horn S old)

/-- Compare the two entire recorded horns by one relative path with
    both original endpoint names and the whole wedge fixed. -/
def hornTrack : RelativeMapHomotopy (snd FilledWedge.{u} (Q S)) S.projection where
  line := (chosenHorn S old).apply
  lineAt point := congrArg (fun map => (map.apply point).named) (chosenHorn_spec S old).2
  natural point sub := (chosenHorn S old).natural point sub

theorem hornTrack_end (sign : Bool) : ((hornTrack S old).atEnd sign).value = hornEnd S old sign :=
  Map.equal_of_apply_eq fun point => congrArg (fun map => (map.apply point).point sign) (chosenHorn_spec S old).2

theorem hornTrack_wedge {d : Nat} (point : (Product Wedge.{u} (Q S)).At d) :
    (hornTrack S old).line ((atQ S namedWedge).apply point) =
      S.E.restrict ((originalWedge S old).apply point) CubeSub.weaken :=
  congrArg (fun map => map.apply point) (chosenHorn_spec S old).1

private def moveClock {Z A : Context.{u}} :
    Map (Product (Product Z Clock.{u}) A) (Product (Product Z A) Clock.{u}) where
  apply x := ((x.1.1, x.2), x.1.2)
  natural _ _ := rfl

private abbrev hornBody := moveClock.thenMap (fromMotion (hornTrack S old))

private theorem hornBody_over :
    (hornBody S old).thenMap S.projection = snd (Product FilledWedge.{u} Clock.{u}) (Q S) :=
  congrArg moveClock.thenMap (fromMotion_over (hornTrack S old))

private theorem hornBody_end (sign : Bool) :
    (atQ S (insertEnd FilledWedge.{u} sign)).thenMap (hornBody S old) = hornEnd S old sign :=
  (fromMotion_end (hornTrack S old) sign).trans (hornTrack_end S old sign)

private theorem hornBody_wedge :
    (atQ S (tensor namedWedge.{u} (Map.identityMap Clock.{u}))).thenMap (hornBody S old) =
      moveClock.thenMap ((fst (Product Wedge.{u} (Q S)) Clock.{u}).thenMap (originalWedge S old)) := by
  apply Map.equal_of_apply_eq
  rintro d ⟨⟨wedge, tick⟩, point⟩
  exact (congrArg (fun line => evaluateCube S.E line tick.down) (hornTrack_wedge S old (wedge, point))).trans
    (evaluateCube_constant S.E ((originalWedge S old).apply (wedge, point)) tick.down)

private abbrev guard := faceMap globular.{u}
private abbrev wholeGuard := tensor guard (Map.identityMap Clock.{u})
private abbrev wallIn := tensor boundaryInclusion.{u} (Map.identityMap Clock.{u})
private abbrev walls := (atQ S wholeGuard).thenMap (hornBody S old)
private abbrev cap := (atQ S cellIn).thenMap old.map.value
private abbrev room := snd (Product ClockSquare.{u} Clock.{u}) (Q S)

private theorem walls_over :
    (walls S old).thenMap S.projection = (atQ S wallIn).thenMap (room S) :=
  congrArg (atQ S wholeGuard).thenMap (hornBody_over S old)

private theorem cap_over :
    (cap S old).thenMap S.projection = (atQ S (insertEnd ClockSquare.{u} false)).thenMap (room S) :=
  Map.equal_of_apply_eq fun point => old.map.over (cellIn.apply point.1, point.2)

private theorem cap_fits :
    (atQ S boundaryInclusion.{u}).thenMap (cap S old) =
      (atQ S (insertEnd Boundary.{u} false)).thenMap (walls S old) :=
  (congrArg (fun name => (atQ S name).thenMap old.map.value) (glue boundaryInclusion.{u} guard).symm).trans
    (congrArg (atQ S guard).thenMap (hornBody_end S old false).symm)

private theorem exists_cell :
    ∃ track : Map (Product (Product ClockSquare.{u} Clock.{u}) (Q S)) S.E,
      track.thenMap S.projection = room S ∧ (atQ S wallIn).thenMap track = walls S old ∧
      (atQ S (insertEnd ClockSquare.{u} false)).thenMap track = cap S old :=
  SignatureNativeCylinderLeftLifting.extend squareBoundary.{u} S.projection (room S)
    (walls S old) (walls_over S old) false (cap S old) (cap_over S old) (cap_fits S old) (ambient S.reader)

private abbrev cellBody := Classical.choose (exists_cell S old)
private abbrev cellBody_spec := Classical.choose_spec (exists_cell S old)

private def regroup {Z A : Context.{u}} :
    Map (Product Z (Product Clock.{u} A)) (Product (Product Z Clock.{u}) A) where
  apply p := ((p.1, p.2.1), p.2.2)
  natural _ _ := rfl

private def arrange {Z A : Context.{u}} :
    Map (Product (Product Z A) Clock.{u}) (Product Z (Product Clock.{u} A)) where
  apply p := (p.1.1, (p.2, p.1.2))
  natural _ _ := rfl

private abbrev wide := Product Clock.{u} (Q S)
private abbrev wideSeed := regroup.thenMap (hornBody S old)
private abbrev wideCell := regroup.thenMap (cellBody S old)

private theorem agree :
    (tensor guard (Map.identityMap (wide S))).thenMap (wideSeed S old) =
      (tensor boundaryInclusion.{u} (Map.identityMap (wide S))).thenMap (wideCell S old) :=
  congrArg regroup.thenMap (cellBody_spec S old).2.1.symm

private abbrev whole := descendProduct boundaryInclusion.{u} guard (wide S) (wideSeed S old) (wideCell S old) (agree S old)

/-- The full globular attachment moves along the chosen protected
    two-horn path, with its original fifth cell retained as its cap. -/
def track : Map (Product (Product Globular.{u} (Q S)) Clock.{u}) S.E :=
  arrange.thenMap (whole S old)

private theorem whole_over :
    (whole S old).thenMap S.projection = (snd Globular.{u} (wide S)).thenMap (snd Clock.{u} (Q S)) := by
  apply product_ext boundaryInclusion.{u} guard (wide S)
  · exact congrArg regroup.thenMap (hornBody_over S old)
  · exact congrArg regroup.thenMap (cellBody_spec S old).1

theorem track_over :
    (track S old).thenMap S.projection = (fst (Product Globular.{u} (Q S)) Clock.{u}).thenMap (snd Globular.{u} (Q S)) :=
  congrArg arrange.thenMap (whole_over S old)

abbrev trackEnd (sign : Bool) := (atClock (Product Globular.{u} (Q S)) sign).thenMap (track S old)

private def unmoveClock {Z A : Context.{u}} :
    Map (Product (Product Z A) Clock.{u}) (Product (Product Z Clock.{u}) A) where
  apply x := ((x.1.1, x.2), x.1.2)
  natural _ _ := rfl

theorem track_wedge :
    (tensor (atQ S wedgeIn) (Map.identityMap Clock.{u})).thenMap (track S old) =
      (fst (Product Wedge.{u} (Q S)) Clock.{u}).thenMap (originalWedge S old) :=
  congrArg (unmoveClock (Z := Wedge.{u}) (A := Q S)).thenMap (hornBody_wedge S old)

theorem end_horns (sign : Bool) :
    (atQ S seedIn).thenMap (trackEnd S old sign) = hornEnd S old sign :=
  hornBody_end S old sign

/-- The lower endpoint retains the complete original globular name,
    including the original fifth cell. -/
theorem track_start : trackEnd S old false = old.map.value := by
  apply product_ext boundaryInclusion.{u} guard (Q S)
  · exact end_horns S old false
  · exact (cellBody_spec S old).2.2

/-- At the upper end the entire horn seed is the checker-selected one,
    so the transported cell belongs to the actual checked fifth code. -/
def selectedEnd : Recorded S where
  map := ⟨trackEnd S old true, fun point =>
    congrArg (fun name => name.apply ((atClock (Product Globular.{u} (Q S)) true).apply point)) (track_over S old)⟩
  selected_seed := end_horns S old true

abbrev chosenMember := readMember S (selectedEnd S old)

theorem checked_upper :
    (present S (chosenMember S old)).map.value = trackEnd S old true :=
  present_read S (selectedEnd S old)

open SignatureNativeCodeLinePullbacks (Cylinder readLine name_readLine)
open SignatureNativePathInputRule (newestClock)

private abbrev domain := Product Globular.{u} (Q S)

private def liftClock (A : Context.{u}) : Map (Cylinder A) (Product A Clock.{u}) where
  apply point := (point.1, ⟨point.2⟩)
  natural _ _ := rfl

private abbrev readTrack := readLine ((liftClock (domain S)).thenMap (track S old))

/-- The chosen comparison is a whole relative homotopy in the fixed
    ambient display. It is obtained by first lifting both recorded
    horns and then extending the original fifth square over time. -/
def line : RelativeMapHomotopy (snd Globular.{u} (Q S)) S.projection where
  line p := (readTrack S old).value p
  natural p sub := (readTrack S old).natural p sub
  lineAt {d} p := congrArg (fun name => name.apply
    ((domain S).restrict p CubeSub.weaken, ⟨newestClock d⟩)) (track_over S old)

theorem line_end (sign : Bool) :
    ((line S old).atEnd sign).value = trackEnd S old sign :=
  Map.equal_of_apply_eq fun p => (readTrack S old).end_at p sign

theorem line_starts : ((line S old).atEnd false).value = old.map.value :=
  (line_end S old false).trans (track_start S old)

theorem line_selected :
    ((line S old).atEnd true).value = (present S (chosenMember S old)).map.value :=
  (line_end S old true).trans (checked_upper S old).symm

theorem line_wedge {d : Nat} (p : (Product Wedge.{u} (Q S)).At d) :
    (line S old).line ((atQ S wedgeIn).apply p) =
      S.E.restrict ((originalWedge S old).apply p) CubeSub.weaken := by
  let probe : (Product (Product Wedge.{u} (Q S)) Clock.{u}).At (d+1) :=
    ⟨(Product Wedge.{u} (Q S)).restrict p CubeSub.weaken, ⟨newestClock d⟩⟩
  exact (congrArg (fun pt => (track S old).apply (pt, ⟨newestClock d⟩))
    ((atQ S wedgeIn).natural p CubeSub.weaken)).trans
      ((congrArg (fun name => name.apply probe) (track_wedge S old)).trans
        ((originalWedge S old).natural p CubeSub.weaken).symm)

theorem line_names :
    fromMotion (line S old) = track S old := by
  apply Map.equal_of_apply_eq
  rintro d ⟨point, ⟨clock⟩⟩
  induction clock using Quot.ind with
  | mk tick =>
    exact congrArg (fun map => map.apply (point, Quot.mk CubeEquivalent tick))
      (name_readLine ((liftClock (domain S)).thenMap (track S old)))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusHornReplacement
