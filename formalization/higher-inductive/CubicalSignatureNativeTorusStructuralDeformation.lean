import CubicalSignatureNativeTorusStructuralSection

namespace NatCubical.Glue.Sections.SignatureNativeTorusStructuralDeformation

open BoundSides (CubeSub)
open SignatureNativePathInputRule (Clock clockGuard)
open SignatureNativeClockEndpoints (clockGuard_iff)
open SignatureNativePrefixSignedClockSystems (single_holds)
open SignatureNativeRawTorusProduct (Wedge ClockSquare geometricSquare liftedCubeMap signed)
open SignatureNativeTorusSquareCubeChart (fuse fuse_restrict)
open SignatureNativeTorusStructuralClock (SquashedSquare squareClock chartClock squashSquare includeSquare quotientHorn)
open SignatureNativeTorusHornAttachment (FilledWedge horn namedWedge hornInclusion boundary)
open SignatureNativeTorusStructuralQuotient (First Filled firstQuotient filledSeed filledQuotient)
open SignatureNativeTorusStructuralSection (firstSection filledSection)
open SignatureNativePrefixCellAttachment (pushout seed cell glue ext)
open SignatureNativePrefixCellAttachmentCubes (descendProduct product_ext)
open SignatureNativeGuardedCellFilling (faceContext)
open SignatureNativeAttachmentCylinder (atClock)
open SignatureNativePrefixRelativeMapSpaces (Product tensor fst snd)
open PrincipalMatching.DecodedConstructors.RepresentableSeedCubes (cubeParameters)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

private def chartMotion : CubeSub 2 3 :=
  Fin.cases (.meet (.literal 1 true)
    (.join (.join (.literal 2 true) (.literal 2 false)) (.literal 0 true)))
    (fun _ => .literal 2 true)

private def squareWithClock : Map (Product ClockSquare.{u} Clock.{u}) (cubeParameters.{u+1} 3) where
  apply cube := ⟨fuse cube.2.down (geometricSquare.forward.apply cube.1).down⟩
  natural point sub := congrArg ULift.up ((fuse_restrict point.2.down (geometricSquare.forward.apply point.1).down sub).trans
    (congrArg (fuse ((Clock.restrict point.2 sub).down))
      (congrArg ULift.down (geometricSquare.forward.natural point.1 sub))))

/-- Interpolate from the canonical squeezed square to the original
    square, using the actual third interval coordinate. -/
def motion : Map (Product ClockSquare.{u} Clock.{u}) ClockSquare.{u} :=
  squareWithClock.thenMap ((liftedCubeMap chartMotion).thenMap geometricSquare.backward)

private theorem reads_end {d : Nat} (side : Bool) (square : (cubeParameters.{u+1} 2).At d) :
    (liftedCubeMap chartMotion).apply ⟨fuse (signed.{u} (d := d) side).down square.down⟩ =
      if side then square else (liftedCubeMap chartClock).apply square := by
  obtain ⟨square⟩ := square
  induction square using Quot.ind with
  | mk square =>
    cases side
    · apply congrArg ULift.up
      apply Quot.sound
      intro coordinate valuation
      refine Fin.cases ?_ (fun _ => rfl) coordinate
      change ((square 0).erase.eval valuation && (((square 1).erase.eval valuation ||
          (square 1).neg.erase.eval valuation) || false)) =
        ((square 0).erase.eval valuation && ((square 1).erase.eval valuation || (square 1).neg.erase.eval valuation))
      rw [Bool.or_false]
    · apply congrArg ULift.up
      apply Quot.sound
      intro coordinate valuation
      refine Fin.cases ?_ (fun old => ?_) coordinate
      · change ((square 0).erase.eval valuation && (((square 1).erase.eval valuation ||
            (square 1).neg.erase.eval valuation) || true)) = (square 0).erase.eval valuation
        rw [Bool.or_true, Bool.and_true]
      · have isZero : old = 0 := Subsingleton.elim _ _
        subst old
        rfl

theorem motion_end (side : Bool) :
    (atClock ClockSquare.{u} side).thenMap motion =
      if side then Map.identityMap ClockSquare.{u} else squareClock := by
  cases side
  · exact Map.equal_of_apply_eq fun point =>
      congrArg geometricSquare.backward.apply (reads_end false (geometricSquare.forward.apply point))
  · exact Map.equal_of_apply_eq fun point =>
      (congrArg geometricSquare.backward.apply (reads_end true (geometricSquare.forward.apply point))).trans
        (geometricSquare.backward_forward point)

private theorem side_fixed {d : Nat} (side : Bool) (tick time : Clock.{u}.At d) :
    motion.apply ((signed side, tick), time) = (signed side, tick) := by
  apply Eq.trans _ (geometricSquare.{u}.backward_forward (signed side, tick))
  apply congrArg geometricSquare.backward.apply
  obtain ⟨tick⟩ := tick
  obtain ⟨time⟩ := time
  induction tick using Quot.ind with
  | mk tick =>
    induction time using Quot.ind with
    | mk time =>
      apply congrArg ULift.up
      apply Quot.sound
      intro name valuation
      refine Fin.cases ?_ (fun _ => rfl) name
      cases side
      · change ((tick 0).erase.eval valuation && ((false || true) || (time 0).erase.eval valuation)) =
          (tick 0).erase.eval valuation
        exact Bool.and_true _
      · change ((tick 0).erase.eval valuation && ((true || false) || (time 0).erase.eval valuation)) =
          (tick 0).erase.eval valuation
        exact Bool.and_true _

private theorem cap_fixed {d : Nat} (tick time : Clock.{u}.At d) :
    motion.apply ((tick, signed false), time) = (tick, signed false) := by
  apply Eq.trans _ (geometricSquare.{u}.backward_forward (tick, signed false))
  apply congrArg geometricSquare.backward.apply
  obtain ⟨tick⟩ := tick
  obtain ⟨time⟩ := time
  induction tick using Quot.ind with
  | mk tick =>
    induction time using Quot.ind with
    | mk time =>
      apply congrArg ULift.up
      apply Quot.sound
      intro name valuation
      refine Fin.cases rfl (fun old => ?_) name
      have isZero : old = 0 := Subsingleton.elim _ _
      subst old
      rfl

theorem motion_horn :
    (tensor hornInclusion.{u} (Map.identityMap Clock.{u})).thenMap motion =
      (fst (faceContext horn.{u}) Clock.{u}).thenMap hornInclusion := by
  apply Map.equal_of_apply_eq
  rintro d ⟨⟨⟨first, next⟩, covered⟩, time⟩
  rcases covered with wall | cap
  · obtain ⟨side, same⟩ := (clockGuard_iff.{u} first.down).mp wall
    have fixed : first = signed side := congrArg ULift.up same
    change motion.apply ((first, next), time) = (first, next)
    rw [fixed]
    exact side_fixed side next time
  · have fixed : next = signed false := congrArg ULift.up ((single_holds.{u} false next).mp cap)
    change motion.apply ((first, next), time) = (first, next)
    rw [fixed]
    exact cap_fixed first time

private theorem clock_stays {d : Nat} (square : (cubeParameters.{u+1} 2).At d) (time : Clock.{u}.At d) :
    (liftedCubeMap chartClock).apply ((liftedCubeMap chartMotion).apply ⟨fuse time.down square.down⟩) =
      (liftedCubeMap chartClock).apply square := by
  obtain ⟨square⟩ := square
  obtain ⟨time⟩ := time
  induction square using Quot.ind with
  | mk square =>
    induction time using Quot.ind with
    | mk time =>
      apply congrArg ULift.up
      apply Quot.sound
      intro name valuation
      refine Fin.cases ?_ (fun _ => rfl) name
      change (((square 0).erase.eval valuation &&
          (((square 1).erase.eval valuation || (square 1).neg.erase.eval valuation) || (time 0).erase.eval valuation)) &&
          ((square 1).erase.eval valuation || (square 1).neg.erase.eval valuation)) =
        ((square 0).erase.eval valuation &&
          ((square 1).erase.eval valuation || (square 1).neg.erase.eval valuation))
      cases sides : ((square 1).erase.eval valuation || (square 1).neg.erase.eval valuation) <;> simp

/-- The homotopy never changes its image in the quotiented square. -/
theorem motion_square_quotient :
    motion.{u}.thenMap squashSquare = (fst ClockSquare.{u} Clock.{u}).thenMap squashSquare := by
  apply Map.equal_of_apply_eq
  rintro d ⟨square, time⟩
  apply Subtype.ext
  let chart := geometricSquare.{u}
  let moved := (liftedCubeMap chartMotion).apply ⟨fuse time.down (chart.forward.apply square).down⟩
  change chart.backward.apply ((liftedCubeMap chartClock).apply (chart.forward.apply (chart.backward.apply moved))) =
    chart.backward.apply ((liftedCubeMap chartClock).apply (chart.forward.apply square))
  exact congrArg chart.backward.apply
    ((congrArg (liftedCubeMap chartClock).apply (chart.forward_backward moved)).trans
      (clock_stays (chart.forward.apply square) time))

private abbrev first := pushout hornInclusion.{u} (boundary false)
private abbrev firstSeed := seed hornInclusion.{u} (boundary false)
private abbrev firstCell := cell hornInclusion.{u} (boundary false)
private abbrev secondBoundary := (boundary true).thenMap firstSeed.{u}
private abbrev filledSeed := seed hornInclusion.{u} secondBoundary.{u}
private abbrev filledCell := cell hornInclusion.{u} secondBoundary.{u}

private theorem stationary_boundary {K A B : Presheaf.{u+1}} (guard : Map K ClockSquare.{u})
    (old : Map K A) (kept : Map A B) (added : Map ClockSquare.{u} B)
    (fits : old.thenMap kept = guard.thenMap added)
    (stations : (tensor guard (Map.identityMap Clock.{u})).thenMap motion = (fst K Clock.{u}).thenMap guard) :
    (tensor old (Map.identityMap Clock.{u})).thenMap ((fst A Clock.{u}).thenMap kept) =
      (tensor guard (Map.identityMap Clock.{u})).thenMap (motion.thenMap added) :=
  (congrArg (fst K Clock.{u}).thenMap fits).trans (congrArg (fun name => name.thenMap added) stations).symm

private def firstMotion : Map (Product first.{u} Clock.{u}) first.{u} :=
  descendProduct hornInclusion (boundary false) Clock
    ((fst Wedge Clock).thenMap firstSeed) (motion.thenMap firstCell)
    (stationary_boundary hornInclusion (boundary false) firstSeed firstCell (glue hornInclusion (boundary false)) motion_horn)

/-- Move the whole two-horn source from its quotient representative to
    the original generalized cube, keeping the named wedge fixed. -/
def filledMotion : Map (Product FilledWedge.{u} Clock.{u}) FilledWedge.{u} :=
  descendProduct hornInclusion secondBoundary Clock
    (firstMotion.thenMap filledSeed) (motion.thenMap filledCell)
    (stationary_boundary hornInclusion secondBoundary filledSeed filledCell
      (glue hornInclusion secondBoundary) motion_horn)

theorem motion_wedge :
    (tensor namedWedge.{u} (Map.identityMap Clock.{u})).thenMap filledMotion =
      (fst Wedge.{u} Clock.{u}).thenMap namedWedge := rfl

private theorem first_motion_end (side : Bool) :
    (atClock first.{u} side).thenMap firstMotion =
      if side then Map.identityMap first.{u} else firstQuotient.thenMap firstSection := by
  cases side
  · apply ext hornInclusion (boundary false)
    · rfl
    · exact congrArg (fun map => map.thenMap firstCell) (motion_end false)
  · apply ext hornInclusion (boundary false)
    · rfl
    · exact congrArg (fun map => map.thenMap firstCell) (motion_end true)

theorem filled_motion_end (side : Bool) :
    (atClock FilledWedge.{u} side).thenMap filledMotion =
      if side then Map.identityMap FilledWedge.{u} else filledQuotient.thenMap filledSection := by
  cases side
  · apply ext hornInclusion secondBoundary
    · exact congrArg (fun map => map.thenMap filledSeed) (first_motion_end false)
    · exact congrArg (fun map => map.thenMap filledCell) (motion_end false)
  · apply ext hornInclusion secondBoundary
    · exact congrArg (fun map => map.thenMap filledSeed) (first_motion_end true)
    · exact congrArg (fun map => map.thenMap filledCell) (motion_end true)

private theorem first_motion_over :
    firstMotion.{u}.thenMap firstQuotient = (fst first.{u} Clock.{u}).thenMap firstQuotient := by
  apply product_ext hornInclusion (boundary false) Clock
  · rfl
  · exact congrArg (fun map => map.thenMap (cell quotientHorn (boundary false))) motion_square_quotient

/-- The deformation of the entire two-horn source is relative to its
    projection to the structural quotient at every time. -/
theorem filled_motion_over :
    filledMotion.{u}.thenMap filledQuotient = (fst FilledWedge.{u} Clock.{u}).thenMap filledQuotient := by
  apply product_ext hornInclusion secondBoundary Clock
  · exact congrArg (fun map => map.thenMap SignatureNativeTorusStructuralQuotient.filledSeed) first_motion_over
  · exact congrArg (fun map => map.thenMap (cell quotientHorn SignatureNativeTorusStructuralQuotient.secondBoundary))
      motion_square_quotient

end
end NatCubical.Glue.Sections.SignatureNativeTorusStructuralDeformation
