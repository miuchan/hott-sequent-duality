import CubicalSignatureNativeTorusHornClockExterior

namespace NatCubical.Glue.Sections.SignatureNativeTorusStructuralClock

open BoundSides (CubeSub)
open SquareAxes (swapFresh)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeTorusCompositeSource (PrefixRead)
open SignatureNativeTorusCheckedHornNames (fillerMap)
open SignatureNativeTorusCheckedFillers (data filler)
open SignatureNativeTorusHornReads (ambientRead filler_reads)
open SignatureNativeTorusHornClockExterior (squeeze chosen_invariant)
open SignatureNativeRawTorusProduct (ClockSquare geometricSquare liftedCubeMap signed)
open SignatureNativePathInputRule (Clock clockGuard)
open SignatureNativeClockEndpoints (clockGuard_iff)
open SignatureNativePrefixSignedClockSystems (single_holds)
open SignatureNativeTorusHornAttachment (horn hornInclusion)
open SignatureNativeTorusHornClockQuotient (Fixed embed quotient embed_quotient)
open SignatureNativeGuardedCellFilling (faceContext)
open SignatureNativeTorusSquareCubeChart (nameBlock nameBlock_mk)
open SignatureNativeUniverseCotensors (join)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

/-- In the physical square chart the order of the two fresh coordinates
    is reversed compared with the ambient J request. -/
def chartClock : CubeSub 2 2 :=
  Fin.cases (.meet (.literal 0 true) (.join (.literal 1 true) (.literal 1 false)))
    (fun _ => .literal 1 true)

def squareClock : Map ClockSquare.{u} ClockSquare.{u} :=
  geometricSquare.forward.thenMap ((liftedCubeMap chartClock).thenMap geometricSquare.backward)

private theorem chart_idempotent : CubeEquivalent (chartClock.thenDo chartClock) chartClock := by
  intro name valuation
  refine Fin.cases ?_ (fun _ => rfl) name
  change
    ((valuation (0, true) && (valuation (1, true) || valuation (1, false))) &&
      (valuation (1, true) || valuation (1, false))) =
    (valuation (0, true) && (valuation (1, true) || valuation (1, false)))
  rw [Bool.and_assoc, Bool.and_self]

private theorem lifted_idempotent : (liftedCubeMap.{u} chartClock).thenMap (liftedCubeMap chartClock) =
    liftedCubeMap chartClock := by
  apply Map.equal_of_apply_eq
  intro d cube
  have choice := (cubeMap_compose chartClock chartClock).symm.trans (cubeMap_congruent chart_idempotent)
  exact congrArg ULift.up (congrArg (fun map => map.apply cube.down) choice)

theorem square_idempotent : squareClock.{u}.thenMap squareClock = squareClock := by
  apply Map.equal_of_apply_eq
  intro d point
  let chart := geometricSquare.{u}
  let stretch := liftedCubeMap.{u} chartClock
  let moved := stretch.apply (chart.forward.apply point)
  change chart.backward.apply (stretch.apply (chart.forward.apply (chart.backward.apply moved))) =
    chart.backward.apply moved
  exact congrArg chart.backward.apply
    ((congrArg stretch.apply (chart.forward_backward moved)).trans
      (congrArg (fun map => map.apply (chart.forward.apply point)) lifted_idempotent))

abbrev SquashedSquare := Fixed squareClock.{u}

abbrev squashSquare : Map ClockSquare.{u} SquashedSquare.{u} := quotient squareClock square_idempotent

abbrev includeSquare : Map SquashedSquare.{u} ClockSquare.{u} := embed squareClock

private theorem side_fixed (side : Bool) {d : Nat} (tick : Clock.{u}.At d) :
    squareClock.apply (signed side, tick) = (signed side, tick) := by
  let chart := geometricSquare.{u}
  have fixed : (liftedCubeMap chartClock).apply (chart.forward.apply (signed side, tick)) =
      chart.forward.apply (signed side, tick) := by
    obtain ⟨tick⟩ := tick
    induction tick using Quot.ind with
    | mk tick =>
      apply congrArg ULift.up
      apply Quot.sound
      intro coordinate valuation
      refine Fin.cases ?_ (fun _ => rfl) coordinate
      cases side
      · change ((tick 0).erase.eval valuation && (false || true)) = (tick 0).erase.eval valuation
        exact Bool.and_true _
      · change ((tick 0).erase.eval valuation && (true || false)) = (tick 0).erase.eval valuation
        exact Bool.and_true _
  exact (congrArg chart.backward.apply fixed).trans (chart.backward_forward _)

private theorem cap_fixed {d : Nat} (tick : Clock.{u}.At d) :
    squareClock.apply (tick, signed false) = (tick, signed false) := by
  let chart := geometricSquare.{u}
  have fixed : (liftedCubeMap chartClock).apply (chart.forward.apply (tick, signed false)) =
      chart.forward.apply (tick, signed false) := by
    obtain ⟨tick⟩ := tick
    induction tick using Quot.ind with
    | mk tick =>
      apply congrArg ULift.up
      apply Quot.sound
      intro coordinate valuation
      refine Fin.cases rfl (fun old => ?_) coordinate
      have chosen : old = 0 := Subsingleton.elim _ _
      subst old
      rfl
  exact (congrArg chart.backward.apply fixed).trans (chart.backward_forward _)

theorem horn_fixed {d : Nat} (point : (faceContext horn.{u}).At d) :
    squareClock.apply point.val = point.val := by
  rcases point with ⟨⟨first, next⟩, face⟩
  rcases face with wall | cap
  · obtain ⟨side, same⟩ := (clockGuard_iff.{u} first.down).mp wall
    have fixed : first = signed side := congrArg ULift.up same
    change squareClock.apply (first, next) = (first, next)
    rw [fixed]
    exact side_fixed side next
  · have fixed : next = signed false := congrArg ULift.up ((single_holds.{u} false next).mp cap)
    change squareClock.apply (first, next) = (first, next)
    rw [fixed]
    exact cap_fixed first

/-- Both original vertical walls and the method face embed unchanged
    in the quotiented square. -/
abbrev quotientHorn : Map (faceContext horn.{u}) SquashedSquare.{u} := hornInclusion.thenMap squashSquare

theorem quotient_horn_reads : quotientHorn.{u}.thenMap includeSquare = hornInclusion :=
  Map.equal_of_apply_eq horn_fixed

theorem quotient_horn_mono {d : Nat} :
    Function.Injective (@quotientHorn.{u}.apply d) := by
  intro left right same
  apply Subtype.ext
  exact (congrArg (fun map => map.apply left) quotient_horn_reads).symm.trans
    ((congrArg includeSquare.apply same).trans (congrArg (fun map => map.apply right) quotient_horn_reads))

private theorem joined {d : Nat} (tick : CubeSub 2 d) :
    (swapFresh d).thenDo (join (n := d) (d := 2) (chartClock.thenDo tick) (CubeSub.identity : CubeSub d d)) =
      (squeeze d).thenDo ((swapFresh d).thenDo (join (n := d) (d := 2) tick (CubeSub.identity : CubeSub d d))) := by
  funext coordinate
  exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) coordinate

variable {host : Host.{u}} {scope : Scope.{u}} (reader : PrefixRead host scope)

private theorem name_invariant (order : Bool) {d : Nat} (p : scope.total.At d)
    (tick : SignatureNativeTorusSquareCubeChart.ClockSquare.{u+1}.At d) :
    (nameBlock (data reader).total (n := 2) (filler reader order p).value).apply
      ((liftedCubeMap chartClock).apply tick, genericCube d) =
    (nameBlock (data reader).total (n := 2) (filler reader order p).value).apply (tick, genericCube d) := by
  obtain ⟨tick⟩ := tick
  induction tick using Quot.ind with
  | mk tick =>
    change (nameBlock (data reader).total (n := 2) (filler reader order p).value).apply
        (⟨Quot.mk _ (chartClock.thenDo tick)⟩, Quot.mk _ CubeSub.identity) =
      (nameBlock (data reader).total (n := 2) (filler reader order p).value).apply
        (⟨Quot.mk _ tick⟩, Quot.mk _ CubeSub.identity)
    rw [nameBlock_mk, nameBlock_mk, filler_reads, (data reader).total.compose, (data reader).total.compose, joined]
    exact ((data reader).total.compose (ambientRead reader order p) (squeeze d) _).symm.trans
      (congrArg (fun point => (data reader).total.restrict point _) (chosen_invariant reader order p))

/-- Complete selected horn names are invariant under the geometric
    square squeeze at every generalized exterior parameter. -/
theorem filler_invariant (order : Bool) :
    (tensor squareClock (Map.identityMap scope.total)).thenMap (fillerMap reader order) = fillerMap reader order := by
  apply Map.equal_of_apply_eq
  rintro d ⟨tick, parameter⟩
  let chart := geometricSquare.{u}
  let block := nameBlock (data reader).total (n := 2) (filler reader order parameter).value
  let moved := (liftedCubeMap chartClock).apply (chart.forward.apply tick)
  change block.apply (chart.forward.apply (chart.backward.apply moved), genericCube d) =
    block.apply (chart.forward.apply tick, genericCube d)
  exact (congrArg (fun value => block.apply (value, genericCube d)) (chart.forward_backward moved)).trans
    (name_invariant reader order parameter (chart.forward.apply tick))

end
end NatCubical.Glue.Sections.SignatureNativeTorusStructuralClock
