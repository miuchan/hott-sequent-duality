import CubicalSignatureNativeTorusHornReads
import CubicalSignatureNativeRelativeKanBoxArity
import CubicalSignatureNativeNamedPathImage
import CubicalSignatureNativeTorusStructuralClock

namespace NatCubical.Glue.Sections.SignatureNativeTorusHornRequestImage

open BoundSides (CubeSub)
open BasedIdentity (PointedFamily)
open SquareAxes (swapFresh swap_lift_lift)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeTorusCompositeSource (PrefixRead)
open SignatureNativeTorusCheckedFillers (data ambient loop basedArgument motive filler)
open SignatureNativeTorusMotiveFiller (line)
open SignatureNativeTorusHornReads (ambientBox ambientAllowed ambientRead filler_reads)
open SignatureNativeTorusCheckedHornNames (fillerMap)
open SignatureNativeRawTorusProduct (ClockSquare geometricSquare)
open SignatureNativePrefixRelativeMapSpaces (Product)
open SignatureNativeTorusSquareCubeChart (nameBlock nameBlock_mk liftExterior_join liftExterior_two)
open SignatureNativeUniverseCotensors (join join_after)
open SignatureNativeUniverseCotensors (clocks)
open SignatureNativeTorusHornClockInvariant (squareProbe exterior)
open SignatureNativePrefixRecursiveCellTower (Object)
open SignatureNativeRelativeKanBoxArity (boxes)
open SignatureNativeNamedPathImage (Image onto inclusion)
open SignatureNativeTorusStructuralClock (squashSquare includeSquare squareClock chartClock)
open SignatureNativeRawTorusProduct (liftedCubeMap)
open SignatureNativeTorusHornClockExterior (squeeze box_invariant)
open SignatureNativeUniformNameMotion (LiftsUniform)
open SignatureNativeGuardedCellFilling (faceContext extend extend_on_face extend_over)
open SignatureNativeTorusHornAttachment (horn hornInclusion)
open SignatureNativePathInputRule (Clock clockGuard)
open SignatureNativePrefixSignedClockSystems (single)
open SignatureNativeRecursiveLoopCell (ends ends_allowed)
open SignatureNativePrefixRelativeMapSpaces (tensor)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} (reader : PrefixRead host scope)

/-- The expanded ambient box is natural in the exterior parameter
    while retaining its two independent new clocks. -/
theorem ambientBox_pull (order : Bool) {d e : Nat} (p : scope.total.At d) (sub : CubeSub d e) :
    (ambientBox reader order p).pull sub.lift.lift = ambientBox reader order (scope.total.restrict p sub) := by
  let root := motive reader order
  let based := basedArgument reader order p
  let expanded := (root.box based).fillingBox
  let span := line (data reader) (loop reader order)
  have index : (data reader).based.restrict based sub = basedArgument reader order (scope.total.restrict p sub) :=
    PointedFamily.Based.equal rfl ((loop reader (!order)).natural p sub)
  have root_reads := (root.box_pull based sub).trans (congrArg root.box index)
  exact (span.compositionBox_pull expanded sub.lift).trans
    (congrArg span.compositionBox (((root.box based).fillingBox_pull sub).trans
      (congrArg Box.fillingBox root_reads)))

private def substitute {d : Nat} (tick : CubeSub 2 d) : CubeSub ((d+1)+1) d :=
  (swapFresh d).thenDo (join (n := d) (d := 2) tick (CubeSub.identity : CubeSub d d))

private theorem substitute_congr {d : Nat} {before after : CubeSub 2 d} (agree : CubeEquivalent before after) :
    CubeEquivalent (substitute before) (substitute after) :=
  (SignatureNativeUniverseCotensors.join_congruent agree (fun _ _ => rfl)).before (swapFresh d)

private theorem substitute_pull {d e : Nat} (tick : CubeSub 2 d) (sub : CubeSub d e) :
    (substitute tick).thenDo sub = sub.lift.lift.thenDo (substitute (tick.thenDo sub)) := by
  unfold substitute
  rw [cube_compose (swapFresh d), join_after, cube_left_identity,
    ← cube_compose sub.lift.lift, ← swap_lift_lift, cube_compose (swapFresh d)]
  have reindex := liftExterior_join (n := 2) sub (tick.thenDo sub) (CubeSub.identity : CubeSub e e)
  rw [liftExterior_two, cube_right_identity] at reindex
  rw [reindex]

abbrev slice : Object scope.total := ⟨(data reader).total, (data reader).over⟩

private def rawRequest (order : Bool) {d : Nat} (p : scope.total.At d) (tick : (representable 2).At d) :
    (boxes (slice reader)).At d :=
  Quot.lift (fun raw => ⟨(ambientBox reader order p).pull (substitute raw),
    Cofibrations.original.pull (ambientAllowed reader order p) (substitute raw)⟩)
    (fun _ _ same => Subtype.ext ((ambientBox reader order p).pull_congruent (substitute_congr same))) tick

private theorem raw_request_natural (order : Bool) {d e : Nat} (p : scope.total.At d)
    (tick : (representable 2).At d) (sub : CubeSub d e) :
    (boxes (slice reader)).restrict (rawRequest reader order p tick) sub =
      rawRequest reader order (scope.total.restrict p sub) ((representable 2).restrict tick sub) := by
  induction tick using Quot.ind with
  | mk raw =>
    apply Subtype.ext
    let box := ambientBox reader order p
    change (box.pull (substitute raw)).pull sub =
      (ambientBox reader order (scope.total.restrict p sub)).pull (substitute (raw.thenDo sub))
    exact (box.pull_compose (substitute raw) sub).trans
      ((congrArg box.pull (substitute_pull raw sub)).trans
        ((box.pull_compose sub.lift.lift (substitute (raw.thenDo sub))).symm.trans
          (congrArg (fun b => b.pull (substitute (raw.thenDo sub))) (ambientBox_pull reader order p sub))))

/-- A physical cube of either written J square names the actual
    admissible ambient box at that cube, including its full wall. -/
def request (order : Bool) : Map (Product ClockSquare.{u} scope.total) (boxes (slice reader)) where
  apply point := rawRequest reader order point.2 (geometricSquare.{u}.forward.apply point.1).down
  natural point sub := (raw_request_natural reader order point.2 (geometricSquare.{u}.forward.apply point.1).down sub).trans
    (congrArg (rawRequest reader order (scope.total.restrict point.2 sub))
      (congrArg ULift.down (geometricSquare.{u}.forward.natural point.1 sub)))

/-- Evaluate a named request using the very same checked ambient
    composition. -/
def evaluate : Map (boxes (slice reader)) (data reader).total where
  apply point := (ambient reader).compose point.val point.property
  natural point sub := (ambient reader).natural point.val point.property sub

/-- The actual checked J filler is exactly composition of the named
    request, with the chart order of its two clocks taken into account. -/
theorem request_reads (order : Bool) : (request reader order).thenMap (evaluate reader) = fillerMap reader order := by
  apply Map.equal_of_apply_eq
  intro d point
  let p := point.2
  let tick := geometricSquare.{u}.forward.apply point.1
  change (evaluate reader).apply (rawRequest reader order p tick.down) =
    (SignatureNativeTorusSquareCubeChart.name (data reader).total (filler reader order p).value).apply (tick, genericCube d)
  obtain ⟨tick⟩ := tick
  induction tick using Quot.ind with
  | mk raw =>
    change (ambient reader).compose ((ambientBox reader order p).pull (substitute raw)) _ = _
    refine ((ambient reader).natural (ambientBox reader order p) (ambientAllowed reader order p) (substitute raw)).symm.trans ?_
    change (data reader).total.restrict (ambientRead reader order p) (substitute raw) =
      (nameBlock (data reader).total (n := 2) (filler reader order p).value).apply (⟨Quot.mk _ raw⟩, Quot.mk _ CubeSub.identity)
    rw [nameBlock_mk, filler_reads, (data reader).total.compose]
    rfl

/-- Explicitly read a box named by the inverse of the geometric
    square chart. -/
theorem request_named (order : Bool) {d : Nat} (p : scope.total.At d) (tick : CubeSub 2 d) :
    ((request reader order).apply
      (geometricSquare.{u}.backward.apply ⟨Quot.mk _ tick⟩, p)).val =
        (ambientBox reader order p).pull (substitute tick) := by
  let raw : SignatureNativeTorusSquareCubeChart.ClockSquare.{u+1}.At d := ⟨Quot.mk _ tick⟩
  have seen := congrArg ULift.down (geometricSquare.{u}.forward_backward raw)
  exact congrArg (fun q => (rawRequest reader order p q).val) seen

/-- With a degree-zero exterior parameter, the explicit square probe
    reads the original expanded request pulled along that probe. -/
theorem request_probe (order : Bool) (p : scope.total.At 0) (sub : CubeSub 2 2) :
    ((request reader order).apply (squareProbe sub, exterior p)).val = (ambientBox reader order p).pull sub := by
  unfold squareProbe
  rw [request_named]
  have same : ambientBox reader order (exterior p) =
      (ambientBox reader order p).pull (clocks 0 2).lift.lift :=
    (ambientBox_pull reader order p (clocks 0 2)).symm
  rw [same, Box.pull_compose]
  apply congrArg (ambientBox reader order p).pull
  funext coordinate
  refine Fin.cases ?_ (Fin.cases ?_ (fun j => j.elim0)) coordinate
  all_goals rfl

private theorem squeeze_substitute {d : Nat} (tick : CubeSub 2 d) :
    substitute (chartClock.thenDo tick) = (squeeze d).thenDo (substitute tick) := by
  funext coordinate
  exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) coordinate

/-- The structural squeeze preserves the entire request, and hence
    descends before the ambient composition is applied. -/
theorem request_invariant (order : Bool) :
    (SignatureNativePrefixRelativeMapSpaces.tensor squareClock (Map.identityMap scope.total)).thenMap
      (request reader order) = request reader order := by
  apply Map.equal_of_apply_eq
  intro d point
  apply Subtype.ext
  let chart := geometricSquare.{u}
  let named := chart.forward.apply point.1
  have seen := congrArg ULift.down (chart.forward_backward ((liftedCubeMap chartClock).apply named))
  change (rawRequest reader order point.2
    (chart.forward.apply (chart.backward.apply ((liftedCubeMap chartClock).apply named))).down).val =
      (rawRequest reader order point.2 named.down).val
  refine (congrArg (fun q => (rawRequest reader order point.2 q).val) seen).trans ?_
  rcases named with ⟨name⟩
  induction name using Quot.ind with
  | mk tick =>
    let box := ambientBox reader order point.2
    change box.pull (substitute (chartClock.thenDo tick)) = box.pull (substitute tick)
    rw [squeeze_substitute, ← box.pull_compose, box_invariant reader order point.2]

abbrev Requests (order : Bool) := Image (request reader order)

def evaluateImage (order : Bool) : Map (Requests reader order) (data reader).total :=
  (inclusion (request reader order)).thenMap (evaluate reader)

/-- The actual selected filler descends through literal equality of
    admissible J requests. -/
theorem image_reads (order : Bool) :
    (onto (request reader order)).thenMap (evaluateImage reader order) = fillerMap reader order :=
  request_reads reader order

/-- An observed request canonically retains its actual admissible
    guard, independently of the physical cube representing it. -/
def visible (order : Bool) : CofibrantParameterFace Cofibrations.original (Requests reader order) where
  extent point := point.val.val.extent
  pull _ _ := rfl
  allows point := point.val.property
  test _ _ := Classical.propDecidable _

theorem visible_lifts (order : Bool) : LiftsUniform (SignatureNativeGuardedCellFilling.inclusion (visible reader order)) := by
  intro E B over uniform start goal reads
  let fill := extend (visible reader order) uniform goal start reads
  exact ⟨fill, extend_on_face (visible reader order) uniform goal start reads,
    extend_over (visible reader order) uniform goal start reads⟩

private abbrev expandedGuard (d : Nat) : Extent ((d+1)+1) :=
  ((Extent.newest (d+1) false).union (Extent.newest (d+1) true)).union
    ((Extent.newest d false).pull (CubeSub.weaken : CubeSub (d+1) ((d+1)+1)))

private theorem exact_extent (order : Bool) {d : Nat} (p : scope.total.At d) :
    (ambientBox reader order p).extent = expandedGuard d := by
  apply Extent.ext_holds
  intro e sub
  constructor
  · rintro (boundary | cap | empty)
    · exact Or.inl boundary
    · exact Or.inr cap
    · exact (Extent.empty_elim empty).elim
  · rintro (boundary | cap)
    · exact Or.inl boundary
    · exact Or.inr (Or.inl cap)

/-- A physical cube is on its written horn exactly when the named
    request has a full guard. Thus the equality quotient cannot
    identify a horn cube with a genuinely outside cube. -/
theorem guard_iff (order : Bool) {d : Nat} (tick : ClockSquare.{u}.At d) (p : scope.total.At d) :
    (visible reader order).Holds ((onto (request reader order)).apply (tick, p)) ↔ horn.{u}.Holds tick := by
  rcases tick with ⟨⟨path⟩, ⟨time⟩⟩
  induction path using Quot.ind with
  | mk rawPath =>
    induction time using Quot.ind with
    | mk rawTime =>
      change ((ambientBox reader order p).pull (substitute (join rawTime rawPath))).extent.holds CubeSub.identity ↔
        clockGuard.{u}.Holds ⟨Quot.mk _ rawPath⟩ ∨ (single.{u} false).Holds ⟨Quot.mk _ rawTime⟩
      change (ambientBox reader order p).extent.holds ((substitute (join rawTime rawPath)).thenDo CubeSub.identity) ↔ _
      rw [cube_right_identity, exact_extent]
      let forget : Map Clock.{u} (representable 1) := ⟨ULift.down, fun _ _ => rfl⟩
      have pathFace : clockGuard.{u}.Holds ⟨Quot.mk _ rawPath⟩ ↔ ends.holds rawPath :=
        CofibrantParameterFace.ofExtent_holds_name ends ends_allowed forget ⟨Quot.mk _ rawPath⟩ rawPath rfl
      have timeFace : (single.{u} false).Holds ⟨Quot.mk _ rawTime⟩ ↔ (Extent.newest 0 false).holds rawTime :=
        CofibrantParameterFace.ofExtent_holds_name (Extent.newest 0 false) (Extent.newest_allowed 0 false)
          forget ⟨Quot.mk _ rawTime⟩ rawTime rfl
      rw [pathFace, timeFace]
      change ((_ ∨ _) ∨ _) ↔ ((_ ∨ _) ∨ _)
      exact or_congr
        (or_congr ((Extent.newest_holds false _).trans (Extent.newest_holds false _).symm)
          ((Extent.newest_holds true _).trans (Extent.newest_holds true _).symm))
        ((Extent.newest_holds false _).trans (Extent.newest_holds false _).symm)

def guardRequest (order : Bool) : Map (Product (faceContext horn.{u}) scope.total) (faceContext (visible reader order)) where
  apply point := ⟨(onto (request reader order)).apply (point.1.val, point.2),
    (guard_iff reader order point.1.val point.2).mpr point.1.property⟩
  natural point sub := Subtype.ext ((onto (request reader order)).natural (point.1.val, point.2) sub)

theorem guard_onto (order : Bool) (d : Nat) : Function.Surjective (@(guardRequest reader order).apply d) := by
  intro point
  obtain ⟨⟨tick, p⟩, seen⟩ := SignatureNativeNamedPathImage.surjective (request reader order) d point.val
  have active : (visible reader order).Holds ((onto (request reader order)).apply (tick, p)) := seen.symm ▸ point.property
  exact ⟨(⟨tick, (guard_iff reader order tick p).mp active⟩, p), Subtype.ext seen⟩

end
end NatCubical.Glue.Sections.SignatureNativeTorusHornRequestImage
