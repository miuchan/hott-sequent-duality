import CubicalSignatureNativeRawTorusProduct
import CubicalSignatureNativePrefixLoopAttachmentArrows

namespace NatCubical.Glue.Sections.SignatureNativeWedgeAttachmentMaps

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixLoopAttachment (Loop mapAlong maps_iff)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativePathInputRule (Clock clockGuard)
open SignatureNativeClockEndpoints (clockGuard_iff)
open SignatureNativeCodeLineGeometry (cylinderMap)
open SignatureNativePrefixRelativeMapSpaces (Product snd tensor)
open SignatureNativeGuardedCellFilling (inclusion)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativeRawTorusProduct (Circle Wedge vertex clock toVertex firstAxis secondAxis wedgeDescendProduct
  wedgeDescendProduct_first wedgeDescendProduct_second wedgeProduct_ext sharedPoint
  firstAxis_vertex secondAxis_vertex signed clock_end)
open SignatureNativePrefixCellAttachmentCubes (descendProduct descendProduct_seed descendProduct_cell product_ext)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (applyPaths)

universe u

noncomputable section

variable {A E : Context.{u}} {over : Map E A} (loop : Loop over)

private def pointMap : Map (Product onePoint.{u+1} A) E where
  apply probe := loop.point.apply probe.2
  natural probe sub := loop.point.natural probe.2 sub

private def clockMap : Map (Product Clock.{u} A) E where
  apply probe := loop.line.apply (probe.2, probe.1.down)
  natural probe sub := loop.line.natural (probe.2, probe.1.down) sub

private theorem faceFits : (tensor toVertex (Map.identityMap A)).thenMap (pointMap loop) =
    (tensor (inclusion clockGuard) (Map.identityMap A)).thenMap (clockMap loop) := by
  apply Map.equal_of_apply_eq
  rintro d ⟨⟨time, active⟩, parameter⟩
  obtain ⟨side, endAt⟩ := (clockGuard_iff.{u} time.down).mp active
  exact ((congrArg (fun tick => loop.line.apply (parameter, tick)) endAt).trans
    (congrArg (fun map => map.apply parameter) (loop.ends side))).symm

private def circleMap : Map (Product Circle.{u} A) E :=
  descendProduct (inclusion clockGuard) toVertex A (pointMap loop) (clockMap loop) (faceFits loop)

private theorem circle_vertex : (tensor vertex (Map.identityMap A)).thenMap (circleMap loop) = pointMap loop :=
  descendProduct_seed (inclusion clockGuard) toVertex A (pointMap loop) (clockMap loop) (faceFits loop)

private theorem circle_clock : (tensor clock (Map.identityMap A)).thenMap (circleMap loop) = clockMap loop :=
  descendProduct_cell (inclusion clockGuard) toVertex A (pointMap loop) (clockMap loop) (faceFits loop)

private theorem circle_over : (circleMap loop).thenMap over = snd Circle.{u} A := by
  apply product_ext (inclusion clockGuard.{u}) toVertex A
  · calc
      _ = (pointMap loop).thenMap over := congrArg (fun map => map.thenMap over) (circle_vertex loop)
      _ = snd onePoint.{u+1} A := Map.equal_of_apply_eq fun probe => congrArg (fun map => map.apply probe.2) loop.pointOver
      _ = _ := rfl
  · calc
      _ = (clockMap loop).thenMap over := congrArg (fun map => map.thenMap over) (circle_clock loop)
      _ = snd Clock.{u} A := Map.equal_of_apply_eq fun probe => congrArg (fun map => map.apply (probe.2, probe.1.down)) loop.lineOver
      _ = _ := rfl

variable {C F : Context.{u}} {target : Map F C} {next : Loop target} (base : Map A C) (move : Map E F)

private theorem circle_natural (points : loop.point.thenMap move = base.thenMap next.point)
    (lines : loop.line.thenMap move = (cylinderMap base).thenMap next.line) :
    (circleMap loop).thenMap move = (tensor (Map.identityMap Circle.{u}) base).thenMap (circleMap next) := by
  apply product_ext (inclusion clockGuard.{u}) toVertex A
  · calc
      _ = (pointMap loop).thenMap move := congrArg (fun map => map.thenMap move) (circle_vertex loop)
      _ = (tensor (Map.identityMap onePoint.{u+1}) base).thenMap (pointMap next) :=
        Map.equal_of_apply_eq fun probe => congrArg (fun map => map.apply probe.2) points
      _ = _ := congrArg (tensor (Map.identityMap onePoint.{u+1}) base).thenMap (circle_vertex next).symm
  · calc
      _ = (clockMap loop).thenMap move := congrArg (fun map => map.thenMap move) (circle_clock loop)
      _ = (tensor (Map.identityMap Clock.{u}) base).thenMap (clockMap next) :=
        Map.equal_of_apply_eq fun probe => congrArg (fun map => map.apply (probe.2, probe.1.down)) lines
      _ = _ := congrArg (tensor (Map.identityMap Clock.{u}) base).thenMap (circle_clock next).symm

variable (first second : Loop over) (agrees : first.point = second.point)

include agrees in
private theorem circles_fit : (tensor vertex (Map.identityMap A)).thenMap (circleMap first) =
    (tensor vertex (Map.identityMap A)).thenMap (circleMap second) :=
  (circle_vertex first).trans ((Map.equal_of_apply_eq fun probe => congrArg (fun map => map.apply probe.2) agrees).trans
    (circle_vertex second).symm)

/-- Name both complete loops as one map of the literal raw wedge. -/
def wedgeMap : Map (Product Wedge.{u} A) E :=
  wedgeDescendProduct (circleMap first) (circleMap second) (circles_fit first second agrees)

theorem wedge_over : (wedgeMap first second agrees).thenMap over = snd Wedge.{u} A := by
  apply wedgeProduct_ext
  · exact (congrArg (fun map => map.thenMap over)
      (wedgeDescendProduct_first (circleMap first) (circleMap second) (circles_fit first second agrees))).trans (circle_over first)
  · exact (congrArg (fun map => map.thenMap over)
      (wedgeDescendProduct_second (circleMap first) (circleMap second) (circles_fit first second agrees))).trans (circle_over second)

variable (firstNext secondNext : Loop target) (agreesNext : firstNext.point = secondNext.point)

/-- Strict preservation of both whole loops gives the actual wedge triangle. -/
theorem wedge_natural (firstPoint : first.point.thenMap move = base.thenMap firstNext.point)
    (firstLine : first.line.thenMap move = (cylinderMap base).thenMap firstNext.line)
    (secondLine : second.line.thenMap move = (cylinderMap base).thenMap secondNext.line) :
    (wedgeMap first second agrees).thenMap move =
      (tensor (Map.identityMap Wedge.{u}) base).thenMap (wedgeMap firstNext secondNext agreesNext) := by
  have secondPoint : second.point.thenMap move = base.thenMap secondNext.point :=
    (congrArg (fun map => map.thenMap move) agrees.symm).trans
      (firstPoint.trans (congrArg base.thenMap agreesNext))
  apply wedgeProduct_ext
  · calc
      _ = (circleMap first).thenMap move := congrArg (fun map => map.thenMap move)
        (wedgeDescendProduct_first (circleMap first) (circleMap second) (circles_fit first second agrees))
      _ = (tensor (Map.identityMap Circle.{u}) base).thenMap (circleMap firstNext) :=
        circle_natural first base move firstPoint firstLine
      _ = _ := congrArg (tensor (Map.identityMap Circle.{u}) base).thenMap
        (wedgeDescendProduct_first (circleMap firstNext) (circleMap secondNext) (circles_fit firstNext secondNext agreesNext)).symm
  · calc
      _ = (circleMap second).thenMap move := congrArg (fun map => map.thenMap move)
        (wedgeDescendProduct_second (circleMap first) (circleMap second) (circles_fit first second agrees))
      _ = (tensor (Map.identityMap Circle.{u}) base).thenMap (circleMap secondNext) :=
        circle_natural second base move secondPoint secondLine
      _ = _ := congrArg (tensor (Map.identityMap Circle.{u}) base).thenMap
        (wedgeDescendProduct_second (circleMap firstNext) (circleMap secondNext) (circles_fit firstNext secondNext agreesNext)).symm

private theorem mapAt {U V : Context.{u}} {left right : Map U V} (same : left = right)
    {d : Nat} (probe : U.At d) : left.apply probe = right.apply probe :=
  congrArg (fun map : Map U V => map.apply probe) same

section Read

variable (attached : FamilyMap (snd Wedge.{u} A) over (Map.identityMap A))

private def axis (side : Bool) : Map Circle.{u} Wedge.{u} := if side then secondAxis else firstAxis

private theorem axis_vertex (side : Bool) : vertex.thenMap (axis side) = sharedPoint.{u} := by
  cases side <;> rfl

private def atVertex : Map A (Product Wedge.{u} A) :=
  ⟨fun parameter => (sharedPoint.apply PUnit.unit, parameter), fun _ _ => rfl⟩

private def atClock (side : Bool) : Map (Cylinder A) (Product Wedge.{u} A) where
  apply value := ((axis side).apply (clock.apply ⟨value.2⟩), value.1)
  natural value sub := Prod.ext (((axis side).natural (clock.apply ⟨value.2⟩) sub).trans
    (congrArg (axis side).apply (clock.natural ⟨value.2⟩ sub))) rfl

private theorem clock_atEnd (side sign : Bool) : (endpointMap A sign).thenMap (atClock (A := A) side) = atVertex (A := A) :=
  Map.equal_of_apply_eq fun {d} _ => Prod.ext
    ((congrArg (axis side).apply (clock_end sign)).trans
      (mapAt (axis_vertex side) (d := d) PUnit.unit)) rfl

/-- Read either original loop of a literal wedge map, keeping its shared vertex. -/
def readLoop (side : Bool) : Loop over where
  point := atVertex.thenMap attached.value
  pointOver := Map.equal_of_apply_eq fun probe => attached.over (atVertex.apply probe)
  line := (atClock side).thenMap attached.value
  lineOver := Map.equal_of_apply_eq fun probe => attached.over ((atClock side).apply probe)
  ends sign := congrArg (fun map => map.thenMap attached.value) (clock_atEnd side sign)

theorem readLoop_point (side next : Bool) : (readLoop attached side).point = (readLoop attached next).point := rfl

end Read

def wedgeName : FamilyMap (snd Wedge.{u} A) over (Map.identityMap A) :=
  ⟨wedgeMap first second agrees, fun probe => congrArg (fun map => map.apply probe) (wedge_over first second agrees)⟩

theorem read_wedgeName (side : Bool) :
    readLoop (wedgeName first second agrees) side = if side then second else first := by
  have read_axis : (tensor (axis side) (Map.identityMap A)).thenMap (wedgeMap first second agrees) =
      circleMap (if side then second else first) := by
    cases side
    · exact wedgeDescendProduct_first (circleMap first) (circleMap second) (circles_fit first second agrees)
    · exact wedgeDescendProduct_second (circleMap first) (circleMap second) (circles_fit first second agrees)
  apply Loop.ext
  · apply Map.equal_of_apply_eq
    intro d probe
    have signedAt : (axis side).apply (vertex.apply (d := d) PUnit.unit) = sharedPoint.apply PUnit.unit :=
      mapAt (axis_vertex side) (d := d) PUnit.unit
    have reads := mapAt read_axis (vertex.apply (d := d) PUnit.unit, probe)
    exact (congrArg (fun value => (wedgeMap first second agrees).apply (value, probe)) signedAt.symm).trans
      (reads.trans (mapAt (circle_vertex (if side then second else first)) (PUnit.unit, probe)))
  · apply Map.equal_of_apply_eq
    intro d probe
    exact (mapAt read_axis (clock.apply ⟨probe.2⟩, probe.1)).trans
      (mapAt (circle_clock (if side then second else first)) (⟨probe.2⟩, probe.1))

theorem wedgeName_read (attached : FamilyMap (snd Wedge.{u} A) over (Map.identityMap A)) :
    wedgeName (readLoop attached false) (readLoop attached true) (readLoop_point attached false true) = attached := by
  apply FamilyMap.equal_of_value_eq
  intro d probe
  have triangles : ∀ side,
      (tensor (axis side) (Map.identityMap A)).thenMap attached.value = circleMap (readLoop attached side) := by
    intro side
    apply product_ext (inclusion clockGuard.{u}) toVertex A
    · apply Map.equal_of_apply_eq
      intro e point
      have old := mapAt (circle_vertex (readLoop attached side)) point
      have same := congrArg (fun map => map.apply point.1) (axis_vertex side)
      exact (congrArg (fun value => attached.value.apply (value, point.2)) same).trans old.symm
    · apply Map.equal_of_apply_eq
      intro e point
      exact (mapAt (circle_clock (readLoop attached side)) point).symm
  let first := circleMap (readLoop attached false)
  let second := circleMap (readLoop attached true)
  let fits := circles_fit (readLoop attached false) (readLoop attached true) (readLoop_point attached false true)
  have exactMap : (wedgeName (readLoop attached false) (readLoop attached true) (readLoop_point attached false true)).value =
      attached.value :=
    wedgeProduct_ext
      ((wedgeDescendProduct_first first second fits).trans (triangles false).symm)
      ((wedgeDescendProduct_second first second fits).trans (triangles true).symm)
  exact mapAt exactMap probe

section ReadArrows

variable (oldName : FamilyMap (snd Wedge.{u} A) over (Map.identityMap A))
  (nextName : FamilyMap (snd Wedge.{u} C) target (Map.identityMap C))

/-- A strict wedge triangle preserves either complete attached loop. -/
theorem readLoop_name_natural (side : Bool)
    (commutes : oldName.value.thenMap move = (tensor (Map.identityMap Wedge.{u}) base).thenMap nextName.value) :
    (readLoop oldName side).name.value.thenMap move =
      (mapAlong base).value.thenMap (readLoop nextName side).name.value := by
  apply Map.equal_of_apply_eq
  rintro d ⟨parameter, clock⟩
  induction clock using Quot.ind with
  | mk tick => exact mapAt commutes ((atClock side).apply (parameter, tick))

theorem readLoop_path_natural (side : Bool)
    (commutes : oldName.value.thenMap move = (tensor (Map.identityMap Wedge.{u}) base).thenMap nextName.value) :
    (readLoop oldName side).pathMap.thenMap (applyPaths move) = base.thenMap (readLoop nextName side).pathMap :=
  (maps_iff base move (readLoop oldName side) (readLoop nextName side)).1
    (readLoop_name_natural base move oldName nextName side commutes)

end ReadArrows

end
end NatCubical.Glue.Sections.SignatureNativeWedgeAttachmentMaps
