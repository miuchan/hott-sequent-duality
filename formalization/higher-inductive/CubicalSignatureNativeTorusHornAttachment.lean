import CubicalSignatureNativeRawTorusProduct
import CubicalSignatureNativeRawTorusInitiality
import CubicalSignatureNativePrefixCellAttachmentCubes
import CubicalSignatureNativePrefixSignedClockSystems
import CubicalSignatureNativeTorusBoundaryMotions
import CubicalSignatureNativeRelativeKanSmallness

namespace NatCubical.Glue.Sections.SignatureNativeTorusHornAttachment

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePathInputRule (Clock clockGuard)
open SignatureNativeClockEndpoints (readSign readSign_end readSign_recovers readSign_restrict)
open SignatureNativePrefixSignedClockSystems (single single_holds)
open SignatureNativeGuardedCellCorners (onePoint glue glue_left glue_right)
open SignatureNativeGuardedCellFilling (faceContext pullFace inclusion)
open SignatureNativePrefixRelativeMapSpaces (Product tensor fst snd)
open SignatureNativePrefixCellAttachment (pushout seed cell)
open SignatureNativeRawTorusProduct (Wedge Circle ClockSquare kFace jFace signed signed_onFace clock clock_end sharedPoint
  firstAxis secondAxis squareGenerator loopGenerator)
open SignatureNativeTorusCells (Loops CompositeFiller)
open SignatureNativeRelativeKanSmallness (Small SmallAt pushout_small)

universe u

noncomputable section

abbrev sideFaces := pullFace clockGuard (fst Clock.{u} Clock.{u})
abbrev capFace := pullFace (single false) (snd Clock.{u} Clock.{u})

/-- The original composition horn contains the bottom method and both
    vertical walls. The result edge is supplied by the attached square. -/
def horn : CofibrantParameterFace Cofibrations.original ClockSquare.{u} := sideFaces.union capFace

abbrev hornInclusion := inclusion horn.{u}

def axis (order : Bool) : Map Clock.{u} Wedge.{u} := clock.thenMap (if order then secondAxis else firstAxis)

private theorem axis_end (order side : Bool) {d : Nat} :
    (axis.{u} order).apply (signed (d := d) side) = sharedPoint.apply PUnit.unit := by
  cases order
  · exact congrArg firstAxis.apply (clock_end.{u} side)
  · exact congrArg secondAxis.apply (clock_end.{u} side)

private abbrev onCap (order : Bool) : Map (faceContext capFace.{u}) Wedge.{u} :=
  (inclusion capFace).thenMap ((fst Clock Clock).thenMap (axis order))

private def onSide (order : Bool) : Map (faceContext sideFaces.{u}) Wedge.{u} where
  apply point := if readSign point.val.1.down then (axis (!order)).apply point.val.2 else sharedPoint.apply PUnit.unit
  natural point sub := by
    have selects := readSign_restrict.{u} point.val.1.down point.property sub
    change Wedge.restrict (if readSign point.val.1.down then (axis (!order)).apply point.val.2 else sharedPoint.apply PUnit.unit) sub =
      if readSign ((representable 1).restrict point.val.1.down sub) then (axis (!order)).apply (Clock.restrict point.val.2 sub)
        else sharedPoint.apply PUnit.unit
    rw [selects]
    cases readSign point.val.1.down
    · exact sharedPoint.natural PUnit.unit sub
    · exact (axis (!order)).natural point.val.2 sub

private theorem cap_side (order : Bool) {d : Nat} (point : ClockSquare.{u}.At d)
    (side : sideFaces.Holds point) (cap : capFace.Holds point) :
    (onSide order).apply ⟨point, side⟩ = (onCap order).apply ⟨point, cap⟩ := by
  have first : point.1 = signed (readSign point.1.down) := congrArg ULift.up (readSign_recovers.{u} point.1.down side)
  have next : point.2 = signed false := congrArg ULift.up ((single_holds false point.2).mp cap)
  change (if readSign point.1.down then (axis (!order)).apply point.2 else sharedPoint.apply PUnit.unit) = (axis order).apply point.1
  rw [next]
  refine Eq.trans ?_ (((congrArg (axis order).apply first).trans (axis_end order _)).symm)
  cases readSign point.1.down
  · rfl
  · exact axis_end (!order) false

/-- The actual guard reads the named point, method loop and argument
    loop with the declared order. The overlap is the original vertex. -/
def boundary (order : Bool) : Map (faceContext horn.{u}) Wedge.{u} :=
  glue sideFaces capFace (onSide order) (onCap order) (cap_side order)

def capName : Map Clock.{u} (faceContext horn.{u}) where
  apply point := ⟨(kFace false).apply point, .inr ((single_holds.{u} false (signed.{u} false)).mpr rfl)⟩
  natural point sub := Subtype.ext ((kFace false).natural point sub)

def sideName (side : Bool) : Map Clock.{u} (faceContext horn.{u}) where
  apply point := ⟨(jFace side).apply point, .inl (signed_onFace.{u} side)⟩
  natural point sub := Subtype.ext ((jFace side).natural point sub)

theorem boundary_cap (order : Bool) : (capName.thenMap (boundary order)) = axis.{u} order :=
  Map.equal_of_apply_eq fun point => glue_right sideFaces capFace (onSide order) (onCap order) (cap_side order)
    (capName.apply point) ((single_holds.{u} false (signed.{u} false)).mpr rfl)

def constantEdge : Map Clock.{u} Wedge.{u} := ⟨fun _ => sharedPoint.apply PUnit.unit, fun _ _ => rfl⟩

theorem boundary_wall (order side : Bool) : (sideName side).thenMap (boundary order) =
    if side then axis.{u} (!order) else constantEdge := by
  apply Map.equal_of_apply_eq
  intro d point
  refine (glue_left sideFaces capFace (onSide order) (onCap order) (cap_side order)
    ((sideName side).apply point) (signed_onFace.{u} side)).trans ?_
  change (if readSign (RelativeMapHomotopy.endPosition (e := d) side) then (axis (!order)).apply point else sharedPoint.apply PUnit.unit) = _
  rw [readSign_end]
  cases side <;> rfl

private abbrev First := pushout hornInclusion.{u} (boundary false)
private abbrev firstWedge : Map Wedge.{u} First.{u} := seed hornInclusion (boundary false)
private abbrev firstCell : Map ClockSquare.{u} First.{u} := cell hornInclusion (boundary false)
private abbrev secondBoundary := (boundary true).thenMap firstWedge

/-- A common small source records both whole J-shaped horn fillings as
    fields. Ordinary maps preserve them without a law on selected Kan. -/
abbrev FilledWedge := pushout hornInclusion.{u} secondBoundary.{u}

private abbrev includeFirst : Map First.{u} FilledWedge.{u} := seed hornInclusion secondBoundary

def namedWedge : Map Wedge.{u} FilledWedge.{u} := firstWedge.thenMap includeFirst

def filler (order : Bool) : Map ClockSquare.{u} FilledWedge.{u} :=
  if order then cell hornInclusion secondBoundary else firstCell.thenMap includeFirst

theorem filler_guard (order : Bool) : hornInclusion.thenMap (filler order) = (boundary order).thenMap namedWedge := by
  cases order
  · exact (congrArg (fun map => map.thenMap includeFirst)
      (SignatureNativePrefixCellAttachment.glue hornInclusion (boundary false))).symm
  · exact (SignatureNativePrefixCellAttachment.glue hornInclusion secondBoundary).symm

def point : Map onePoint.{u+1} FilledWedge.{u} := sharedPoint.thenMap namedWedge

def edge (order : Bool) : Map Clock.{u} FilledWedge.{u} := (axis order).thenMap namedWedge

theorem edge_end (order side : Bool) {d : Nat} : (edge.{u} order).apply (signed (d := d) side) = point.apply PUnit.unit :=
  congrArg namedWedge.apply (axis_end order side)

theorem filler_method (order : Bool) : (kFace false).thenMap (filler order) = edge.{u} order :=
  (congrArg capName.thenMap (filler_guard order)).trans
    (congrArg (fun map => map.thenMap namedWedge) (boundary_cap order))

theorem filler_wall (order side : Bool) : (jFace side).thenMap (filler order) =
    if side then edge.{u} (!order) else constantEdge.thenMap namedWedge := by
  have named := (congrArg (sideName side).thenMap (filler_guard order)).trans
    (congrArg (fun map => map.thenMap namedWedge) (boundary_wall order side))
  cases side <;> exact named

theorem filledSmall : Small.{u} FilledWedge.{u} := by
  have clockSmall := SignatureNativeRawTorusInitiality.clockSmall.{u}
  have squareSmall : Small.{u} ClockSquare.{u} := fun d => (clockSmall d).product (clockSmall d)
  have circleSmall := SignatureNativeRawTorusInitiality.circleSmall.{u}
  have wedgeSmall : Small.{u} Wedge.{u} := fun d =>
    SmallAt.of_injective Subtype.val (fun _ _ same => Subtype.ext same) ((circleSmall d).product (circleSmall d))
  exact pushout_small hornInclusion secondBoundary (pushout_small hornInclusion (boundary false) wedgeSmall squareSmall) squareSmall

section Models

open SignatureNativePrefixCellAttachmentCubes (descendProduct product_ext)

variable (Q E : Context.{u})

/-- Both supplied full fillers have their exact original method and
    side maps at every parameter, before choosing any target Kan law. -/
structure Names where
  onWedge : Map (Product Wedge.{u} Q) E
  onFiller : Bool → Map (Product ClockSquare.{u} Q) E
  agrees : ∀ order, (tensor (boundary order) (Map.identityMap Q)).thenMap onWedge =
    (tensor hornInclusion (Map.identityMap Q)).thenMap (onFiller order)

namespace Names

variable {Q E}

theorem ext {first next : Names Q E} (wedge : first.onWedge = next.onWedge) (horns : first.onFiller = next.onFiller) : first = next := by
  cases first
  cases next
  cases wedge
  cases horns
  rfl

def read (map : Map (Product FilledWedge.{u} Q) E) : Names Q E where
  onWedge := (tensor namedWedge (Map.identityMap Q)).thenMap map
  onFiller order := (tensor (filler order) (Map.identityMap Q)).thenMap map
  agrees order := Map.equal_of_apply_eq fun point => congrArg (fun (read : Map (faceContext horn.{u}) FilledWedge.{u}) =>
    map.apply (read.apply point.1, point.2))
    (filler_guard order).symm

private def firstName (data : Names Q E) : Map (Product First.{u} Q) E :=
  descendProduct hornInclusion (boundary false) Q data.onWedge (data.onFiller false) (data.agrees false)

def name (data : Names Q E) : Map (Product FilledWedge.{u} Q) E :=
  descendProduct hornInclusion secondBoundary Q (firstName data) (data.onFiller true) (data.agrees true)

theorem read_name (data : Names Q E) : read (name data) = data := by
  exact Names.ext rfl (funext fun side => by cases side <;> rfl)

/-- The point, two loops and both whole filler squares determine every
    map from the recorded horn attachment, over any exterior parameters. -/
theorem map_ext {first next : Map (Product FilledWedge.{u} Q) E}
    (wedge : (read first).onWedge = (read next).onWedge)
    (horns : ∀ side, (read first).onFiller side = (read next).onFiller side) : first = next := by
  apply product_ext hornInclusion secondBoundary Q
  · apply product_ext hornInclusion (boundary false) Q
    · exact wedge
    · exact horns false
  · exact horns true

theorem name_read (map : Map (Product FilledWedge.{u} Q) E) : name (read map) = map :=
  map_ext (congrArg Names.onWedge (read_name (read map))) (fun side => congrArg (fun pack => pack.onFiller side) (read_name (read map)))

def postcompose {F : Context.{u}} (data : Names Q E) (map : Map E F) : Names Q F where
  onWedge := data.onWedge.thenMap map
  onFiller side := (data.onFiller side).thenMap map
  agrees side := congrArg (fun read => read.thenMap map) (data.agrees side)

theorem name_natural {F : Context.{u}} (data : Names Q E) (map : Map E F) :
    name (postcompose data map) = (name data).thenMap map :=
  map_ext rfl (fun side => by cases side <;> rfl)

end Names
end Models

end
end NatCubical.Glue.Sections.SignatureNativeTorusHornAttachment
