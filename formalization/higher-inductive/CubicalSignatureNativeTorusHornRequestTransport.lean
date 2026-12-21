import CubicalSignatureNativeTorusHornRequestImage
import CubicalSignatureNativeTorusHornPreservation
import CubicalSignatureNativeCheckedTorusWedgeAgreement

namespace NatCubical.Glue.Sections.SignatureNativeTorusHornRequestTransport

open BoundSides (CubeSub)
open BasedIdentity (PointedFamily PointedMap)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeTorusCompositeSource (PrefixRead)
open SignatureNativeTorusCheckedFillers (data loop loop_end basedArgument motive)
open SignatureNativeTorusMotiveFiller (line)
open SignatureNativeTorusJTransport (OriginalReads loopName)
open SignatureNativeTorusHornReads (ambientBox)
open SignatureNativeTorusHornRequestImage (request request_named)
open SignatureNativeTorusHornPreservation (PathLineMap mapPaths compositionBox_map)
open SignatureNativeRawTorusProduct (Wedge ClockSquare geometricSquare sharedPoint)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open SignatureNativeTorusCheckedHornNames (wedgeMap)
open SignatureNativeCheckedTorusWedgeAgreement (lexicalWedge lexical_read_loop lexical_read_path)
open SignatureNativeWedgeAttachmentMaps (readLoop readLoop_path_natural)
open SignatureNativePrefixLoopAttachment (Loop)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (applyPaths)

universe u

noncomputable section

variable {firstHost nextHost : Host.{u}} {firstScope nextScope : Scope.{u}}
  (first : PrefixRead firstHost firstScope) (next : PrefixRead nextHost nextScope)
  {change : Map firstScope.total nextScope.total}
  (move : FamilyMap (data first).over (data next).over change)
  (reads : OriginalReads first next (Map.identityMap firstScope.total) change move)

/-- Reading the whole original wedge strictly supplies the exact
    point and loop data needed to transport an input J box. -/
theorem reads_of_wedge (same : (wedgeMap first).thenMap move.value =
    (tensor (Map.identityMap Wedge.{u}) change).thenMap (wedgeMap next)) :
    OriginalReads first next (Map.identityMap firstScope.total) change move where
  index := rfl
  point := by
    have pointAt {h : Host.{u}} {s : Scope.{u}} (r : PrefixRead h s) :
        (readLoop (lexicalWedge r) false).point = (data r).point :=
      congrArg Loop.point (lexical_read_loop r false)
    apply Map.equal_of_apply_eq
    intro d p
    have firstRead : (wedgeMap first).apply (sharedPoint.{u}.apply PUnit.unit, p) = (data first).point.apply p :=
      congrArg (fun m => m.apply p) (pointAt first)
    have nextRead : (wedgeMap next).apply (sharedPoint.{u}.apply PUnit.unit, change.apply p) =
        (data next).point.apply (change.apply p) := congrArg (fun m => m.apply (change.apply p)) (pointAt next)
    have checked := congrArg (fun m => m.apply (sharedPoint.{u}.apply PUnit.unit, p)) same
    exact (congrArg move.value.apply firstRead).symm.trans (checked.trans nextRead)
  loops side :=
    (congrArg (fun map => map.thenMap (applyPaths move.value)) (lexical_read_path first side).symm).trans
      ((readLoop_path_natural change move.value (lexicalWedge first) (lexicalWedge next) side same).trans
        (congrArg change.thenMap (lexical_read_path next side)))

private def pointed : PointedMap (data first) (data next) change :=
  ⟨move, fun parameter => congrArg (fun map => map.apply parameter) reads.point⟩

include reads in
private theorem loop_reads (order : Bool) {d : Nat} (p : firstScope.total.At d) :
    move.value.apply ((loop first order).line p) = (loop next order).line (change.apply p) :=
  congrArg (fun map => map.apply p) (reads.loops order)

private abbrev earlierLine (order : Bool) := line (data first) (loop first order)
private abbrev laterLine (order : Bool) := line (data next) (loop next order)

include reads in
private theorem path_reads (order : Bool) : PathLineMap (parameters := (pointed first next move reads).basedMap)
    move (earlierLine first order) (laterLine next order) where
  line p := (change.natural p.parameter CubeSub.weaken).symm
  endpoint side := by
    intro d p
    cases side
    · exact (move.value.natural ((loop first order).line p.parameter) (CubeSub.close false)).symm.trans
        (congrArg (fun value => (data next).total.restrict value (CubeSub.close false))
          (loop_reads first next move reads order p.parameter))
    · exact (move.value.natural p.path (CubeSub.close true)).symm

private def pathValues (order : Bool) := mapPaths move (earlierLine first order) (laterLine next order)
  (path_reads first next move reads order)

include reads in
private theorem root_box (order : Bool) {d : Nat} (p : firstScope.total.At d) :
    (pathValues first next move reads order).mapBox ((motive first order).box (basedArgument first order p)) =
      (motive next order).box (basedArgument next order (change.apply p)) := by
  let f := pointed first next move reads
  let input := basedArgument first order p
  have readsInput : f.basedMap.apply input = basedArgument next order (change.apply p) :=
    PointedFamily.Based.equal rfl (loop_reads first next move reads (!order) p)
  apply Box.ext_components
  · exact (f.contraction input).trans (congrArg (data next).contraction readsInput)
  · rfl
  · exact Sigma.ext (f.refl p) (PathLine.Member.heq_value (f.refl p) (loop_reads first next move reads order p))
  · intro e sub before after
    exact (Extent.empty_elim after).elim

include reads in
/-- The whole expanded request transports along a map preserving the
    original point and both loops. The map's behaviour on chosen
    composition is irrelevant to this equality of inputs. -/
theorem ambientBox_map (order : Bool) {d : Nat} (p : firstScope.total.At d) :
    move.mapBox (ambientBox first order p) = ambientBox next order (change.apply p) := by
  let box := (motive first order).box (basedArgument first order p)
  let span := pathValues first next move reads order
  exact (compositionBox_map move (earlierLine first order) (laterLine next order)
    (path_reads first next move reads order) box.fillingBox).trans
    (congrArg (laterLine next order).compositionBox
      ((span.mapBox_filling box).trans (congrArg Box.fillingBox (root_box first next move reads order p))))

include reads in
/-- In particular every physical probe names the transported old
    request whenever the original point and loops are transported. -/
theorem request_map (order : Bool) {d : Nat} (tick : ClockSquare.{u}.At d) (p : firstScope.total.At d) :
    move.mapBox ((request first order).apply (tick, p)).val =
      ((request next order).apply (tick, change.apply p)).val := by
  let raw := geometricSquare.{u}.forward.apply tick
  have exactClock : geometricSquare.{u}.backward.apply raw = tick := geometricSquare.{u}.backward_forward tick
  refine (congrArg (fun t => move.mapBox ((request first order).apply (t, p)).val) exactClock).symm.trans ?_
  refine Eq.trans ?_ (congrArg (fun t => ((request next order).apply (t, change.apply p)).val) exactClock)
  obtain ⟨name⟩ := raw
  induction name using Quot.ind with
  | mk chosen =>
    rw [request_named, request_named]
    rw [← move.mapBox_pull, ambientBox_map first next move reads]

end
end NatCubical.Glue.Sections.SignatureNativeTorusHornRequestTransport
