import CubicalSignatureNativeTorusHornAttachment
import CubicalSignatureNativeCheckedTorusFreeModel

namespace NatCubical.Glue.Sections.SignatureNativeTorusCheckedHornNames

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeTorusCompositeSource (PrefixRead)
open SignatureNativeTorusCheckedFillers (data loop filler filler_natural)
open SignatureNativeCheckedTorusFreeModel (wedgeRequest wedgeCube wedgeCube_first wedgeCube_second wedgeCube_over circleCube_clock circleCube_vertex)
open SignatureNativePathInputRule (Clock)
open SignatureNativeTorusHornAttachment (FilledWedge Names boundary hornInclusion axis capName sideName constantEdge boundary_cap boundary_wall)
open SignatureNativeRawTorusProduct (Wedge ClockSquare geometricSquare geometricSquare_k geometricSquare_j signed sharedPoint)
open SignatureNativeTorusSquareCubeChart (nameBlock nameBlock_mk nameBlock_restrict name_kEnd name_jEnd liftExterior_two name_projects)
open SignatureNativePrefixRelativeMapSpaces (Product tensor snd)
open SignatureNativeVariableBaseAttachmentLifting (evaluate)
open SignatureNativePointedChoiceFilling (maps)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} (reader : PrefixRead host scope)

private abbrev E := (data reader).total
private abbrev Q := scope.total

def wedgeMap : Map (Product Wedge.{u} (Q (scope := scope))) (E reader) := evaluate (wedgeRequest reader)

private def namedFiller (order : Bool) : Map (Q (scope := scope))
    (maps SignatureNativeTorusSquareCubeChart.ClockSquare.{u+1} (E reader)) where
  apply parameter := SignatureNativeTorusSquareCubeChart.name (E reader) (filler reader order parameter).value
  natural parameter sub := by
    exact (nameBlock_restrict (E reader) (n := 2) (filler reader order parameter).value sub).trans
      (congrArg (nameBlock (E reader) (n := 2)) ((congrArg ((E reader).restrict (filler reader order parameter).value)
        (liftExterior_two sub)).trans (filler_natural reader order parameter sub)))

def fillerMap (order : Bool) : Map (Product ClockSquare.{u} (Q (scope := scope))) (E reader) :=
  (tensor geometricSquare.forward (Map.identityMap _)).thenMap (evaluate (namedFiller reader order))

private abbrev namedLoop {d : Nat} (order : Bool) (parameter : (Q (scope := scope)).At d) :=
  nameBlock (E reader) (n := 1) (d := d) ((loop reader order).line parameter)

private theorem wedge_axis (order : Bool) {d : Nat} (tick : Clock.{u}.At d) (parameter : (Q (scope := scope)).At d) :
    (wedgeMap reader).apply ((axis order).apply tick, parameter) =
      (namedLoop reader order parameter).apply (tick, genericCube d) := by
  cases order
  · exact (congrArg (fun map => map.apply (SignatureNativeRawTorusProduct.clock.apply tick, genericCube d))
      (wedgeCube_first reader parameter)).trans
        (congrArg (fun map => map.apply (tick, genericCube d)) (circleCube_clock reader false parameter))
  · exact (congrArg (fun map => map.apply (SignatureNativeRawTorusProduct.clock.apply tick, genericCube d))
      (wedgeCube_second reader parameter)).trans
        (congrArg (fun map => map.apply (tick, genericCube d)) (circleCube_clock reader true parameter))

private theorem wedge_vertex {d : Nat} (parameter : (Q (scope := scope)).At d) :
    (wedgeMap reader).apply (sharedPoint.apply PUnit.unit, parameter) = (data reader).point.apply parameter :=
  (congrArg (fun map => map.apply (SignatureNativeRawTorusProduct.vertex.apply PUnit.unit, genericCube d))
    (wedgeCube_first reader parameter)).trans
      ((congrArg (fun map => map.apply (PUnit.unit, genericCube d)) (circleCube_vertex reader false parameter)).trans
        (nameMap_generic ((data reader).point.apply parameter)))

private theorem closedConstant {d : Nat} (value : (E reader).At d) (tick : Clock.{u}.At d) :
    (nameBlock (E reader) (n := 1) (d := d) ((E reader).restrict value CubeSub.weaken)).apply (tick, genericCube d) = value := by
  rcases tick with ⟨tick⟩
  induction tick using Quot.ind with
  | mk tick =>
    exact (nameBlock_mk (E reader) (n := 1) (d := d) ((E reader).restrict value CubeSub.weaken) tick CubeSub.identity).trans
      (((E reader).compose value CubeSub.weaken _).trans
        ((congrArg ((E reader).restrict value) (SignatureNativeUniverseCotensors.clocks_join tick CubeSub.identity)).trans
          ((E reader).identity value)))

private theorem filler_cap (order : Bool) {d : Nat} (tick : Clock.{u}.At d) (parameter : (Q (scope := scope)).At d) :
    (fillerMap reader order).apply ((SignatureNativeRawTorusProduct.kFace false).apply tick, parameter) =
      (namedLoop reader order parameter).apply (tick, genericCube d) := by
  let square := (filler reader order parameter).value
  exact (congrArg (fun map => (SignatureNativeTorusSquareCubeChart.name (E reader) square).apply (map.apply tick, genericCube d))
    (geometricSquare_k false)).trans
      ((congrArg (fun map => map.apply (tick, genericCube d)) (name_kEnd (E reader) square false)).trans
        (congrArg (fun value => (nameBlock (E reader) (n := 1) (d := d) value).apply (tick, genericCube d))
          (filler reader order parameter).method))

private theorem filler_side (order side : Bool) {d : Nat} (tick : Clock.{u}.At d) (parameter : (Q (scope := scope)).At d) :
    (fillerMap reader order).apply ((SignatureNativeRawTorusProduct.jFace side).apply tick, parameter) =
      if side then (namedLoop reader (!order) parameter).apply (tick, genericCube d) else (data reader).point.apply parameter := by
  let square := (filler reader order parameter).value
  refine (congrArg (fun map => (SignatureNativeTorusSquareCubeChart.name (E reader) square).apply (map.apply tick, genericCube d))
    (geometricSquare_j side)).trans ((congrArg (fun map => map.apply (tick, genericCube d)) (name_jEnd (E reader) square side)).trans ?_)
  have reads := congrArg (fun value => (nameBlock (E reader) (n := 1) (d := d) value).apply (tick, genericCube d))
    ((filler reader order parameter).sides side)
  cases side
  · exact reads.trans (closedConstant reader ((data reader).point.apply parameter) tick)
  · exact reads

/-- The actual four-slot checker supplies a name of the common
    two-horn attachment. Its fields are the original whole J fillers. -/
def names : Names (Q (scope := scope)) (E reader) where
  onWedge := wedgeMap reader
  onFiller := fillerMap reader
  agrees order := by
    apply Map.equal_of_apply_eq
    rintro d ⟨⟨⟨x, y⟩, holds⟩, parameter⟩
    rcases holds with wall | cap
    · obtain ⟨side, atSide⟩ := (SignatureNativeClockEndpoints.clockGuard_iff.{u} x.down).mp wall
      have shape : (⟨(x, y), .inl wall⟩ : SignatureNativeGuardedCellFilling.faceContext SignatureNativeTorusHornAttachment.horn.{u} |>.At d) =
          (sideName side).apply y := Subtype.ext (Prod.ext (congrArg ULift.up atSide) rfl)
      have reads := congrArg (fun map => map.apply y) (boundary_wall.{u} order side)
      have wedge := congrArg (fun value => (wedgeMap reader).apply (value, parameter)) reads
      refine (congrArg (fun value => (wedgeMap reader).apply ((boundary order).apply value, parameter)) shape).trans ?_
      refine wedge.trans (?_ : _)
      cases side
      · exact (wedge_vertex reader parameter).trans ((filler_side reader order false y parameter).symm.trans
          (congrArg (fun value => (fillerMap reader order).apply (value.val, parameter)) shape.symm))
      · exact (wedge_axis reader (!order) y parameter).trans ((filler_side reader order true y parameter).symm.trans
          (congrArg (fun value => (fillerMap reader order).apply (value.val, parameter)) shape.symm))
    · have atCap := (SignatureNativePrefixSignedClockSystems.single_holds false y).mp cap
      have shape : (⟨(x, y), .inr cap⟩ : SignatureNativeGuardedCellFilling.faceContext SignatureNativeTorusHornAttachment.horn.{u} |>.At d) =
          capName.apply x := Subtype.ext (Prod.ext rfl (congrArg ULift.up atCap))
      have reads := congrArg (fun map => map.apply x) (boundary_cap.{u} order)
      exact (congrArg (fun value => (wedgeMap reader).apply ((boundary order).apply value, parameter)) shape).trans
        ((congrArg (fun value => (wedgeMap reader).apply (value, parameter)) reads).trans
          ((wedge_axis reader order x parameter).trans ((filler_cap reader order x parameter).symm.trans
            (congrArg (fun value => (fillerMap reader order).apply (value.val, parameter)) shape.symm))))

def selected : Map (Product FilledWedge.{u} (Q (scope := scope))) (E reader) := (names reader).name

theorem selected_reads : Names.read (selected reader) = names reader := Names.read_name _

private theorem wedge_over : (wedgeMap reader).thenMap (data reader).over = snd Wedge.{u} (Q (scope := scope)) :=
  Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.apply (point.1, genericCube _)) (wedgeCube_over reader point.2)).trans (nameMap_generic point.2)

private theorem filler_over (order : Bool) : (fillerMap reader order).thenMap (data reader).over = snd ClockSquare.{u} (Q (scope := scope)) :=
  Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.apply (geometricSquare.forward.apply point.1, genericCube _))
      (name_projects (E reader) (data reader).over (filler reader order point.2).value point.2 (filler reader order point.2).atBase)).trans
    (nameMap_generic point.2)

theorem selected_over : (selected reader).thenMap (data reader).over = snd FilledWedge.{u} (Q (scope := scope)) := by
  apply Names.map_ext
  · exact (congrArg (fun pack => pack.onWedge.thenMap (data reader).over) (selected_reads reader)).trans (wedge_over reader)
  · intro order
    exact (congrArg (fun pack => (pack.onFiller order).thenMap (data reader).over) (selected_reads reader)).trans
      (filler_over reader order)

/-- Read the recorded point, loops and whole horns along any evaluated
    site, in the original slice of the checked universe family. -/
def selectedAt {S : Context.{u}} (site : Map S (Q (scope := scope))) :
    FamilyMap (snd FilledWedge.{u} S) (data reader).over site :=
  ⟨(tensor (Map.identityMap FilledWedge) site).thenMap (selected reader), fun pair =>
    congrArg (fun map => map.apply (pair.1, site.apply pair.2)) (selected_over reader)⟩

end
end NatCubical.Glue.Sections.SignatureNativeTorusCheckedHornNames
