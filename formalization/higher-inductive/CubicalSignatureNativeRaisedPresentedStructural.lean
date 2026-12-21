import CubicalSignatureNativeRaisedPresentedComparison
import CubicalSignatureNativeRaisedStructuralGuards

namespace NatCubical.Glue.Sections.SignatureNativeRaisedPresentedStructural

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanSmallness (raised)
open SignatureNativeRaisedTableSupport (raiseObject)
open SignatureNativeRaisedStructuralCharts (Chart RaisedIndex parameterChart productChart)
open SignatureNativeRaisedStructuralGuards (ParameterMatch faceUp guardChart)
open SignatureNativeRaisedPresentedComparison (Presented Witness observe observe_amalgam observe_project)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor)
open SignatureNativePrefixRecursiveFixedGuards (Parameter)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativePrefixRawArityMonos (vertical)

universe u

noncomputable section

variable {A : Context.{u}}

section Basic

private def represent (d : Nat) : Context.{u} where
  At e := ULift.{u+1,0} ((representable d).At e)
  restrict point sub := ⟨(representable d).restrict point.down sub⟩
  identity point := congrArg ULift.up ((representable d).identity point.down)
  compose point first next := congrArg ULift.up ((representable d).compose point.down first next)
  congruent {_ _} point {_ _} same := congrArg ULift.up ((representable d).congruent point.down same)

private def name {Y : Object (raised A)} {d : Nat} (point : Y.total.At d) : Map (represent.{u} d) Y.total :=
  (⟨ULift.down, fun _ _ => rfl⟩ : Map (represent d) (representable d)).thenMap (nameMap point)

private abbrev parameter {Y : Object (raised A)} {d : Nat} (point : Y.total.At d) : Map (represent.{u} d) A :=
  (name point).thenMap (Y.project.thenMap ⟨ULift.down, fun _ _ => rfl⟩)

private def namedObject {Y : Object (raised A)} {d : Nat} (point : Y.total.At d) : Object A :=
  ⟨represent d, parameter point⟩

private def nameView {Y : Object (raised A)} {d : Nat} (point : Y.total.At d) :
    Move (raiseObject (namedObject point)) Y :=
  ⟨⟨fun name => (nameMap point).apply name.down.down, fun name sub => (nameMap point).natural name.down.down sub⟩, rfl⟩

theorem carrier (A : Context.{u}) : Presented (SignatureNativeRaisedStructuralCharts.carrier A) :=
  fun _ {d} point => ⟨⟨namedObject point, nameView point, ⟨genericCube d⟩, nameMap_generic point⟩⟩

/-- A whole vertical path has one old probe for its entire line. Its
projected result cube remains stationary over that very same probe. -/
theorem path (A : Context.{u}) : Presented (SignatureNativeRaisedStructuralCharts.path A) := by
  intro Y d point
  let line : Y.total.At (d+1) := point.val.2
  let old := namedObject line
  let witnessed : (vertical (A := A) |>.obj old).total.At d := ⟨(point.val.1.down, ⟨genericCube (d+1)⟩),
    (congrArg (fun value : Y.total.At (d+1) => (Y.project.apply value).down) (nameMap_generic line)).trans
      (congrArg ULift.down point.property)⟩
  exact ⟨⟨old, nameView line, witnessed, Subtype.ext (Prod.ext rfl (nameMap_generic (d := d+1) line))⟩⟩

private def empty : Context.{u} where
  At _ := PEmpty.{u+2}
  restrict point _ := point.elim
  identity point := point.elim
  compose point _ _ := point.elim
  congruent {_ _} point {_ _} _ := point.elim

private abbrev emptyObject (A : Context.{u}) : Object A :=
  ⟨empty, ⟨fun cube => cube.elim, fun cube _ => cube.elim⟩⟩

private def emptyView (Y : Object (raised A)) : Move (raiseObject (emptyObject A)) Y :=
  ⟨⟨fun cube => cube.down.elim, fun cube _ => cube.down.elim⟩, Map.equal_of_apply_eq fun cube => cube.down.elim⟩

theorem fixed (value : Object A) : Presented (SignatureNativeRaisedStructuralCharts.fixed value) :=
  fun Y {_} point => ⟨⟨emptyObject A, emptyView Y, point.down, rfl⟩⟩

end Basic

section Parameter

variable {F : Endofunctor A} {G : Endofunctor (raised A)} (chart : Chart F G) (has : Presented chart)

include has

/-- A fixed parameter is lifted without any extra probe of the
upper carrier. -/
theorem external (K : Context.{u}) : Presented (parameterChart chart K) := by
  intro Y d point
  obtain ⟨given⟩ := has Y point.1
  exact ⟨⟨given.old, given.view, (given.input, point.2.down), Prod.ext given.reads rfl⟩⟩

variable {K : Context.{u}} (old : Parameter F K) (new : Parameter G (raised K))
  (reads : ParameterMatch chart old new) (face : Guard K)

/-- A guarded upper cube has a probe with its actual original guard
active, using the original parameter equation and its naturality. -/
theorem guarded : Presented (guardChart chart old new reads face) := by
  intro Y d point
  obtain ⟨given⟩ := has Y point.val
  have params : ((new.map Y).apply point.val).down = (old.map given.old).apply given.input :=
    (congrArg (fun value => ((new.map Y).apply value).down) given.reads).symm.trans
      ((congrArg (fun map => (map.apply ((chart.name given.old).val.apply ⟨given.input⟩)).down) (new.natural given.view)).trans
        (congrArg (fun map => (map.apply ⟨given.input⟩).down) (reads given.old)))
  have active : face.Holds ((old.map given.old).apply given.input) := params ▸ point.property
  exact ⟨⟨given.old, given.view, ⟨given.input, active⟩, Subtype.ext given.reads⟩⟩

end Parameter

section Product

variable {I : Type u} {F : I → Endofunctor A} {G : I → Endofunctor (raised A)}
  (parts : ∀ i, Chart (F i) (G i)) (has : ∀ i, Presented (parts i))

include has

/-- Products use one old carrier for every original position, of
arbitrary original small width. The upper projected index agrees
with each old input index by the original slice equation. -/
theorem product : Presented (productChart parts) := by
  intro Y d point
  let named (i : RaisedIndex I) := Classical.choice (has i.down Y (point.val.2 i))
  let pieces (i : RaisedIndex I) := (named i).old
  let views (i : RaisedIndex I) := (named i).view
  let common := SignatureNativeRaisedProbeAmalgam.object pieces views
  let embed := SignatureNativeRaisedProbeAmalgam.embed pieces views
  let join (i : RaisedIndex I) := SignatureNativeRaisedProbeAmalgam.insert pieces views i
  let real (i : RaisedIndex I) := ((F i.down).map (join i)).val.apply (named i).input
  have chartReads (i : RaisedIndex I) : observe (parts i.down) embed (real i) = point.val.2 i :=
    (observe_amalgam (parts i.down) pieces views i (named i).input).trans (named i).reads
  have over (i : RaisedIndex I) : ((F i.down).obj common).project.apply (real i) = point.val.1.down :=
    congrArg ULift.down ((observe_project (parts i.down) embed (real i)).symm.trans
      ((congrArg ((G i.down).obj Y).project.apply (chartReads i)).trans (point.property i)))
  refine ⟨⟨common, embed, ⟨(point.val.1.down, fun i => real ⟨i⟩), fun i => over ⟨i⟩⟩, ?_⟩⟩
  exact Subtype.ext (Prod.ext rfl (funext chartReads))

end Product
end
end NatCubical.Glue.Sections.SignatureNativeRaisedPresentedStructural
