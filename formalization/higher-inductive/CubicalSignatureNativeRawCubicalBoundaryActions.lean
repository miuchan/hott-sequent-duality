import CubicalSignatureNativeRawBoundaryDescent
import CubicalSignatureNativeGuardRelativeAlgebraMaps

namespace NatCubical.Glue.Sections.SignatureNativeRawCubicalBoundaryActions

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Endofunctor)
open SignatureNativePrefixRawArityMonos (Comparison variableArity)
open SignatureNativePrefixRecursiveFixedGuards (Parameter guard PreservesMonos)
open SignatureNativePrefixRelativeMapSpaces (Space)
open SignatureNativeRecursiveAlgebraMapSpaces (ArityAction constantCube composeCube variableAction)
open SignatureNativeGuardRelativeAlgebraMaps (GuardedAction)
open SignatureNativeRawBoundaryDescent (Overlap assemble reads_face)
open SignatureNativeRawBoundaryExpressions (thenMap)
open SignatureNativePrefixResolutionDescent (Guard Cover)

universe u v

noncomputable section

variable {A K : Context.{u}} {F G H : Endofunctor A}

/-- A raw comparison commutes with carrier maps at each whole cubical
    parameter, including all generalized probes of that parameter. -/
def Respects (map : Comparison F G) (first : ArityAction F) (next : ArityAction G) : Prop :=
  ∀ {X Y : Object A} {d : Nat} (cube : (Space X.project Y.project).At d) {e : Nat}
    (point : (F.obj X).total.At e) (clock : (representable d).At e),
      (map.value Y).val.apply ((first.apply.apply cube).val.apply (point, clock)) =
        (next.apply.apply cube).val.apply ((map.value X).val.apply point, clock)

theorem respects_composite {first : Comparison F G} {next : Comparison G H}
    {actF : ArityAction F} {actG : ArityAction G} {actH : ArityAction H}
    (before : Respects first actF actG) (after : Respects next actG actH) :
    Respects (thenMap first next) actF actH := by
  intro X Y d cube e point clock
  exact (congrArg (next.value Y).val.apply (before cube point clock)).trans (after cube _ clock)

/-- Evaluating a fixed external profile is independent of the whole
    parameterized map of recursive carriers. -/
def Stable (parameter : Parameter F K) (action : ArityAction F) : Prop :=
  ∀ {X Y : Object A} {d : Nat} (cube : (Space X.project Y.project).At d) {e : Nat}
    (point : (F.obj X).total.At e) (clock : (representable d).At e),
      (parameter.map Y).apply ((action.apply.apply cube).val.apply (point, clock)) = (parameter.map X).apply point

variable (action : ArityAction F) (parameter : Parameter F K) (stable : Stable parameter action)

section Guard

variable (face : Guard K) {X Y : Object A}

private def guardCube {d : Nat} (cube : (Space X.project Y.project).At d) :
    (Space ((guard F parameter face).obj X).project ((guard F parameter face).obj Y).project).At d where
  val := {
    apply point := ⟨(action.apply.apply cube).val.apply (point.1.val, point.2),
      (congrArg face.Holds (stable cube point.1.val point.2)).mpr point.1.property⟩
    natural point sub := Subtype.ext ((action.apply.apply cube).val.natural (point.1.val, point.2) sub) }
  property := Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply (point.1.val, point.2)) (action.apply.apply cube).property

/-- Guard restriction is a derived action once the original external
    profile is preserved. Its inclusion retains the entire input cube. -/
def guardAction : ArityAction (guard F parameter face) where
  apply := ⟨guardCube action parameter stable face, fun cube sub => Subtype.ext (Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun move => move.val.apply (point.1.val, point.2)) (action.apply.natural cube sub)))⟩
  constant d move := Subtype.ext (Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun cube => cube.val.apply (point.1.val, point.2)) (action.constant d move)))
  compose first next := Subtype.ext (Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun cube => cube.val.apply (point.1.val, point.2)) (action.compose first next)))

end Guard

section Assembly

variable {I : Type v} {full : Guard K} {faces : I → Guard K}
  (cover : Cover full faces) (pieces : ∀ i, Comparison (guard F parameter (faces i)) (variableArity A))
  (overlap : Overlap parameter pieces)

private theorem face_read (i : I) (X : Object A) {d : Nat} (point : ((guard F parameter full).obj X).total.At d)
    (onFace : (faces i).Holds ((parameter.map X).apply point.val)) :
    ((assemble parameter pieces cover overlap).value X).val.apply point = ((pieces i).value X).val.apply ⟨point.val, onFace⟩ :=
  congrArg (fun comparison => (comparison.value X).val.apply ⟨point.val, onFace⟩)
    (reads_face parameter pieces cover overlap i)

/-- The original cover inherits cubical naturality from its local raw
    expressions. A face active at the input stays active at the checked
    output because the cut retains its original parameter. -/
theorem respects_assembly (checked : ∀ i, Respects (pieces i) (guardAction action parameter stable (faces i)) variableAction) :
    Respects (assemble parameter pieces cover overlap) (guardAction action parameter stable full) variableAction := by
  intro X Y d cube e point clock
  obtain ⟨i, active⟩ := (cover.visible ((parameter.map X).apply point.val)).mp point.property
  let after := ((guardAction action parameter stable full).apply.apply cube).val.apply (point, clock)
  have later : (faces i).Holds ((parameter.map Y).apply after.val) :=
    (congrArg (faces i).Holds (stable cube point.val clock)).mpr active
  exact (face_read parameter cover pieces overlap i Y after later).trans
    ((checked i cube ⟨point.val, active⟩ clock).trans
      (congrArg (fun value => cube.val.apply (value, clock)) (face_read parameter cover pieces overlap i X point active).symm))

private theorem assembled_natural {X Y : Object A} (move : SignatureNativePrefixRecursiveCellTower.Move X Y) :
    ((guard F parameter full).map move).val.thenMap ((assemble parameter pieces cover overlap).value Y).val =
      ((assemble parameter pieces cover overlap).value X).val.thenMap move.val :=
  (congrArg Subtype.val ((assemble parameter pieces cover overlap).natural move)).symm

/-- Generate the guarded action used by cotensor and free-algebra
    comparison. The whole boundary law is proved from the original
    face checks, rather than assumed for the glued rule. -/
def guardedAction (mono : PreservesMonos F)
    (checked : ∀ i, Respects (pieces i) (guardAction action parameter stable (faces i)) variableAction) :
    GuardedAction (SignatureNativePrefixRecursiveFixedGuards.signature F parameter full
      (assemble parameter pieces cover overlap).value (assembled_natural parameter cover pieces overlap) mono) where
  input := action
  guard := guardAction action parameter stable full
  include_natural _ := rfl
  boundary_natural cube := Subtype.ext (Map.equal_of_apply_eq fun point =>
    respects_assembly action parameter stable cover pieces overlap checked cube point.1 point.2)

end Assembly

end
end NatCubical.Glue.Sections.SignatureNativeRawCubicalBoundaryActions
