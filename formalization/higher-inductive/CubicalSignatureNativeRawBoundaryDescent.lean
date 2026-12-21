import CubicalSignatureNativeRawBoundaryExpressions
import CubicalSignatureNativePrefixSignedCornerCharts

namespace NatCubical.Glue.Sections.SignatureNativeRawBoundaryDescent

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor)
open SignatureNativePrefixRecursiveFixedGuards (Parameter guard)
open SignatureNativePrefixRawArityMonos (Comparison variableArity)
open SignatureNativeRawBoundaryExpressions (thenMap)
open SignatureNativePrefixResolutionDescent (Guard Cover)
open SignatureNativePrefixSignedCornerCharts (meet meet_holds)

universe u v

noncomputable section

variable {A K : Context.{u}} {F : Endofunctor A} (parameter : Parameter F K)

/-- Restriction along the inclusion of written external faces retains
    the same whole arity input in the raw result slice. -/
def restrictFace {small large : Guard K} (implies : ∀ {d} (name : K.At d), small.Holds name → large.Holds name) :
    Comparison (guard F parameter small) (guard F parameter large) where
  value X := ⟨⟨fun point => ⟨point.val, implies ((parameter.map X).apply point.val) point.property⟩,
    fun _ _ => rfl⟩, rfl⟩
  natural _ := rfl

variable {I : Type v} {full : Guard K} {faces : I → Guard K}

def enter (cover : Cover full faces) (i : I) : Comparison (guard F parameter (faces i)) (guard F parameter full) :=
  restrictFace parameter fun name active => (cover.visible name).mpr ⟨i, active⟩

variable (pieces : ∀ i, Comparison (guard F parameter (faces i)) (variableArity A))

def Overlap : Prop :=
  ∀ i j (X : Object A) {d : Nat} (point : (F.obj X).total.At d)
    (left : (faces i).Holds ((parameter.map X).apply point)) (right : (faces j).Holds ((parameter.map X).apply point)),
      ((pieces i).value X).val.apply ⟨point, left⟩ = ((pieces j).value X).val.apply ⟨point, right⟩

/-- The compatibility check can use two actual typed expressions on
    each literal intersection of the original external faces. -/
theorem overlap_of_corners
    (original : ∀ i j,
      thenMap (restrictFace parameter (small := meet (faces i) (faces j)) (large := faces i) fun _ active => active.1) (pieces i) =
      thenMap (restrictFace parameter (small := meet (faces i) (faces j)) (large := faces j) fun _ active => active.2) (pieces j)) :
    Overlap parameter pieces := by
  intro i j X d point left right
  let corner : ((guard F parameter (meet (faces i) (faces j))).obj X).total.At d := ⟨point, left, right⟩
  exact congrArg (fun compare => (compare.value X).val.apply corner) (original i j)

variable (cover : Cover full faces) (agree : Overlap parameter pieces)

private def label {X : Object A} {d : Nat} (point : ((guard F parameter full).obj X).total.At d) : I :=
  Classical.choose ((cover.visible ((parameter.map X).apply point.val)).mp point.property)

private theorem active {X : Object A} {d : Nat} (point : ((guard F parameter full).obj X).total.At d) :
    (faces (label parameter cover point)).Holds ((parameter.map X).apply point.val) :=
  Classical.choose_spec ((cover.visible ((parameter.map X).apply point.val)).mp point.property)

private def read (X : Object A) {d : Nat} (point : ((guard F parameter full).obj X).total.At d) : X.total.At d :=
  ((pieces (label parameter cover point)).value X).val.apply ⟨point.val, active parameter cover point⟩

include agree in
private theorem read_at (X : Object A) {d : Nat} (point : ((guard F parameter full).obj X).total.At d)
    (i : I) (itsFace : (faces i).Holds ((parameter.map X).apply point.val)) :
    read parameter pieces cover X point = ((pieces i).value X).val.apply ⟨point.val, itsFace⟩ :=
  agree (label parameter cover point) i X point.val (active parameter cover point) itsFace

/-- Assemble the original checked faces as a natural boundary on all
    raw carriers. Newly active faces after substitution give the same
    value on the whole overlap. -/
def assemble : Comparison (guard F parameter full) (variableArity A) where
  value X := ⟨{
    apply := read parameter pieces cover X
    natural := fun point sub => by
      let i := label parameter cover point
      let hasFace := active parameter cover point
      let moved := ((guard F parameter full).obj X).total.restrict point sub
      have after : (faces i).Holds ((parameter.map X).apply moved.val) :=
        (congrArg (fun value => (faces i).Holds value) ((parameter.map X).natural point.val sub)).mp
          ((faces i).stable hasFace sub)
      exact (((pieces i).value X).val.natural ⟨point.val, hasFace⟩ sub).trans
        (read_at parameter pieces cover agree X moved i after).symm },
    Map.equal_of_apply_eq fun point =>
      congrArg (fun map => map.apply ⟨point.val, active parameter cover point⟩)
        ((pieces (label parameter cover point)).value X).property⟩
  natural f := Subtype.ext (Map.equal_of_apply_eq fun point => by
    let i := label parameter cover point
    let hasFace := active parameter cover point
    let moved := ((guard F parameter full).map f).val.apply point
    have after : (faces i).Holds ((parameter.map _).apply moved.val) :=
      (congrArg (fun map => (faces i).Holds (map.apply point.val)) (parameter.natural f)).mpr hasFace
    exact (congrArg (fun map => map.val.apply ⟨point.val, hasFace⟩) ((pieces i).natural f)).trans
      (read_at parameter pieces cover agree _ moved i after).symm)

private theorem comparison_ext {L R : Endofunctor A} {first next : Comparison L R}
    (values : first.value = next.value) : first = next := by
  cases first
  cases next
  cases values
  rfl

theorem reads_face (i : I) : thenMap (enter parameter cover i) (assemble parameter pieces cover agree) = pieces i :=
  comparison_ext (funext fun X => Subtype.ext (Map.equal_of_apply_eq fun point =>
    read_at parameter pieces cover agree X (((enter parameter cover i).value X).val.apply point) i point.property))

end
end NatCubical.Glue.Sections.SignatureNativeRawBoundaryDescent
