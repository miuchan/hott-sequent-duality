import CubicalSignatureNativeRawSubstitutionExpressions

namespace NatCubical.Glue.Sections.SignatureNativeRawBoundaryReindex

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Endofunctor)
open SignatureNativePrefixRecursiveFixedGuards (Parameter guard)
open SignatureNativePrefixRawArityMonos (Comparison variableArity)
open SignatureNativeRawBoundaryExpressions (thenMap)
open SignatureNativeRawBoundaryDescent (Overlap assemble reads_face)
open SignatureNativeRawSubstitutionExpressions (restrict comparison_ext)
open SignatureNativePrefixResolutionDescent (Guard Cover)
open SignatureNativeGuardedCellFilling (pullFace)

universe u v

noncomputable section

variable {A K Q : Context.{u}} {F G : Endofunctor A} (cut : Comparison F G) (before : Parameter F K)
  (after : Parameter G Q) (profile : Map K Q)
  (square : ∀ X, (cut.value X).val.thenMap (after.map X) = (before.map X).thenMap profile)

include square in
private theorem active_at (face : Guard Q) (X : Object A) {d : Nat} (point : (F.obj X).total.At d)
    (active : (pullFace face profile).Holds ((before.map X).apply point)) :
    face.Holds ((after.map X).apply ((cut.value X).val.apply point)) := by
  have name : (after.map X).apply ((cut.value X).val.apply point) = profile.apply ((before.map X).apply point) :=
    congrArg (fun map : Map (F.obj X).total Q => map.apply point) (square X)
  exact (congrArg face.Holds name).mpr active

/-- Pull a guarded raw term back along the original external profile.
    The raw cut preserves the full arity input, including dependent slots. -/
def guardCut (face : Guard Q) : Comparison (guard F before (pullFace face profile)) (guard G after face) :=
  restrict cut before after (pullFace face profile) face fun X {_} point active =>
    active_at cut before after profile square face X point active

variable {I : Type v} {full : Guard Q} {faces : I → Guard Q}

theorem pullCover (cover : Cover full faces) : Cover (pullFace full profile) (fun i => pullFace (faces i) profile) :=
  ⟨fun point => cover.visible (profile.apply point)⟩

variable (pieces : ∀ i, Comparison (guard G after (faces i)) (variableArity A))

def pullPieces : ∀ i, Comparison (guard F before (pullFace (faces i) profile)) (variableArity A) :=
  fun i => thenMap (guardCut cut before after profile square (faces i)) (pieces i)

/-- The original overlap checks transport to the actual pulled guards.
    Both pieces evaluate at the very same substituted input. -/
theorem pullOverlap (agree : Overlap after pieces) : Overlap before (pullPieces cut before after profile square pieces) := by
  intro first next X d point left right
  have leftActive := active_at cut before after profile square (faces first) X point left
  have rightActive := active_at cut before after profile square (faces next) X point right
  exact agree first next X ((cut.value X).val.apply point) leftActive rightActive

variable (cover : Cover full faces) (agree : Overlap after pieces)

/-- Checking and gluing the transported faces commutes with the actual
    raw cut. This applies to every result-slice carrier and cubical rank. -/
theorem assemble_natural :
    thenMap (guardCut cut before after profile square full) (assemble after pieces cover agree) =
      assemble before (pullPieces cut before after profile square pieces) (pullCover profile cover)
        (pullOverlap cut before after profile square pieces agree) := by
  apply comparison_ext
  intro X
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  obtain ⟨i, active⟩ := ((pullCover profile cover).visible ((before.map X).apply point.val)).mp point.property
  let localPoint : ((guard F before (pullFace (faces i) profile)).obj X).total.At d := ⟨point.val, active⟩
  let moved := (guardCut cut before after profile square (faces i)).value X |>.val.apply localPoint
  have old := congrArg (fun compare => (compare.value X).val.apply moved) (reads_face after pieces cover agree i)
  have pulled := congrArg (fun compare => (compare.value X).val.apply localPoint)
    (reads_face before (pullPieces cut before after profile square pieces) (pullCover profile cover)
      (pullOverlap cut before after profile square pieces agree) i)
  exact old.trans pulled.symm

end
end NatCubical.Glue.Sections.SignatureNativeRawBoundaryReindex
