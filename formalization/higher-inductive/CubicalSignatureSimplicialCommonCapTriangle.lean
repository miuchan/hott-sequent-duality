import CubicalSignatureSimplicialFiniteUnion
import CubicalSignatureSimplicialKanFibrationInversion

namespace NatCubical.Glue.Sections.SignatureSimplicialCommonCapTriangle

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve
  (OrdinalMap constantTime)
open SignatureSimplicialBoundaryProduct (Subobject)
open SignatureSimplicialFiniteUnion (union unionGlue unionPushout)
open SignatureSimplicialHorn (Shape omitVertex omit_avoids delete delete_omit)
open SignatureSimplicialMappingObject (product)
open SignatureSimplicialMonoProduct (boxMap hornBoxLifts)
open SignatureSimplicialRealization (Simplicial)

universe u
noncomputable section

local notation "Δ²" => SignatureBisimplicialSkeletalAttachment.representable 2
variable {D E B : Simplicial.{u}}
  {cap first last : Simplicial.Map D E} (front : Simplicial.Homotopy cap first) (diagonal : Simplicial.Homotopy cap last)

private abbrev face (n : Fin 3) := omitVertex (n := 1) n
private def shape : Shape := ⟨1, 0⟩

private def wall (D : Simplicial.{u}) (side : Fin 3) : Subobject (product D Δ²) where
  holds x := ∀ i, x.2.down.value i ≠ side
  restrict a _ keeps i := keeps (a.value i)

private def faceRead (side : Fin 3) {bottom top : Simplicial.Map D E}
    (h : Simplicial.Homotopy bottom top) : Simplicial.Map (wall D side).domain E :=
  ⟨fun x => h.value x.val.1 (delete x.val.2.down side x.property),
    fun a x => h.natural a x.val.1 (delete x.val.2.down side x.property)⟩

private theorem common {n : Nat} (time : OrdinalMap n 2) (h₂ : ∀ i, time.value i ≠ 2) (h₁ : ∀ i, time.value i ≠ 1) :
    time = ⟨fun _ => 0, fun _ => Fin.le_refl _⟩ := by
  apply SignatureSimplicialOrdinals.ext
  intro i
  have bounded := (time.value i).isLt
  have notTwo : (time.value i).val ≠ 2 := fun eq => h₂ i (Fin.ext eq)
  have notOne : (time.value i).val ≠ 1 := fun eq => h₁ i (Fin.ext eq)
  apply Fin.ext
  change (time.value i).val = 0
  omega

private theorem delete_zero {n : Nat} (time : OrdinalMap n 2)
    (constant : time = ⟨fun _ => 0, fun _ => Fin.le_refl _⟩)
    {side : Fin 3} (nonzero : side ≠ 0) (avoids : ∀ i, time.value i ≠ side) :
    delete time side avoids = constantTime n false := by
  apply SignatureSimplicialOrdinals.ext
  intro i
  have atVertex : (time.value i).val = 0 := congrArg (fun clock : OrdinalMap n 2 => (clock.value i).val) constant
  have positive : 0 < side.val := Nat.pos_of_ne_zero (fun zero => nonzero (Fin.ext zero))
  apply Fin.ext
  change (if (time.value i).val < side.val then (time.value i).val else (time.value i).val - 1) = 0
  simp [atVertex, positive]

private theorem overlap :
    (SignatureSimplicialFiniteUnion.intersectionLeft (wall D 2) (wall D 1)).thenMap (faceRead 2 front) =
      (SignatureSimplicialFiniteUnion.intersectionRight (wall D 2) (wall D 1)).thenMap (faceRead 1 diagonal) := by
  apply Simplicial.Map.ext
  intro n x
  have constant := common x.val.2.down x.property.1 x.property.2
  have read₂ := delete_zero x.val.2.down constant (by decide : (2 : Fin 3) ≠ 0) x.property.1
  have read₁ := delete_zero x.val.2.down constant (by decide : (1 : Fin 3) ≠ 0) x.property.2
  change front.value x.val.1 (delete x.val.2.down 2 x.property.1) =
    diagonal.value x.val.1 (delete x.val.2.down 1 x.property.2)
  rw [read₂, read₁, front.zero, diagonal.zero]

private def glued := unionGlue (wall D 2) (wall D 1) (faceRead 2 front) (faceRead 1 diagonal) (overlap front diagonal)
private def empty (D : Simplicial.{u}) : Subobject D := ⟨fun _ => False, fun _ _ h => h.elim⟩
private abbrev hornBox (D : Simplicial.{u}) := SignatureSimplicialMonoProduct.union (empty D)
  (SignatureSimplicialHorn.subobject.{u} shape)

private theorem insideUnion {n : Nat} (x : (hornBox D).domain.diagonal.grade n) :
    (union (wall D 2) (wall D 1)).holds x.val := by
  obtain ⟨side, available, avoids⟩ := x.property.resolve_left id
  have reads : side = 1 ∨ side = 2 := by
    have bounded := side.isLt
    change side.val < 3 at bounded
    have nonzero : side.val ≠ 0 := fun eq => available (Fin.ext eq)
    have values : side.val = 1 ∨ side.val = 2 := by omega
    exact values.imp Fin.ext Fin.ext
  rcases reads with rfl | rfl
  · exact Or.inr avoids
  · exact Or.inl avoids

private def nameWall : Simplicial.Map (hornBox D).domain.diagonal (union (wall D 2) (wall D 1)).domain :=
  ⟨fun x => ⟨x.val, insideUnion x⟩, fun _ _ => rfl⟩

private theorem delete_face {n : Nat} (time : OrdinalMap n 1) (side : Fin 3) :
    delete (time.comp (face side)) side (fun i => omit_avoids side (time.value i)) = time := by
  apply SignatureSimplicialOrdinals.ext
  intro i
  apply Fin.ext
  have value := congrArg (fun clock : OrdinalMap n 2 => (clock.value i).val)
    (delete_omit (time.comp (face side)) side (fun j => omit_avoids side (time.value j)))
  let read := delete (time.comp (face side)) side (fun j => omit_avoids side (time.value j))
  change (if (read.value i).val < side.val then (read.value i).val else (read.value i).val + 1) =
    (if (time.value i).val < side.val then (time.value i).val else (time.value i).val + 1) at value
  change (read.value i).val = (time.value i).val
  split at value <;> split at value <;> omega

variable {p : Simplicial.Map E B} (base : Simplicial.Map (product D Δ²) B)

/-- A comparison between two exact lifts of edges with a shared cap.
    The interior filler reads both prescribed edges before taking its
    opposite edge, which projects to the third edge of the base triangle. -/
structure Lifted where
  triangle : Simplicial.Map (product D Δ²) E
  projects : triangle.thenMap p = base
  readsFront : ∀ {n : Nat} (x : D.grade n) (time : OrdinalMap n 1),
    triangle.apply (x, ⟨time.comp (face 2)⟩) = front.value x time
  readsDiagonal : ∀ {n : Nat} (x : D.grade n) (time : OrdinalMap n 1),
    triangle.apply (x, ⟨time.comp (face 1)⟩) = diagonal.value x time

namespace Lifted

variable {front diagonal base} (filled : Lifted (p := p) front diagonal base)

/-- The far edge links the upper ends of the two specified lifts. -/
def farEdge : Simplicial.Homotopy first last where
  value x time := filled.triangle.apply (x, ⟨time.comp (face 0)⟩)
  zero x := (filled.readsFront x (constantTime _ true)).trans (front.one x)
  one x := (filled.readsDiagonal x (constantTime _ true)).trans (diagonal.one x)
  natural a x time := filled.triangle.natural a (x, ⟨time.comp (face 0)⟩)

theorem farEdge_over {n : Nat} (x : D.grade n) (time : OrdinalMap n 1) :
    p.apply (filled.farEdge.value x time) = base.apply (x, ⟨time.comp (face 0)⟩) :=
  congrArg (fun m => m.apply (x, ⟨time.comp (face 0)⟩)) filled.projects

end Lifted

/-- Fill the original horn with both complete lifts held fixed. -/
def lift (kan : SignatureSimplicialHorn.Kan p)
    (overFront : ∀ {n : Nat} (x : D.grade n) (time : OrdinalMap n 1),
      p.apply (front.value x time) = base.apply (x, ⟨time.comp (face 2)⟩))
    (overDiagonal : ∀ {n : Nat} (x : D.grade n) (time : OrdinalMap n 1),
      p.apply (diagonal.value x time) = base.apply (x, ⟨time.comp (face 1)⟩)) :
    Lifted (p := p) front diagonal base := by
  let top := nameWall.thenMap (glued front diagonal)
  let left := (unionPushout (wall D 2) (wall D 1)).readsLeft (faceRead 2 front) (faceRead 1 diagonal) (overlap front diagonal)
  let right := (unionPushout (wall D 2) (wall D 1)).readsRight (faceRead 2 front) (faceRead 1 diagonal) (overlap front diagonal)
  have agrees : top.thenMap p = (boxMap (empty D) (SignatureSimplicialHorn.subobject.{u} shape)).thenMap base := by
    apply Simplicial.Map.ext
    intro n x
    obtain leftFace | rightFace := insideUnion x
    · have reads := congrArg (fun m => m.apply ⟨x.val, leftFace⟩) left
      exact (congrArg p.apply reads).trans ((overFront x.val.1 _).trans
        (congrArg (fun a => base.apply (x.val.1, ⟨a⟩)) (delete_omit x.val.2.down 2 leftFace)))
    · have reads := congrArg (fun m => m.apply ⟨x.val, rightFace⟩) right
      exact (congrArg p.apply reads).trans ((overDiagonal x.val.1 _).trans
        (congrArg (fun a => base.apply (x.val.1, ⟨a⟩)) (delete_omit x.val.2.down 1 rightFace)))
  let filled := hornBoxLifts (empty D) p shape kan ⟨top, base, agrees⟩
  refine ⟨filled.map, filled.readsBottom, ?_, ?_⟩
  · intro n x time
    let avoids := fun i => omit_avoids (2 : Fin 3) (time.value i)
    let y : (hornBox D).domain.diagonal.grade n :=
      ⟨(x, ⟨time.comp (face 2)⟩), Or.inr ⟨2, by decide, avoids⟩⟩
    exact (congrArg (fun m => m.apply y) filled.readsTop).trans
      ((congrArg (fun m => m.apply ⟨y.val, avoids⟩) left).trans
        (congrArg (front.value x) (delete_face time 2)))
  · intro n x time
    let avoids := fun i => omit_avoids (1 : Fin 3) (time.value i)
    let y : (hornBox D).domain.diagonal.grade n :=
      ⟨(x, ⟨time.comp (face 1)⟩), Or.inr ⟨1, by decide, avoids⟩⟩
    exact (congrArg (fun m => m.apply y) filled.readsTop).trans
      ((congrArg (fun m => m.apply ⟨y.val, avoids⟩) right).trans
        (congrArg (diagonal.value x) (delete_face time 1)))

end
end NatCubical.Glue.Sections.SignatureSimplicialCommonCapTriangle
