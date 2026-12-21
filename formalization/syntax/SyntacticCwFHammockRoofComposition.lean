import SyntacticCwFHammockWeakInverses
import SyntacticCwFHammockRoofWords
import CubicalSignatureHypercoverSpanComposition

namespace SyntacticCwF.Hammock.RoofComposition

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.SignatureHypercoverSpanComposition (pair compose)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle HypercoverSystem)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

universe u

variable {C : SortCategory.{u,u}} (M : Marking C)

local infixr:70 " ≫ " => C.thenDo

private theorem rowCases (i : Fin 2) : i = 0 ∨ i = 1 := by
  have bounded := i.isLt
  have cases : i.val = 0 ∨ i.val = 1 := by omega
  exact cases.imp (fun h => Fin.ext h) (fun h => Fin.ext h)

private def outOfMoving {A B X : C.Obj} (move : C.Hom A B) (weak : M.weak move)
    (last : C.Hom B X) : Column.Hom (markedArrowColumn M move weak) (Column.constant M 1 X) where
  component := Fin.cases (move ≫ last) (fun _ => last)
  natural {i j} step := by
    rcases rowCases i with rfl | rfl <;> rcases rowCases j with rfl | rfl
    · exact (C.id_then _).trans (C.then_id _).symm
    · exact (C.then_id _).symm
    · exact (Nat.not_succ_le_zero 0 step.down).elim
    · exact (C.id_then _).trans (C.then_id _).symm

private def intoMoving {A B : C.Obj} (move : C.Hom A B) (weak : M.weak move) :
    Column.Hom (Column.constant M 1 A) (markedArrowColumn M move weak) where
  component := Fin.cases (C.id A) (fun _ => move)
  natural {i j} step := by
    rcases rowCases i with rfl | rfl <;> rcases rowCases j with rfl | rfl
    · rfl
    · rfl
    · exact (Nat.not_succ_le_zero 0 step.down).elim
    · exact (C.id_then move).trans (C.then_id move).symm

/-- A specified square of actual marked vertical arrows defines the
    corresponding horizontal transformation of two-row columns. -/
def acrossMoving {A B P Q : C.Obj} (left : C.Hom A B) (leftMarked : M.weak left)
    (right : C.Hom P Q) (rightMarked : M.weak right)
    (upper : C.Hom A P) (lower : C.Hom B Q) (square : left ≫ lower = upper ≫ right) :
    Column.Hom (markedArrowColumn M left leftMarked) (markedArrowColumn M right rightMarked) where
  component := Fin.cases upper (fun _ => lower)
  natural {i j} step := by
    rcases rowCases i with rfl | rfl <;> rcases rowCases j with rfl | rfl
    · exact (C.id_then upper).trans (C.then_id upper).symm
    · exact square
    · exact (Nat.not_succ_le_zero 0 step.down).elim
    · exact (C.id_then lower).trans (C.then_id lower).symm

variable {W : ∀ {A B : C.Obj}, C.Hom A B → Prop}
  (system : HypercoverSystem (D := C) W) (marked : ∀ {A B} (f : C.Hom A B), W f → M.weak f)
  {X Y Z : C.Obj} (a : Cocycle (D := C) W X Y) (b : Cocycle (D := C) W Y Z)

include marked in
private theorem projectionMarked : M.weak (pair system a b).left :=
  marked _ (system.baseChange a.right b.left b.cover).property

private def leftColumn : Column M 1 :=
  markedArrowColumn M (pair system a b).left (projectionMarked M system marked a b)

private def middleColumn : Column M 1 :=
  markedArrowColumn M b.left (marked b.left b.cover)

private def firstEdge : Column.Hom (leftColumn M system marked a b) (Column.constant M 1 X) :=
  outOfMoving M (pair system a b).left (projectionMarked M system marked a b) a.left

private theorem firstEdgeMarked : (Column.marking M 1).weak (firstEdge M system marked a b) :=
  fun i => Fin.cases (motive := fun i => M.weak ((firstEdge M system marked a b).component i))
    (M.compose (projectionMarked M system marked a b) (marked a.left a.cover)) (fun _ => marked a.left a.cover) i

private def secondEdge : Column.Hom (leftColumn M system marked a b) (middleColumn M marked b) :=
  acrossMoving M (pair system a b).left (projectionMarked M system marked a b) b.left (marked b.left b.cover)
    (pair system a b).right a.right (pair system a b).square

private def thirdEdge : Column.Hom (Column.constant M 1 b.apex) (middleColumn M marked b) :=
  intoMoving M b.left (marked b.left b.cover)

private theorem thirdEdgeMarked : (Column.marking M 1).weak (thirdEdge M marked b) :=
  fun i => Fin.cases (motive := fun i => M.weak ((thirdEdge M marked b).component i))
    (M.identity b.apex) (fun _ => marked b.left b.cover) i

/-- The grid has upper row through the actual paired apex, with a
    backward identity before the last right leg. Its lower row is the
    original concatenation. The middle square is the chosen pullback. -/
def grid : Word (Column.marking M 1) (Column.constant M 1 X) (Column.constant M 1 Z) :=
  .cons .backward ⟨firstEdge M system marked a b, firstEdgeMarked M system marked a b⟩
    (.cons .forward (secondEdge M system marked a b)
      (.cons .backward ⟨thirdEdge M marked b, thirdEdgeMarked M marked b⟩
        (.cons .forward (Column.constantHom M 1 b.right) (Word.nil (M := Column.marking M 1) (Column.constant M 1 Z)))))

/-- One roof drawn without any change at the given degree. -/
def constantRoofWord {A B : C.Obj} (n : Nat) (roof : Cocycle (D := C) W A B) :
    Word (Column.marking M n) (Column.constant M n A) (Column.constant M n B) :=
  .cons .backward ⟨Column.constantHom M n roof.left, Column.constant_marked M n (marked roof.left roof.cover)⟩
    (.cons .forward (Column.constantHom M n roof.right) (Word.nil (M := Column.marking M n) (Column.constant M n B)))

/-- A fixed original roof as a vertex of its strict refinement nerve. -/
def roofVertex {A B : C.Obj} (roof : Cocycle (D := C) W A B) : Nerve.Simplex (Cocycle.category W A B) 0 where
  obj := fun _ => roof
  map := fun _ => Cocycle.Refinement.identity W roof
  map_id _ := rfl
  map_comp _ _ := ((Cocycle.category W A B).id_then _).symm

/-- In degree zero the displayed word is exactly the ordinary roof
    entrance at the object corresponding to the original roof. -/
theorem constantRoofWord_vertex {A B : C.Obj} (roof : Cocycle (D := C) W A B)
    (refinementMarked : ∀ {first next : Cocycle (D := C) W A B},
      (move : Cocycle.Refinement W first next) → M.weak move.value) :
    constantRoofWord M marked 0 roof = RoofWords.word M W refinementMarked marked (roofVertex roof) :=
  rfl

/-- The actual reduced one-simplex of the hammock mapping space. -/
noncomputable def compositionEdge : Grade M 1 X Z :=
  Word.reduce (grid M system marked a b)

private def upperTail :
    Word (Column.marking M 0) (Column.constant M 0 (pair system a b).apex) (Column.constant M 0 Z) :=
  .cons .forward (Column.constantHom M 0 (pair system a b).right)
    (.cons .backward (Edge.identity (Column.marking M 0) .backward (Column.constant M 0 b.apex))
      (.cons .forward (Column.constantHom M 0 b.right)
        (Word.nil (M := Column.marking M 0) (Column.constant M 0 Z))))

/-- The upper face reduces by dropping the actual identity and
    fusing its two forward arrows. The result is exactly the chosen
    hypercover composite, including its original pullback apex. -/
theorem compositionEdge_zero :
    (restriction M (Nerve.constantTime 0 false)).map (compositionEdge M system marked a b) =
      Word.reduce (constantRoofWord M marked 0 (compose system a b)) := by
  let head : Edge (Column.marking M 0) .backward (Column.constant M 0 X) (Column.constant M 0 (pair system a b).apex) :=
    ⟨Column.constantHom M 0 (compose system a b).left, Column.constant_marked M 0 (marked _ (compose system a b).cover)⟩
  have drops : Word.Step (.cons .backward head (upperTail M system a b))
      (.cons .backward head (.cons .forward (Column.constantHom M 0 (pair system a b).right)
        (.cons .forward (Column.constantHom M 0 b.right) (Word.nil (M := Column.marking M 0) (Column.constant M 0 Z))))) :=
    .inside head (.inside _ (.drop .backward _))
  have fuses : Word.Step
      (.cons .backward head (.cons .forward (Column.constantHom M 0 (pair system a b).right)
        (.cons .forward (Column.constantHom M 0 b.right) (Word.nil (M := Column.marking M 0) (Column.constant M 0 Z)))))
      (constantRoofWord M marked 0 (compose system a b)) :=
    .inside head (.fuse _ _ _)
  exact (restrict_word M (Nerve.constantTime 0 false) (grid M system marked a b)).trans
    (Word.reduce_eq_of_steps (.more drops (.single fuses)))

/-- The lower face is the actual concatenation followed by reduction
    in the hammock mapping space. No auxiliary composition is used. -/
theorem compositionEdge_one :
    (restriction M (Nerve.constantTime 0 true)).map (compositionEdge M system marked a b) =
      (degree M 0).thenDo (a := X) (b := Y) (c := Z)
        (Word.reduce (constantRoofWord M marked 0 a)) (Word.reduce (constantRoofWord M marked 0 b)) :=
  (restrict_word M (Nerve.constantTime 0 true) (grid M system marked a b)).trans
    (Word.reduce_append (constantRoofWord M marked 0 a) (constantRoofWord M marked 0 b)).symm

end SyntacticCwF.Hammock.RoofComposition
