import SyntacticCwFHammockMovingCutWeightCoverage

namespace SyntacticCwF.Hammock.PrefixFiltration

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofNerves
open SignatureSimplicialBoundaryProduct (Subobject)
open Word.FinalForward (before decompose assemble forwardEdge tip assemble_decompose decompose_assemble assemble_post)

universe u
noncomputable section

/-- Separating the last forward column does not increase length. -/
theorem beforeLength {C : SortCategory.{u,u}} {M : Marking C} {X Y : C.Obj}
    (w : Word M X Y) : (Word.FinalForward.read w).before.length ≤ w.length := by
  induction w with
  | nil => exact Nat.le_refl 0
  | cons direction f tail ih =>
    cases tail with
    | nil =>
      cases direction with
      | forward => exact Nat.zero_le 1
      | backward => exact Nat.le_refl 1
    | cons d b rest => exact Nat.succ_le_succ ih

/-- A trailing forward arrow changes only the represented return
    after normalization, including when its last column is deleted. -/
theorem appendForward {C : SortCategory.{u,u}} {M : Marking C} {X Y Z : C.Obj}
    (w : Word M X Y) (f : C.Hom Y Z) :
    (decompose (Word.reduce (w.append (forwardEdge f)))).1 = (decompose (Word.reduce w)).1 := by
  let names := decompose (Word.reduce w)
  have reduced :
      Word.reduce (w.append (forwardEdge f)) = assemble ⟨names.1, C.thenDo names.2 f⟩ :=
    (Word.reduce_append_left w (forwardEdge f)).symm.trans
      ((congrArg (fun t => Word.reduce (t.val.append (forwardEdge f))) (assemble_decompose (Word.reduce w)).symm).trans
        (assemble_post names f))
  exact congrArg Sigma.fst ((congrArg decompose reduced).trans (decompose_assemble _))

variable {C : SortCategory.{u,u}} (M : Marking C) (X : C.Obj)

/-- Restricting the original rows and re-reading the trailing forward
    arrow never increases the length of the represented prefix. -/
theorem restrict_length {m n : Nat} (shape : Nerve.OrdinalMap m n) (q : RepresentableDegrees.Generator M X n) :
    (before (RepresentableDegrees.restrictedGenerator M X shape q).1).length ≤ (before q).length := by
  let F := Column.restrictFunctor M shape
  let keeps {A B : Column M n} (f : Column.Hom A B) (marked : (Column.marking M n).weak f) :=
    Column.restrict_marked shape marked
  let old := before q
  let f := RepresentableDegrees.nameLast M (A := tip q) (C.id (RepresentableDegrees.domain M X q))
  let shortened := old.map (Column.marking M m) F keeps
  let right := F.map f
  have preservesAppend :
      (old.append (forwardEdge f)).map (Column.marking M m) F keeps = shortened.append (forwardEdge right) :=
    Word.map_append _ _ _ _ _
  have reduces :
      (restriction M shape).map (RepresentableDegrees.write M X ⟨q, C.id _⟩) =
        Word.reduce (shortened.append (forwardEdge right)) :=
    (restrict_word M shape (old.append (forwardEdge f))).trans (congrArg Word.reduce preservesAppend)
  have reads :
      (RepresentableDegrees.restrictedGenerator M X shape q).1 = (decompose (Word.reduce shortened)).1 :=
    (congrArg (fun w => (RepresentableDegrees.read M X w).1) reduces).trans (appendForward shortened right)
  have bounded := Nat.le_trans (beforeLength (Word.reduce shortened).val) (Word.length_reduce_le shortened)
  exact Nat.le_trans (Nat.le_of_eq (congrArg (fun g => (before g).length) reads))
    (Nat.le_trans bounded (Nat.le_of_eq (Word.length_map (Column.marking M m) F keeps old)))

/-- The bounded prefixes are subobjects of the actual original weight
    and use the original represented domain changes. -/
def shapes (width : Nat) : Subobject (RepresentableWeight.weight M X).shapes where
  holds q := (before q).length ≤ width
  restrict a q proof := Nat.le_trans (restrict_length M X a q) proof

theorem lowWidth {n : Nat} (q : (RepresentableWeight.weight M X).shapes.grade n) :
    (MovingCutWeight.shapes M X).holds q ↔ (shapes M X 2).holds q :=
  MovingCutWeightCoverage.retained_iff_length M X q

end
end SyntacticCwF.Hammock.PrefixFiltration
