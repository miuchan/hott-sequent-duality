import SyntacticCwFHammockDistinguishedNumberedInsertion
import SyntacticCwFHammockLowZeroRealized

namespace SyntacticCwF.Hammock.DistinguishedColumn

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction (nativeRealization)
open IdentitySubsets (Padding preserveAll)
open FixedShapes (Diagram transpose toWord wordSigns)

universe u

namespace ZeroInsertion

open LowCompression.ZeroLeft.WithTail (shortCategory longCategory shortSigns longSigns insertion insert realizedInverse)

variable {C : SortCategory.{u,u}} (M : Marking C) {l : Nat} (suffix : Fin l → Direction) {X Y : C.Obj}

private theorem preserveAll_padding {A B : C.Obj} (word : Word M A B) :
    Padding (preserveAll (wordSigns word)) word word := by
  induction word with
  | nil A => exact .nil A
  | cons sign edge _ ih => exact .keep sign edge ih

private theorem insert_transpose {n : Nat} (simplex : Nerve.Simplex (shortCategory M suffix X Y) n) :
    transpose (simplex.comp (insertion M suffix)) = insert (Column.marking M n) suffix (transpose simplex) := by
  apply Diagram.ext
  · funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
  · intro i
    refine Fin.cases HEq.rfl (fun j => Fin.cases ?_ (fun p => ?_) j) i
    · apply heq_of_eq
      apply Subtype.ext
      apply Column.hom_ext
      intro r
      rfl
    · rfl

private theorem insert_word (row : Diagram M (shortSigns suffix) X Y) :
    Padding ((.backward, false) :: oneBackward [] (List.ofFn suffix)) (toWord row) (toWord (insert M suffix row)) := by
  obtain ⟨vertices, start, finish, edges⟩ := row
  subst X
  subst Y
  let tail := FixedShapes.arrayWord (fun i => vertices i.succ) suffix (fun i => edges i.succ)
  have signed : wordSigns tail = List.ofFn suffix := FixedShapes.arrayWord_signs _ _ _
  have padding : Padding (preserveAll (List.ofFn suffix)) tail tail := signed ▸ preserveAll_padding M tail
  change Padding ((.backward, false) :: (.backward, true) :: preserveAll (List.ofFn suffix))
    (.cons .backward (edges 0) tail) (.cons .backward (edges 0) (.cons .backward (Edge.identity M .backward (vertices 1)) tail))
  exact .keep .backward (edges 0) (.unit .backward padding)

/-- The zero-left Low insertion serializes as the literal protected identity
insertion, even with an arbitrary original signed suffix. -/
theorem insertion_reads {n : Nat} (simplex : Nerve.Simplex (shortCategory M suffix X Y) n) :
    Padding ((.backward, false) :: oneBackward [] (List.ofFn suffix)) (FixedShapes.nerveWord simplex)
      (FixedShapes.nerveWord (simplex.comp (insertion M suffix))) := by
  change Padding _ (toWord (transpose simplex)) (toWord (transpose (simplex.comp (insertion M suffix))))
  rw [insert_transpose]
  exact insert_word (Column.marking M n) suffix (transpose simplex)

private theorem short_signed : List.ofFn (shortSigns suffix) = .backward :: List.ofFn suffix := List.ofFn_succ

private theorem long_signed : List.ofFn (longSigns suffix) = .backward :: .backward :: List.ofFn suffix :=
  List.ofFn_succ.trans (congrArg (List.cons .backward) (short_signed suffix))

private noncomputable def inverseOfNumberedTail :
    Inverse (nativeRealization.functor.map (insertBackward M X Y [] (List.ofFn suffix))) :=
  realizedInsertionOfNumbered M X Y nativeRealization [] (List.ofFn suffix) (short_signed suffix) (long_signed suffix)
    (Simplicial.nerveMap (insertion M suffix)) (insertion_reads M suffix)
    (realizedInverse M suffix)

end ZeroInsertion

/-- The literal unit inserted immediately after the protected head is
inverted for every signed tail by the original zero-left compression. -/
noncomputable def realizedZeroInsertion {C : SortCategory.{u,u}} (M : Marking C) (X Y : C.Obj)
    (suffix : List Direction) : Inverse (nativeRealization.functor.map (insertBackward M X Y [] suffix)) := by
  have same : List.ofFn (fun j : Fin suffix.length => suffix[j]) = suffix := List.ofFn_getElem
  exact same ▸ ZeroInsertion.inverseOfNumberedTail M (X := X) (Y := Y) (fun j => suffix[j])

end SyntacticCwF.Hammock.DistinguishedColumn
