import SyntacticCwFHammockBackwardForwardWords

namespace SyntacticCwF.Hammock.ForwardPrefixedRoofs

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open BackwardForwardWords (Roof)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C)

/-- A fixed forward arrow followed by the two actual roof legs. -/
structure Shape (X Y : C.Obj) where
  cut : C.Obj
  initial : C.Hom X cut
  roof : Roof M cut Y

variable {X Y : C.Obj}

def word (shape : Shape M X Y) : Word M X Y :=
  .cons .forward shape.initial (BackwardForwardWords.word M shape.roof)

/-- Read the full three legs when an initial forward leg and a
    backward leg survive. Restore the optional final identity. -/
def read : {X Y : C.Obj} → Word M X Y → Option (Shape M X Y)
  | _, Y, .cons .forward f (.cons .backward b (.nil _)) =>
    some ⟨_, f, ⟨Y, b, C.id Y⟩⟩
  | _, _, .cons .forward f (.cons .backward b (.cons .forward g (.nil _))) =>
    some ⟨_, f, ⟨_, b, g⟩⟩
  | _, _, _ => none

/-- A marked roof with a surviving initial forward column has
    exact three-leg readback. Only its last arrow can disappear. -/
theorem read_reduce (shape : Shape M X Y)
    (front : ¬ (Edge.IsUnit (M := M) (d := .forward) shape.initial)) (back : ¬ shape.roof.back.IsUnit) :
    read M (Word.reduce (word M shape)).val = some shape := by
  obtain ⟨A, f, Z, b, g⟩ := shape
  by_cases unit : Edge.IsUnit (M := M) (d := .forward) g
  · obtain ⟨same, reads⟩ := unit
    subst Y
    have equals := eq_of_heq reads
    subst g
    let compressed : Word M X Z := .cons .forward f (.cons .backward b (.nil Z))
    have normal : compressed.IsReduced :=
      (Word.cons_reduced (d := .forward) f (.cons .backward b (.nil Z))).mpr ⟨front, fun no => Direction.noConfusion no,
        (Word.cons_reduced (d := .backward) b (.nil Z)).mpr ⟨back, True.intro, Word.nil_reduced _⟩⟩
    have drops : Word.reduce (word M ⟨A, f, ⟨Z, b, C.id Z⟩⟩) = ⟨compressed, normal⟩ :=
      (Word.reduce_eq_of_steps (.single (.inside (M := M) (direction := .forward) f
        (.inside (direction := .backward) b (.drop .forward (.nil Z)))))).trans
        (Word.reduce_reduced ⟨compressed, normal⟩)
    exact congrArg (fun r : Word.Reduced (M := M) X Z => read M r.val) drops
  · have normal : (word M ⟨A, f, ⟨Z, b, g⟩⟩).IsReduced :=
      (Word.cons_reduced (d := .forward) f (.cons .backward b (.cons .forward g (.nil Y)))).mpr
        ⟨front, fun no => Direction.noConfusion no,
          (Word.cons_reduced (d := .backward) b (.cons .forward g (.nil Y))).mpr
            ⟨back, fun no => Direction.noConfusion no,
              (Word.cons_reduced (d := .forward) g (.nil Y)).mpr ⟨unit, True.intro, Word.nil_reduced Y⟩⟩⟩
    rw [Word.reduce_reduced ⟨_, normal⟩]
    rfl

private theorem no_read_of_pad {w : Word M X Y} (p : (BackwardForwardWords.pad M w).isSome) :
    read M w = none := by
  cases w with
  | nil => rfl
  | cons d first tail =>
    cases d with
    | backward => rfl
    | forward =>
      cases tail with
      | nil => rfl
      | cons d next rest => simp [BackwardForwardWords.pad] at p

/-- A short roof never has a surviving initial forward column before
    its backward leg. -/
theorem read_short (q : Roof M X Y) :
    read M (Word.reduce (BackwardForwardWords.word M q)).val = none :=
  no_read_of_pad M (by rw [BackwardForwardWords.pad_reduced]; rfl)

/-- A deleted backward identity leaves exactly the original
    composite of the two forward arrows. -/
theorem reduce_unit_back (shape : Shape M X Y) (unit : shape.roof.back.IsUnit) :
    ∃ arrow : C.Hom X Y, Word.reduce (word M shape) =
      Word.reduce (.cons .forward arrow (.nil Y)) := by
  obtain ⟨A, f, Z, b, g⟩ := shape
  obtain ⟨equal, same⟩ := unit
  change A = Z at equal
  subst Z
  have reads := eq_of_heq same
  change b = Edge.identity M .backward A at reads
  subst b
  exact ⟨C.thenDo f g, Word.reduce_eq_of_steps
    (.more (.inside (M := M) (direction := .forward) f (.drop .backward (.cons .forward g (.nil Y))))
      (.single (.fuse (direction := .forward) f g (.nil Y))))⟩

end
end SyntacticCwF.Hammock.ForwardPrefixedRoofs
