import SyntacticCwFHammockFinalForward

namespace SyntacticCwF.Hammock.BackwardForwardWords

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C)

structure Roof (X Y : C.Obj) where
  apex : C.Obj
  back : Edge M .backward X apex
  forward : Edge M .forward apex Y

variable {X Y : C.Obj}

def word (q : Roof M X Y) : Word M X Y :=
  .cons .backward q.back (.cons .forward q.forward (.nil Y))

/-- Normalize a single backward head while retaining its represented
    tip, even if the head is deleted as an identity. -/
def backwardPrefix {Z : C.Obj} (back : Edge M .backward X Z) : Word.FinalForward.Prefix M X := by
  let head : Word M X Z := .cons .backward back (.nil Z)
  refine ⟨Z, ⟨Word.reduce head, ?_⟩⟩
  by_cases unit : back.IsUnit
  · obtain ⟨same, reads⟩ := unit
    subst Z
    have equals := eq_of_heq reads
    subst back
    have reduction : Word.reduce head = ⟨.nil X, Word.nil_reduced X⟩ :=
      (Word.reduce_eq_of_steps (.single (.drop .backward (.nil X)))).trans
        (Word.reduce_reduced ⟨.nil X, Word.nil_reduced X⟩)
    rw [reduction]
    intro impossible
    cases impossible
  · have normal : head.IsReduced :=
      (Word.cons_reduced back (.nil Z)).mpr ⟨unit, True.intro, Word.nil_reduced Z⟩
    rw [Word.reduce_reduced ⟨head, normal⟩]
    intro impossible
    change some Direction.backward = some Direction.forward at impossible
    exact Direction.noConfusion (Option.some.inj impossible)

theorem backwardPrefix_assemble (q : Roof M X Y) :
    Word.FinalForward.assemble ⟨backwardPrefix M q.back, q.forward⟩ = Word.reduce (word M q) :=
  Word.reduce_append_left (.cons .backward q.back (.nil _)) (.cons .forward q.forward (.nil _))

/-- The normalized backward identity is precisely the empty prefix. -/
theorem backwardPrefix_identity (X : C.Obj) :
    backwardPrefix M (Edge.identity M .backward X) =
      (⟨X, ⟨⟨.nil X, Word.nil_reduced X⟩, nofun⟩⟩ : Word.FinalForward.Prefix M X) :=
  Sigma.ext rfl (heq_of_eq (Subtype.ext
    ((Word.reduce_eq_of_steps (.single (.drop .backward (.nil X)))).trans
      (Word.reduce_reduced ⟨.nil X, Word.nil_reduced X⟩))))

/-- An already reduced single backward head is unchanged. -/
theorem backwardPrefix_reduced (back : Edge M .backward X Y)
    (normal : (Word.cons .backward back (.nil Y)).IsReduced) :
    backwardPrefix M back =
      (⟨Y, ⟨⟨.cons .backward back (.nil Y), normal⟩, fun h => Direction.noConfusion (Option.some.inj h)⟩⟩ :
        Word.FinalForward.Prefix M X) :=
  Sigma.ext rfl (heq_of_eq (Subtype.ext (Word.reduce_reduced ⟨_, normal⟩)))

/-- Every reduced prefix of length at most one is named by a single
    backward head, allowing the literal identity head for the empty case. -/
theorem backwardName (w : Word M X Y) (normal : w.IsReduced)
    (last : Word.FinalForward.lastSign w ≠ some .forward) (short : w.length ≤ 1) :
    ∃ back : Edge M .backward X Y,
      backwardPrefix M back = (⟨Y, ⟨⟨w, normal⟩, last⟩⟩ : Word.FinalForward.Prefix M X) := by
  cases w with
  | nil X => exact ⟨Edge.identity M .backward X, backwardPrefix_identity M X⟩
  | cons dir edge tail =>
    cases tail with
    | nil =>
      cases dir with
      | forward => exact (last rfl).elim
      | backward => exact ⟨edge, backwardPrefix_reduced M edge normal⟩
    | cons next arrow rest =>
      change rest.length + 1 + 1 ≤ 1 at short
      omega

/-- Restore optional identity slots of a reduced backward-forward
    word. All other shapes lie outside this chart. -/
def pad : {X Y : C.Obj} → Word M X Y → Option (Roof M X Y)
  | _, _, .nil X => some ⟨X, Edge.identity M .backward X, Edge.identity M .forward X⟩
  | X, _, .cons .forward f (.nil _) => some ⟨X, Edge.identity M .backward X, f⟩
  | _, Y, .cons .backward w (.nil _) => some ⟨Y, w, Edge.identity M .forward Y⟩
  | _, _, .cons .backward w (.cons .forward f (.nil _)) => some ⟨_, w, f⟩
  | _, _, _ => none

/-- Normalization of an alternating backward-forward word loses only
    its optional identity slots. Padding recovers both original legs
    and the original intermediate column exactly. -/
theorem pad_reduced (q : Roof M X Y) : pad M (Word.reduce (word M q)).val = some q := by
  obtain ⟨Z, back, forward⟩ := q
  by_cases left : back.IsUnit
  · obtain ⟨same, heq⟩ := left
    subst Z
    have unit := eq_of_heq heq
    subst back
    have deletes : Word.reduce (word M ⟨X, Edge.identity M .backward X, forward⟩) =
        Word.reduce (.cons .forward forward (.nil Y)) :=
      Word.reduce_eq_of_steps (.single (.drop .backward _))
    rw [deletes]
    by_cases right : forward.IsUnit
    · obtain ⟨side, reads⟩ := right
      subst Y
      have isUnit := eq_of_heq reads
      subst forward
      rw [Word.reduce_eq_of_steps (.single (.drop .forward (.nil X))), Word.reduce_reduced ⟨_, Word.nil_reduced X⟩]
      rfl
    · rw [Word.reduce_reduced ⟨_, (Word.cons_reduced forward (.nil Y)).mpr ⟨right, True.intro, Word.nil_reduced Y⟩⟩]
      rfl
  · by_cases right : forward.IsUnit
    · obtain ⟨side, reads⟩ := right
      subst Y
      have unit := eq_of_heq reads
      subst forward
      have deletes : Word.reduce (word M ⟨Z, back, Edge.identity M .forward Z⟩) =
          Word.reduce (.cons .backward back (.nil Z)) :=
        Word.reduce_eq_of_steps (.single (.inside back (.drop .forward (.nil Z))))
      rw [deletes, Word.reduce_reduced ⟨_, (Word.cons_reduced back (.nil Z)).mpr ⟨left, True.intro, Word.nil_reduced Z⟩⟩]
      rfl
    · have normal : (word M ⟨Z, back, forward⟩).IsReduced :=
        (Word.cons_reduced back (.cons .forward forward (.nil Y))).mpr
          ⟨left, fun h => Direction.noConfusion h,
            (Word.cons_reduced forward (.nil Y)).mpr ⟨right, True.intro, Word.nil_reduced Y⟩⟩
      rw [Word.reduce_reduced ⟨_, normal⟩]
      rfl

theorem reduce_injective : Function.Injective (fun q : Roof M X Y => Word.reduce (word M q)) := by
  intro a b same
  exact Option.some.inj ((pad_reduced M a).symm.trans
    ((congrArg (fun q : Word.Reduced (M := M) X Y => pad M q.val) same).trans (pad_reduced M b)))

end
end SyntacticCwF.Hammock.BackwardForwardWords
