import NatCubicalRecursiveCaps

namespace NatCubical.RecursiveCaps

open CCHMGeometry Sides

def reindexExpr (sub : MixedSubstitution source target) : Expr source → Expr target
  | .core term => .core (substitute sub term)
  | .succ t => .succ (reindexExpr sub t)
  | .pred t => .pred (reindexExpr sub t)
  | .box cap side => .box (reindexExpr sub cap) (Sides.reindex sub side)

/-- The new chart makes each assignment required by the old chart true
    after the dimension part of the substitution. -/
def Forces (sub : MixedSubstitution source target) (new old : Clause) : Prop :=
  ∀ literal ∈ old, (dimensionImage sub.dimension literal).holds new = true

theorem forces_iff (sub : MixedSubstitution source target) (new old : Clause) :
    Forces sub new old ↔
      ((clauseFormula old).subst (dimensionImage sub.dimension)).holds new = true := by
  unfold Forces Formula.holds
  rw [eval_subst, eval_clauseFormula]

private theorem core_reindex {a b : Term source} {old : Clause}
    (equal : Conversion (onChart old a) (onChart old b))
    (sub : MixedSubstitution source target) {new : Clause} (valid : Consistent new)
    (forced : Forces sub new old) :
    Conversion (onChart new (substitute sub a)) (onChart new (substitute sub b)) := by
  have atOld : LocalConversion (clauseFormula old) a b := by
    intro p member _
    rw [clauseFormula_clauses, List.mem_singleton] at member
    subst p
    exact equal
  have atImage := local_substitute sub (newMask := (clauseFormula old).subst (dimensionImage sub.dimension))
    ((faceImplies_iff _ _).mpr (fun _ _ h => h)) atOld
  exact local_at_profile atImage valid ((forces_iff _ _ _).mp forced)

theorem Charts.reindex {side : Side source} (compatible : Charts side)
    (sub : MixedSubstitution source target) : Charts (Sides.reindex sub side) :=
  ⟨reindex_consistent sub side, reindex_overlaps sub compatible.overlap⟩

private theorem lifted_branch_at (sub : MixedSubstitution source target)
    {side : Side source} {branch : Branch source} (member : branch ∈ side)
    {profile : Clause} (valid : Consistent profile) (active : Forces sub profile branch.profile) :
    ∃ fresh ∈ Sides.reindex sub side, Covers profile fresh.profile ∧
      fresh.line = substitute (liftThrough sub) branch.line := by
  have live : (branch.imageMask sub).holds profile = true := (forces_iff _ _ _).mp active
  obtain ⟨clause, inside, included⟩ := (holds_iff_clause _ _).mp live
  have consistent : Consistent clause :=
    fun l here opposite => valid l (included l here) (included _ opposite)
  let fresh : Branch target := ⟨clause, substitute (liftThrough sub) branch.line⟩
  refine ⟨fresh, List.mem_flatMap.mpr ⟨branch, member, ?_⟩, included, rfl⟩
  exact List.mem_map.mpr
    ⟨clause, List.mem_filter.mpr ⟨inside, (consistentB_iff _).mpr consistent⟩, rfl⟩

private theorem reindex_zero_side (sub : MixedSubstitution source target) {side : Side source}
    (zero : Dispatch.ZeroSide side) : Dispatch.ZeroSide (Sides.reindex sub side) := by
  intro branch membership
  obtain ⟨old, inSide, _, _, _, rfl⟩ := reindex_entry membership
  rw [zero old inSide]
  rfl

/-- Exact source equations survive mixed substitution on any consistent
    target chart which forces their source chart. The proof validates the
    reindexed lower edge of each box using the recursively reindexed cap. -/
theorem Eqn.reindex {left right : Expr source} {old : Clause}
    (equal : Eqn old left right) (sub : MixedSubstitution source target)
    (new : Clause) (valid : Consistent new) (forced : Forces sub new old) :
    Eqn new (reindexExpr sub left) (reindexExpr sub right) := by
  refine Eqn.rec
    (motive_1 := fun t _ => ∀ sub : MixedSubstitution source target, Typed (reindexExpr sub t))
    (motive_2 := fun old a b _ => ∀ (sub : MixedSubstitution source target) (new : Clause),
      Consistent new → Forces sub new old → Eqn new (reindexExpr sub a) (reindexExpr sub b))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ equal sub new valid forced
  · intro term sub
    exact .core _
  · intro _ _ induction sub
    exact .succ (induction sub)
  · intro _ _ induction sub
    exact .pred (induction sub)
  · intro cap side _ compatible lower capIH lowerIH sub
    refine .box (capIH sub) (compatible.reindex sub) ?_
    intro b membership
    obtain ⟨origin, inOrigin, p, inImage, consistent, rfl⟩ := reindex_entry membership
    have active : (origin.imageMask sub).holds p = true :=
      (holds_iff_clause _ _).mpr ⟨p, inImage, fun _ h => h⟩
    have edge := lowerIH origin inOrigin sub p consistent ((forces_iff _ _ _).mpr active)
    change Eqn p (reindexExpr sub cap) (.core (substitute sub (closeAt false origin.line))) at edge
    rw [← closeAt_lift] at edge
    exact edge
  · intro _ _ _ typedIH sub _ _ _
    exact .refl (typedIH sub)
  · intro _ _ _ _ ih sub p hp f
    exact .symm (ih sub p hp f)
  · intro _ _ _ _ _ _ leftIH rightIH sub p hp f
    exact .trans (leftIH sub p hp f) (rightIH sub p hp f)
  · intro _ _ _ _ inclusion _ ih sub p hp f
    exact ih sub p hp (fun l member => f l (inclusion l member))
  · intro _ _ _ eq sub p hp f
    exact .core (core_reindex eq sub hp f)
  · intro _ _ _ _ ih sub p hp f
    exact .succ (ih sub p hp f)
  · intro _ _ _ _ ih sub p hp f
    exact .pred (ih sub p hp f)
  · intro _ term sub _ _ _
    exact .coreSucc (substitute sub term)
  · intro _ _ _ _ _
    exact .predZero
  · intro _ _ _ typedIH sub _ _ _
    exact .predSucc (typedIH sub)
  · intro _ _ _ _ _ _ _ _ sides leftIH rightIH eqIH sub p hp f
    exact .boxCongr (leftIH sub) (rightIH sub) (eqIH sub p hp f) (sides.reindex sub)
  · intro _ cap side branch _ member covers typedIH sub p hp f
    obtain ⟨fresh, included, live, line⟩ := lifted_branch_at sub member hp
      (fun l member => f l (covers l member))
    have step := Eqn.full (typedIH sub) included live
    rw [line, closeAt_lift] at step
    exact step
  · intro _ side _ zero typedIH sub _ _ _
    exact .zero (typedIH sub) (reindex_zero_side sub zero)
  · intro cap side _ _ _ inputIH previousIH sub _ _ _
    have ready := inputIH sub
    change Typed (.box (.succ (reindexExpr sub cap)) (Sides.reindex sub (mapLines Term.succ side))) at ready
    rw [reindex_map_succ] at ready
    change Eqn _ (.box (.succ (reindexExpr sub cap)) (Sides.reindex sub (mapLines Term.succ side)))
      (.succ (.box (reindexExpr sub cap) (Sides.reindex sub side)))
    rw [reindex_map_succ]
    exact .successor ready (previousIH sub)
  · intro _ _ _ _ _ _ _ _ sides leftIH rightIH eqIH sub p hp f
    exact .coverCongr (leftIH sub) (rightIH sub) (eqIH sub p hp f) (sides.reindex sub)
  · intro _ term sub _ _ _
    exact .coreEmptyBox (substitute sub term)

theorem Typed.reindex {term : Expr source} (typed : Typed term)
    (sub : MixedSubstitution source target) : Typed (reindexExpr sub term) := by
  have empty : Consistent [] := by simp [Consistent]
  have vacuous : Forces sub [] [] := fun _ h => (List.not_mem_nil h).elim
  exact ((Eqn.refl (profile := []) typed).reindex sub [] empty vacuous).typed.left

theorem evaluate_reindex (sub : MixedSubstitution source target) {term : Expr source}
    (typed : Typed term) (profile : Clause) (consistent : Consistent profile) :
    Eqn profile (reindexExpr sub (evaluate term)) (evaluate (reindexExpr sub term)) := by
  have vacuous : Forces sub profile [] := fun _ h => (List.not_mem_nil h).elim
  exact ((evaluate_sound typed []).reindex sub profile consistent vacuous).symm.trans
    (evaluate_sound (typed.reindex sub) profile)

theorem reindex_identity {term : Expr variables} (typed : Typed term) :
    reindexExpr (MixedSubstitution.identity variables) term = term := by
  induction term with
  | core term => simp only [reindexExpr, substitute_identity]
  | succ term ih => simp only [reindexExpr, ih typed.unSucc]
  | pred term ih =>
    cases typed with
    | pred typed => simp only [reindexExpr, ih typed]
  | box cap side ih =>
    simp only [reindexExpr, ih typed.cap, Sides.reindex_identity side typed.charts.consistent]

/-- Successive chart subdivisions are compared by their covers and whole
    open line values at each nested box. -/
theorem reindex_composition (first : MixedSubstitution source middle)
    (second : MixedSubstitution middle target) {term : Expr source} (typed : Typed term)
    (profile : Clause) :
    Eqn profile (reindexExpr second (reindexExpr first term))
      (reindexExpr (first.thenDo second) term) := by
  induction term with
  | core term =>
    change Eqn profile (.core (substitute second (substitute first term)))
      (.core (substitute (first.thenDo second) term))
    rw [substitute_composition]
    exact .refl (.core _)
  | succ term ih => exact .succ (ih typed.unSucc)
  | pred term ih =>
    cases typed with
    | pred typed => exact .pred (ih typed)
  | box cap side ih =>
    exact .coverCongr ((typed.reindex first).reindex second)
      (typed.reindex (first.thenDo second)) (ih typed.cap)
      (reindex_comp_cover_of_overlaps typed.charts.overlap first second)

def hereditary (sub : MixedSubstitution source target) (term : Expr source) : Expr target :=
  evaluate (reindexExpr sub term)

theorem hereditary_identity {term : Expr variables} (typed : Typed term) (profile : Clause) :
    Eqn profile (hereditary (MixedSubstitution.identity variables) term) term := by
  rw [hereditary, reindex_identity typed]
  exact (evaluate_sound typed profile).symm

theorem hereditary_composition (first : MixedSubstitution source middle)
    (second : MixedSubstitution middle target) {term : Expr source} (typed : Typed term)
    (profile : Clause) (valid : Consistent profile) :
    Eqn profile (hereditary second (hereditary first term)) (hereditary (first.thenDo second) term) := by
  have start := evaluate_sound (typed.reindex first) []
  have vacuous : Forces second profile [] := fun _ member => (List.not_mem_nil member).elim
  exact (evaluate_sound (start.typed.right.reindex second) profile).symm.trans
    ((start.reindex second profile valid vacuous).symm.trans
      ((reindex_composition first second typed profile).trans
        (evaluate_sound (typed.reindex (first.thenDo second)) profile)))

end NatCubical.RecursiveCaps
