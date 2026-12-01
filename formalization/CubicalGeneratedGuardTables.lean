import CubicalGeneratedGuardComparison

namespace NatCubical.Glue.Sections.GeneratedGuard

open BoundSides (CubeSub Dimension)
open CCHMGeometry (Literal)

structure TableOutput (d : Nat) where
  tag : Nat
  terms : List (Dimension d)

namespace TableOutput

/-- Interpret each dimension after the actual cube substitution. -/
def evaluateTerms (terms : List (Dimension d)) (sub : CubeSub d e) : List ((Literal → Bool) → Bool) :=
  terms.map (fun term valuation => (term.subst sub).erase.eval valuation)

def evaluate (output : TableOutput d) (sub : CubeSub d e) : Nat × List ((Literal → Bool) → Bool) :=
  (output.tag, evaluateTerms output.terms sub)

private def tupleGuard : List (Dimension d) → List (Dimension d) → GeneratedGuard d
  | [], [] => .face .top
  | left :: moreLeft, right :: moreRight => .meet (.equal left right) (tupleGuard moreLeft moreRight)
  | _, _ => .face .bottom

private theorem tupleGuard_iff (first next : List (Dimension d)) (sub : CubeSub d e) :
    (tupleGuard first next).extent.holds sub ↔ evaluateTerms first sub = evaluateTerms next sub := by
  induction first generalizing next with
  | nil =>
    cases next with
    | nil => simp [tupleGuard, extent, Extent.formula_holds, Dimension.subst, Dimension.erase, CCHMGeometry.Formula.holds,
        CCHMGeometry.Formula.eval, evaluateTerms]
    | cons _ _ => simp [tupleGuard, extent, Extent.formula_holds, Dimension.subst, Dimension.erase, CCHMGeometry.Formula.holds,
        CCHMGeometry.Formula.eval, evaluateTerms]
  | cons left rest ih =>
    cases next with
    | nil => simp [tupleGuard, extent, Extent.formula_holds, Dimension.subst, Dimension.erase, CCHMGeometry.Formula.holds,
        CCHMGeometry.Formula.eval, evaluateTerms]
    | cons right remaining =>
      change ((∀ valuation, (left.subst sub).erase.eval valuation = (right.subst sub).erase.eval valuation) ∧
        (tupleGuard rest remaining).extent.holds sub) ↔
        (fun valuation => (left.subst sub).erase.eval valuation) :: evaluateTerms rest sub =
          (fun valuation => (right.subst sub).erase.eval valuation) :: evaluateTerms remaining sub
      rw [List.cons.injEq, ih]
      exact and_congr ⟨funext, fun equality valuation => congrFun equality valuation⟩ Iff.rfl

def equalityGuard (first next : TableOutput d) : GeneratedGuard d :=
  if first.tag = next.tag then tupleGuard first.terms next.terms else .face .bottom

theorem equalityGuard_iff (first next : TableOutput d) (sub : CubeSub d e) :
    (equalityGuard first next).extent.holds sub ↔ first.evaluate sub = next.evaluate sub := by
  by_cases same : first.tag = next.tag
  · unfold equalityGuard evaluate
    rw [ite_eq_left same, tupleGuard_iff]
    exact ⟨fun terms => Prod.ext same terms, congrArg Prod.snd⟩
  · unfold equalityGuard evaluate
    rw [ite_eq_right same]
    change (Extent.formula (.bottom : Dimension d)).holds sub ↔ _
    rw [Extent.formula_holds]
    exact ⟨fun impossible => (show False from Bool.noConfusion impossible).elim, fun equal =>
      (same (congrArg Prod.fst equal)).elim⟩

end TableOutput

structure TableRow (d : Nat) where
  guard : GeneratedGuard d
  output : TableOutput d

structure PriorityTable (d : Nat) where
  rows : List (TableRow d)
  fallback : TableOutput d

namespace PriorityTable

/-- Append the default as an always-active final row. -/
def entries (table : PriorityTable d) : List (TableRow d) :=
  table.rows ++ [⟨.face .top, table.fallback⟩]

private def runRows (sub : CubeSub d e) (fallback : TableOutput d) : List (TableRow d) → TableOutput d
  | [] => fallback
  | row :: rest => if row.guard.check sub then row.output else runRows sub fallback rest

def evaluate (table : PriorityTable d) (sub : CubeSub d e) : Nat × List ((Literal → Bool) → Bool) :=
  (runRows sub table.fallback table.entries).evaluate sub

structure AnnotatedRow (d : Nat) where
  earlier : GeneratedGuard d
  row : TableRow d

private def annotate (earlier : GeneratedGuard d) : List (TableRow d) → List (AnnotatedRow d)
  | [] => []
  | next :: rest => ⟨earlier, next⟩ :: annotate (.join earlier next.guard) rest

/-- Record the union of the guards which precede each row. -/
def annotated (table : PriorityTable d) : List (AnnotatedRow d) :=
  annotate (.face .bottom) table.entries

def AnnotatedRow.Selected (candidate : AnnotatedRow d) (sub : CubeSub d e) : Prop :=
  candidate.row.guard.extent.holds sub ∧ ¬candidate.earlier.extent.holds sub

private theorem earlier_to_selected (earlier : GeneratedGuard d) (rows : List (TableRow d))
    (sub : CubeSub d e) (candidate : AnnotatedRow d) (listed : candidate ∈ annotate earlier rows)
    (active : earlier.extent.holds sub) : candidate.earlier.extent.holds sub := by
  induction rows generalizing earlier with
  | nil => cases listed
  | cons head tail ih =>
    rcases List.mem_cons.mp listed with rfl | remaining
    · exact active
    · exact ih (.join earlier head.guard) remaining (Or.inl active)

private theorem selected_output (earlier : GeneratedGuard d) (rows : List (TableRow d))
    (sub : CubeSub d e) (fallback : TableOutput d) (candidate : AnnotatedRow d)
    (listed : candidate ∈ annotate earlier rows) (selected : candidate.Selected sub) :
    runRows sub fallback rows = candidate.row.output := by
  induction rows generalizing earlier with
  | nil => cases listed
  | cons head tail ih =>
    rcases List.mem_cons.mp listed with rfl | remaining
    · unfold runRows
      rw [(head.guard.check_iff sub).mpr selected.1]
      rfl
    · have inactive : head.guard.check sub = false := by
        cases tested : head.guard.check sub
        · rfl
        · exact (selected.2 (earlier_to_selected (.join earlier head.guard) tail sub candidate remaining
            (Or.inr ((head.guard.check_iff sub).mp tested)))).elim
      unfold runRows
      rw [inactive]
      exact ih (.join earlier head.guard) remaining

private theorem selected_exists (earlier : GeneratedGuard d) (rows : List (TableRow d)) (sub : CubeSub d e)
    (inactive : ¬earlier.extent.holds sub) (hasActive : ∃ row ∈ rows, row.guard.extent.holds sub) :
    ∃ candidate ∈ annotate earlier rows, candidate.Selected sub := by
  induction rows generalizing earlier with
  | nil => simp at hasActive
  | cons head tail ih =>
    cases tested : head.guard.check sub
    · obtain ⟨row, listed, active⟩ := hasActive
      rcases List.mem_cons.mp listed with matchesHead | remaining
      · subst row
        have result := (head.guard.check_iff sub).mpr active
        rw [tested] at result
        exact (show False from Bool.noConfusion result).elim
      · have earlierInactive : ¬(.join earlier head.guard : GeneratedGuard d).extent.holds sub := by
          intro bad
          rcases bad with bad | bad
          · exact inactive bad
          · have headTrue := (head.guard.check_iff sub).mpr bad
            rw [tested] at headTrue
            exact Bool.noConfusion headTrue
        obtain ⟨candidate, appears, selected⟩ := ih (.join earlier head.guard) earlierInactive ⟨row, remaining, active⟩
        exact ⟨candidate, List.mem_cons_of_mem _ appears, selected⟩
    · exact ⟨⟨earlier, head⟩, List.mem_cons_self, (head.guard.check_iff sub).mp tested, inactive⟩

theorem hasSelected (table : PriorityTable d) (sub : CubeSub d e) :
    ∃ candidate ∈ table.annotated, candidate.Selected sub :=
  selected_exists (.face .bottom) table.entries sub (fun impossible => Bool.noConfusion impossible)
    ⟨⟨.face .top, table.fallback⟩, List.mem_append_right _ (by simp), rfl⟩

theorem evaluate_of_selected (table : PriorityTable d) (sub : CubeSub d e) (candidate : AnnotatedRow d)
    (listed : candidate ∈ table.annotated) (selected : candidate.Selected sub) :
    table.evaluate sub = candidate.row.output.evaluate sub :=
  congrArg (fun output => output.evaluate sub) (selected_output (.face .bottom) table.entries sub table.fallback candidate listed selected)

def pairAntecedent (first next : AnnotatedRow d) : GeneratedGuard d :=
  .meet first.row.guard next.row.guard

def pairConsequent (first next : AnnotatedRow d) : GeneratedGuard d :=
  .join (.join first.earlier next.earlier) (first.row.output.equalityGuard next.row.output)

/-- The conjunction of two row guards lies in the union of either
earlier guard and the output equality exactly when those outputs agree
where both rows are selected. -/
theorem selected_pair_iff (first next : AnnotatedRow d) :
    includedIn (pairAntecedent first next) (pairConsequent first next) ↔
      ∀ {e} (sub : CubeSub d e), first.Selected sub → next.Selected sub →
        first.row.output.evaluate sub = next.row.output.evaluate sub := by
  classical
  constructor
  · intro included e sub left right
    have result := included sub ⟨left.1, right.1⟩
    rcases result with (earlier | earlier) | equal
    · exact (left.2 earlier).elim
    · exact (right.2 earlier).elim
    · exact (first.row.output.equalityGuard_iff next.row.output sub).mp equal
  · intro agrees e sub both
    by_cases leftEarlier : first.earlier.extent.holds sub
    · exact Or.inl (Or.inl leftEarlier)
    by_cases rightEarlier : next.earlier.extent.holds sub
    · exact Or.inl (Or.inr rightEarlier)
    exact Or.inr ((first.row.output.equalityGuard_iff next.row.output sub).mpr
      (agrees sub ⟨both.1, leftEarlier⟩ ⟨both.2, rightEarlier⟩))

def checkEquality (first next : PriorityTable d) : Bool :=
  first.annotated.all (fun left => next.annotated.all (fun right =>
    checkInclusion (pairAntecedent left right) (pairConsequent left right)))

/-- Executable priority-table comparison decides pointwise equality of
    the tagged tuple of substituted dimension evaluations. -/
theorem checkEquality_iff (first next : PriorityTable d) :
    first.checkEquality next = true ↔ ∀ {e} (sub : CubeSub d e), first.evaluate sub = next.evaluate sub := by
  simp only [checkEquality, List.all_eq_true, checkInclusion_iff, selected_pair_iff]
  constructor
  · intro every e sub
    obtain ⟨left, inLeft, leftSelected⟩ := first.hasSelected sub
    obtain ⟨right, inRight, rightSelected⟩ := next.hasSelected sub
    exact (first.evaluate_of_selected sub left inLeft leftSelected).trans
      ((every left inLeft right inRight sub leftSelected rightSelected).trans
        (next.evaluate_of_selected sub right inRight rightSelected).symm)
  · intro equal left inLeft right inRight e sub leftSelected rightSelected
    exact (first.evaluate_of_selected sub left inLeft leftSelected).symm.trans
      ((equal sub).trans (next.evaluate_of_selected sub right inRight rightSelected))

end PriorityTable

end NatCubical.Glue.Sections.GeneratedGuard
