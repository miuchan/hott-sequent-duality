import CubicalNestedSystemsReindex

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems

open BoundSides (CubeSub Dimension Profile profileDimension)

variable {family : Family}

mutual

/-- Substitute through the closed nested source, lifting through a
bound composition coordinate and preserving every written branch. -/
def Expr.reindex : {family : Family} → {d e : Nat} → Expr family d → CubeSub d e → Expr family e
  | _, _, _, .ordinary term, sub => .ordinary (term.reindex sub)
  | _, _, _, .unary rule child, sub => .unary rule (child.reindex sub)
  | _, _, _, .binary rule left right, sub => .binary rule (left.reindex sub) (right.reindex sub)
  | family, _, _, .compose base cap sides, sub =>
    .compose (family.context.rename base sub.lift) (cap.reindex sub) (sides.reindex sub)
  | family, _, _, .system base branches, sub =>
    .system (family.context.rename base sub) (branches.reindex sub)

def Lines.reindex : {family : Family} → {d e : Nat} → Lines family d → CubeSub d e → Lines family e
  | _, _, _, .nil, _ => .nil
  | _, _, _, .cons guard line tail, sub =>
    .cons (guard.subst sub) (line.reindex sub.lift) (tail.reindex sub)

def Points.reindex : {family : Family} → {d e : Nat} → Points family d → CubeSub d e → Points family e
  | _, _, _, .nil, _ => .nil
  | _, _, _, .cons guard body tail, sub =>
    .cons (guard.subst sub) (body.reindex sub) (tail.reindex sub)

end


private theorem rename_composite (language : AnnotatedJudgementCheck.Language) (code : language.Code d)
    (first : CubeSub d e) (next : CubeSub e f) :
    language.denote (language.rename (language.rename code first) next) =
      language.denote (language.rename code (first.thenDo next)) := by
  simp only [language.rename_denote, language.family.compose]

mutual

/-- Written signed substitution before elaboration is equivalent to
accumulating the same substitution in the elaborator. This applies to
rejected syntax and preserves the accepted program's semantic shape. -/
theorem Expr.elaborate_after_reindex : {family : Family} → {d e f : Nat} → (expression : Expr family d) →
    (first : CubeSub d e) → (next : CubeSub e f) →
    Option.Rel CheckedTerm.Shape ((expression.reindex first).elaborate next)
      (expression.elaborate (first.thenDo next))
  | _, _, _, _, .ordinary term, first, next =>
    certify_related (RecursiveMasks.lower_after_reindex term first next)
  | _, _, _, _, .unary rule child, first, next =>
    related_bind (child.elaborate_after_reindex first next) _ _
      (fun inside => certify_related (.unary rule inside))
  | _, _, _, _, .binary rule left right, first, next =>
    related_bind (left.elaborate_after_reindex first next) _ _
      (fun lhs => related_bind (right.elaborate_after_reindex first next) _ _
        (fun rhs => certify_related (.binary rule lhs rhs)))
  | family, _, _, _, .compose base cap sides, first, next => by
    have baseEq : family.context.denote (family.context.rename (family.context.rename base first.lift) next.lift) =
        family.context.denote (family.context.rename base (first.thenDo next).lift) := by
      rw [← CubeSub.lift_compose]
      exact rename_composite family.context base first.lift next.lift
    exact related_bind (cap.elaborate_after_reindex first next) _ _
      (fun value => related_bind (sides.elaborate_after_reindex first next) _ _
        (fun wall => certify_related (.compose baseEq value wall)))
  | family, _, _, _, .system base branches, first, next =>
    related_bind (branches.elaborate_after_reindex first next) _ _
      (fun rows => finish_related (rename_composite family.context base first next) rows)

theorem Lines.elaborate_after_reindex : {family : Family} → {d e f : Nat} → (sides : Lines family d) →
    (first : CubeSub d e) → (next : CubeSub e f) →
    Option.Rel Rows.SemanticShape ((sides.reindex first).elaborate next)
      (sides.elaborate (first.thenDo next))
  | _, _, _, _, .nil, _, _ => .some .nil
  | _, _, _, _, .cons guard child tail, first, next => by
    have heads : Option.Rel (Aligned (fun a b => a.1 = b.1 ∧ a.2.Shape b.2))
        (atCharts ((guard.subst first).subst next)
          (fun chart => (child.reindex first.lift).elaborate (next.thenDo (GeneratedGuard.clampClause chart)).lift))
        (atCharts (guard.subst (first.thenDo next))
          (fun chart => child.elaborate ((first.thenDo next).thenDo (GeneratedGuard.clampClause chart)).lift)) := by
      rw [Dimension.subst_compose]
      apply related_table
      intro chart _
      have compared := child.elaborate_after_reindex first.lift (next.thenDo (GeneratedGuard.clampClause chart)).lift
      rw [CubeSub.lift_compose, ← cube_compose] at compared
      exact compared
    exact related_bind heads _ _ (fun head => related_bind (tail.elaborate_after_reindex first next) _ _
      (fun rest => .some (foldLines head rest)))

theorem Points.elaborate_after_reindex : {family : Family} → {d e f : Nat} → (points : Points family d) →
    (first : CubeSub d e) → (next : CubeSub e f) →
    Option.Rel (Aligned PointRow.Shape) ((points.reindex first).elaborate next)
      (points.elaborate (first.thenDo next))
  | _, _, _, _, .nil, _, _ => .some .nil
  | _, _, _, _, .cons guard child tail, first, next => by
    have heads : Option.Rel (Aligned ChartShape)
        (atCharts ((guard.subst first).subst next)
          (fun chart => (child.reindex first).elaborate (next.thenDo (GeneratedGuard.clampClause chart))))
        (atCharts (guard.subst (first.thenDo next))
          (fun chart => child.elaborate ((first.thenDo next).thenDo (GeneratedGuard.clampClause chart)))) := by
      rw [Dimension.subst_compose]
      apply related_table
      intro chart _
      rw [cube_compose]
      exact child.elaborate_after_reindex first (next.thenDo (GeneratedGuard.clampClause chart))
    exact related_bind heads _ _ (fun head => related_bind (tail.elaborate_after_reindex first next) _ _
      (fun rest => .some ((head.maps pointOfChart pointOfChart
        (fun related => ⟨congrArg profileDimension related.1, related.2⟩)).append rest)))

end

theorem Expr.inferAt_after_reindex (expression : Expr family d) (first : CubeSub d e) (next : CubeSub e f) :
    ((expression.reindex first).inferAt next).map family.codes.denote =
      (expression.inferAt (first.thenDo next)).map family.codes.denote := by
  unfold Expr.inferAt
  rw [Option.map_map, Option.map_map]
  apply option_rel_eq
  exact related_map (expression.elaborate_after_reindex first next)
    (fun found => family.codes.denote found.code) (fun found => family.codes.denote found.code)
    (fun related => related.member_eq)

namespace SubstitutionExample

open ComposedKanInference.Example (discreteFamily)

private abbrev numerals := discreteFamily Nat

-- The newest name is the bound composition direction. The system
-- on the side depends on the older, externally substituted name.
private def source (label : Nat) : Expr numerals 1 :=
  .compose () (.ordinary (.given 7))
    (.cons (.literal 0 true)
      (.system () (.cons (.literal 1 true) (.ordinary (.given label)) .nil)) .nil)

private def reversal : CubeSub 1 1 := fun index => .literal index false
private def lowerEndpoint : CubeSub 1 0 := fun _ => .bottom
private def upperEndpoint : CubeSub 1 0 := fun _ => .top

#guard ((source 7).reindex reversal).inferAt lowerEndpoint == some 7
#guard (source 7).inferAt (reversal.thenDo lowerEndpoint) == some 7
#guard (((source 8).reindex reversal).inferAt lowerEndpoint).isNone
#guard ((source 8).reindex reversal).inferAt upperEndpoint == some 7

theorem active_boundary_agrees :
    (((source 7).reindex reversal).inferAt lowerEndpoint).map numerals.codes.denote =
      ((source 7).inferAt (reversal.thenDo lowerEndpoint)).map numerals.codes.denote :=
  (source 7).inferAt_after_reindex reversal lowerEndpoint

end SubstitutionExample
end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems
