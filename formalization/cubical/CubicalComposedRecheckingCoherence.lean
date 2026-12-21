import CubicalComposedContextReduction

namespace NatCubical.Glue.Sections.ComposedKanInference

open AnnotatedJudgementCheck (RawBox)
open BoundSides (CubeSub Dimension)
open RecursiveKanJudgements (Codes rowExtentObservations)

variable {family : Family}

def Rows.ExtentReplacement (before after : Rows family d) : Prop :=
  ∀ {fields}, before.infer = some fields →
    ∃ updated, after.infer = some updated ∧
      rowExtentObservations family.codes updated.rows = rowExtentObservations family.codes fields.rows

private theorem Term.Replacement.of_interpretations {before after : Term family d}
    (same : before.inferCode.map family.codes.denote = after.inferCode.map family.codes.denote) :
    before.Replacement after := by
  intro field checked
  rw [Term.inferCode_exact before, Term.inferCode_exact after, checked, Option.map_some, Option.map_map] at same
  obtain ⟨updated, inferred, equal⟩ := Option.map_eq_some_iff.mp same.symm
  exact ⟨updated, inferred, equal⟩

theorem Term.Replacement.compose_extents {base nextBase : family.context.Code (d+1)}
    {cap nextCap : Term family d} {rows nextRows : Rows family d}
    (baseEq : family.context.denote nextBase = family.context.denote base)
    (capStep : cap.Replacement nextCap) (rowStep : rows.ExtentReplacement nextRows) :
    (Term.compose base cap rows).Replacement (.compose nextBase nextCap nextRows) := by
  intro field found
  cases capReady : cap.infer with
  | none => simp [Term.infer, capReady] at found
  | some c =>
    cases rowsReady : rows.infer with
    | none => simp [Term.infer, capReady, rowsReady] at found
    | some r =>
      let raw : RawBox family.codes.language family.context d := ⟨base, c.code, r.rows⟩
      by_cases checked : raw.check family.codes.projection = true
      · let oldValid := (raw.check_iff family.codes.projection).mp checked
        have chosen : family.kernel.finish base c r oldValid = field := by
          simpa [Term.infer, capReady, rowsReady, raw, checked] using found
        subst field
        obtain ⟨newC, cReady, sameC⟩ := capStep capReady
        obtain ⟨newR, rReady, sameR⟩ := rowStep rowsReady
        obtain ⟨newValid, same⟩ := family.kernel.finish_extent_congr oldValid baseEq sameC sameR
        have accepted := (RawBox.check_iff family.codes.projection _).mpr newValid
        exact ⟨_, by simp [Term.infer, cReady, rReady, accepted], same⟩
      · simp [Term.infer, capReady, rowsReady, raw, checked] at found

theorem Rows.ExtentReplacement.cons {guard nextGuard : Dimension d}
    {line nextLine : Term family (d+1)} {tail nextTail : Rows family d}
    (extentEq : Extent.formula nextGuard = Extent.formula guard)
    (lineStep : line.Replacement nextLine) (tailStep : tail.ExtentReplacement nextTail) :
    (Rows.cons guard line tail).ExtentReplacement (.cons nextGuard nextLine nextTail) := by
  intro fields found
  cases lineReady : line.infer with
  | none => simp [Rows.infer, lineReady] at found
  | some l =>
    cases tailReady : tail.infer with
    | none => simp [Rows.infer, lineReady, tailReady] at found
    | some r =>
      have chosen : r.cons guard l = fields := by simpa [Rows.infer, lineReady, tailReady] using found
      subst fields
      obtain ⟨newL, lReady, sameL⟩ := lineStep lineReady
      obtain ⟨newR, rReady, sameR⟩ := tailStep tailReady
      refine ⟨newR.cons nextGuard newL, by simp [Rows.infer, lReady, rReady], ?_⟩
      change (Extent.formula nextGuard, family.codes.denote newL.code) :: rowExtentObservations family.codes newR.rows =
        (Extent.formula guard, family.codes.denote l.code) :: rowExtentObservations family.codes r.rows
      rw [extentEq, sameL, sameR]

mutual

/-- Compare presentations without requiring either parent term to be
accepted. Leaves can have different codes or stored derivations. -/
inductive Term.SemanticShape : {family : Family} → {d : Nat} → Term family d → Term family d → Prop
  | interpreted {family : Family} {d : Nat} {before after : Term family d} :
    before.inferCode.map family.codes.denote = after.inferCode.map family.codes.denote →
    Term.SemanticShape before after
  | unary {origin family : Family} {d : Nat} (rule : Unary origin family) {before after : Term origin d} :
    Term.SemanticShape before after → Term.SemanticShape (.unary rule before) (.unary rule after)
  | binary {left right family : Family} {d : Nat} (rule : Binary left right family)
      {before after : Term left d} {input nextInput : Term right d} :
    Term.SemanticShape before after → Term.SemanticShape input nextInput →
    Term.SemanticShape (.binary rule before input) (.binary rule after nextInput)
  | compose {family : Family} {d : Nat} {base nextBase : family.context.Code (d+1)}
      {cap nextCap : Term family d} {rows nextRows : Rows family d} :
    family.context.denote base = family.context.denote nextBase →
    Term.SemanticShape cap nextCap → Rows.SemanticShape rows nextRows →
    Term.SemanticShape (.compose base cap rows) (.compose nextBase nextCap nextRows)

inductive Rows.SemanticShape : {family : Family} → {d : Nat} → Rows family d → Rows family d → Prop
  | nil {family : Family} {d : Nat} : Rows.SemanticShape (.nil : Rows family d) .nil
  | cons {family : Family} {d : Nat} {guard nextGuard : Dimension d}
      {line nextLine : Term family (d+1)} {tail nextTail : Rows family d} :
    Extent.formula guard = Extent.formula nextGuard →
    Term.SemanticShape line nextLine → Rows.SemanticShape tail nextTail →
    Rows.SemanticShape (.cons guard line tail) (.cons nextGuard nextLine nextTail)

end

mutual

theorem Term.SemanticShape.replacement {family : Family} {d : Nat} {before after : Term family d}
    (agree : before.SemanticShape after) : before.Replacement after ∧ after.Replacement before :=
  match agree with
  | .interpreted same => ⟨Term.Replacement.of_interpretations same, Term.Replacement.of_interpretations same.symm⟩
  | .unary rule body =>
    ⟨Term.Replacement.unary rule body.replacement.1, Term.Replacement.unary rule body.replacement.2⟩
  | .binary rule first second =>
    ⟨Term.Replacement.binary rule first.replacement.1 second.replacement.1,
      Term.Replacement.binary rule first.replacement.2 second.replacement.2⟩
  | .compose base cap rows =>
    ⟨Term.Replacement.compose_extents base.symm cap.replacement.1 rows.replacement.1,
      Term.Replacement.compose_extents base cap.replacement.2 rows.replacement.2⟩

theorem Rows.SemanticShape.replacement {family : Family} {d : Nat} {before after : Rows family d}
    (agree : before.SemanticShape after) : before.ExtentReplacement after ∧ after.ExtentReplacement before :=
  match agree with
  | .nil => ⟨fun found => ⟨_, found, rfl⟩, fun found => ⟨_, found, rfl⟩⟩
  | .cons guard line tail =>
    ⟨Rows.ExtentReplacement.cons guard.symm line.replacement.1 tail.replacement.1,
      Rows.ExtentReplacement.cons guard line.replacement.2 tail.replacement.2⟩

end

/-- Recursive rechecking agrees both on rejection and on the actual
member produced by accepted inference. -/
theorem Term.SemanticShape.inferCode_eq {before after : Term family d}
    (agree : before.SemanticShape after) :
    before.inferCode.map family.codes.denote = after.inferCode.map family.codes.denote := by
  rw [Term.inferCode_exact before, Term.inferCode_exact after, Option.map_map, Option.map_map]
  cases checked : before.infer with
  | none =>
    cases nextChecked : after.infer with
    | none => rfl
    | some updated =>
      obtain ⟨field, found, _⟩ := agree.replacement.2 nextChecked
      rw [checked] at found
      contradiction
  | some field =>
    obtain ⟨updated, found, same⟩ := agree.replacement.1 checked
    rw [found]
    exact congrArg some same.symm

theorem Rows.SemanticShape.inferCode_eq {before after : Rows family d}
    (agree : before.SemanticShape after) :
    before.inferCode.map (rowExtentObservations family.codes) =
      after.inferCode.map (rowExtentObservations family.codes) := by
  rw [Rows.inferCode_exact before, Rows.inferCode_exact after, Option.map_map, Option.map_map]
  cases checked : before.infer with
  | none =>
    cases nextChecked : after.infer with
    | none => rfl
    | some updated =>
      obtain ⟨fields, found, _⟩ := agree.replacement.2 nextChecked
      rw [checked] at found
      contradiction
  | some fields =>
    obtain ⟨updated, found, same⟩ := agree.replacement.1 checked
    rw [found]
    exact congrArg some same.symm

theorem extent_formula_subst_equivalent (guard : Dimension d) {first next : CubeSub d e}
    (same : CubeEquivalent first next) :
    Extent.formula (guard.subst first) = Extent.formula (guard.subst next) := by
  rw [← Extent.formula_pull, ← Extent.formula_pull]
  apply Extent.ext_holds
  intro f map
  exact (Extent.formula guard).congruent (same.after map)

mutual

/-- Equivalent signed substitutions recheck the same recursive
judgement even when the unpulled syntax is rejected. -/
theorem Term.reindex_equivalent : {family : Family} → {d e : Nat} → (term : Term family d) →
    {first next : CubeSub d e} → CubeEquivalent first next →
    (term.reindex first).SemanticShape (term.reindex next)
  | family, _, _, .given code, first, next, same => .interpreted (by
    change some (family.codes.denote (family.codes.rename code first)) =
      some (family.codes.denote (family.codes.rename code next))
    rw [family.codes.rename_denote, family.codes.rename_denote]
    exact congrArg some (family.type.family.total.congruent _ same))
  | family, _, _, .known field, first, next, same => .interpreted (by
    change some (family.codes.denote (family.codes.rename field.code first)) =
      some (family.codes.denote (family.codes.rename field.code next))
    rw [family.codes.rename_denote, family.codes.rename_denote]
    exact congrArg some (family.type.family.total.congruent _ same))
  | _, _, _, .unary rule input, _, _, same =>
    .unary rule (input.reindex_equivalent same)
  | _, _, _, .binary rule left right, _, _, same =>
    .binary rule (left.reindex_equivalent same) (right.reindex_equivalent same)
  | family, _, _, .compose base cap rows, first, next, same =>
    .compose (by
      rw [family.context.rename_denote, family.context.rename_denote]
      exact family.context.family.congruent _ same.lift)
      (cap.reindex_equivalent same) (rows.reindex_equivalent same)

theorem Rows.reindex_equivalent : {family : Family} → {d e : Nat} → (rows : Rows family d) →
    {first next : CubeSub d e} → CubeEquivalent first next →
    (rows.reindex first).SemanticShape (rows.reindex next)
  | _, _, _, .nil, _, _, _ => .nil
  | _, _, _, .cons guard line tail, _, _, same =>
    .cons (extent_formula_subst_equivalent guard same)
      (line.reindex_equivalent same.lift) (tail.reindex_equivalent same)

end

theorem Term.inferCode_reindex_equivalent (term : Term family d) {first next : CubeSub d e}
    (same : CubeEquivalent first next) :
    (term.reindex first).inferCode.map family.codes.denote =
      (term.reindex next).inferCode.map family.codes.denote :=
  (term.reindex_equivalent same).inferCode_eq

theorem Rows.inferCode_reindex_equivalent (rows : Rows family d) {first next : CubeSub d e}
    (same : CubeEquivalent first next) :
    (rows.reindex first).inferCode.map (rowExtentObservations family.codes) =
      (rows.reindex next).inferCode.map (rowExtentObservations family.codes) :=
  (rows.reindex_equivalent same).inferCode_eq

private theorem rename_twice (language : AnnotatedJudgementCheck.Language) (code : language.Code d)
    (first : CubeSub d e) (next : CubeSub e f) :
    language.denote (language.rename (language.rename code first) next) =
      language.denote (language.rename code (first.thenDo next)) := by
  simp only [language.rename_denote, language.family.compose]

mutual

/-- Direct and successive signed recheckings have the same typed
observations without any assumption of generic acceptance. -/
theorem Term.reindex_compose_shape : {family : Family} → {d e f : Nat} → (term : Term family d) →
    (first : CubeSub d e) → (next : CubeSub e f) →
    ((term.reindex first).reindex next).SemanticShape (term.reindex (first.thenDo next))
  | family, _, _, _, .given code, first, next =>
    .interpreted (congrArg some (rename_twice family.codes.language code first next))
  | family, _, _, _, .known field, first, next =>
    .interpreted (congrArg some (rename_twice family.codes.language field.code first next))
  | _, _, _, _, .unary rule input, first, next =>
    .unary rule (input.reindex_compose_shape first next)
  | _, _, _, _, .binary rule left right, first, next =>
    .binary rule (left.reindex_compose_shape first next) (right.reindex_compose_shape first next)
  | family, _, _, _, .compose base cap rows, first, next =>
    .compose (by
      change family.context.denote (family.context.rename (family.context.rename base first.lift) next.lift) =
        family.context.denote (family.context.rename base (first.thenDo next).lift)
      rw [← CubeSub.lift_compose]
      exact rename_twice family.context base first.lift next.lift)
      (cap.reindex_compose_shape first next) (rows.reindex_compose_shape first next)

theorem Rows.reindex_compose_shape : {family : Family} → {d e f : Nat} → (rows : Rows family d) →
    (first : CubeSub d e) → (next : CubeSub e f) →
    ((rows.reindex first).reindex next).SemanticShape (rows.reindex (first.thenDo next))
  | _, _, _, _, .nil, _, _ => .nil
  | _, _, _, _, .cons guard line tail, first, next =>
    .cons (congrArg Extent.formula (Dimension.subst_compose guard first next))
      (by rw [← CubeSub.lift_compose]; exact line.reindex_compose_shape first.lift next.lift)
      (tail.reindex_compose_shape first next)

end

theorem Term.inferCode_reindex_compose (term : Term family d) (first : CubeSub d e) (next : CubeSub e f) :
    ((term.reindex first).reindex next).inferCode.map family.codes.denote =
      (term.reindex (first.thenDo next)).inferCode.map family.codes.denote :=
  (term.reindex_compose_shape first next).inferCode_eq

namespace RecheckingCoherenceExample

private abbrev numerals := Example.discreteFamily Nat

private def source : Term numerals 1 :=
  .compose () (.given 7) (.cons (.literal 0 true) (.compose () (.given 8) .nil) .nil)

private def closed : CubeSub 1 0 := fun _ => .bottom
private def decorated : CubeSub 1 0 := fun _ => .meet .bottom .top

-- A generic lower-boundary conflict disappears on the chart hiding that face.
#guard source.inferCode.isNone
#guard (source.reindex closed).inferCode == some 7
#guard (source.reindex decorated).inferCode == some 7

theorem independently_specialized :
    (source.reindex closed).inferCode.map numerals.codes.denote =
      (source.reindex decorated).inferCode.map numerals.codes.denote :=
  source.inferCode_reindex_equivalent (fun _ _ => rfl)

end RecheckingCoherenceExample
end NatCubical.Glue.Sections.ComposedKanInference
