import CubicalComposedBoundaryCost
import CubicalComposedPrincipalCuts

namespace NatCubical.Glue.Sections.ComposedKanInference

open RecursiveKanJudgements

variable {family : Family}

theorem Term.readyCost_pos (term : Term family d) : 0 < term.readyCost := by
  cases term with
  | known field => exact Nat.lt_of_le_of_lt (Nat.zero_le _) field.derive.compile.root.isLt
  | given _ => exact Nat.zero_lt_succ _
  | unary _ _ => exact Nat.zero_lt_succ _
  | binary _ _ _ => exact Nat.zero_lt_succ _
  | compose _ _ _ => exact Nat.zero_lt_succ _

mutual

/-- Reading a supplied one-node field has no cost penalty. Every other
principal contraction discards at least as many nodes as it introduces. -/
theorem Term.CutStep.readyCost_le {family : Family} {d : Nat} {source target : Term family d}
    (step : source.CutStep target) : target.readyCost ≤ source.readyCost :=
  match step with
  | .principal _ _ => Nat.succ_le_of_lt source.readyCost_pos
  | .unary _ inside => Nat.add_le_add_right inside.readyCost_le 1
  | .binaryLeft _ inside _ => Nat.add_le_add_right (Nat.add_le_add_right inside.readyCost_le _) 1
  | .binaryRight _ _ inside => Nat.add_le_add_right (Nat.add_le_add_left inside.readyCost_le _) 1
  | .cap _ inside _ => Nat.add_le_add_right (Nat.add_le_add_right inside.readyCost_le _) 2
  | .sides _ _ inside => Nat.add_le_add_right (Nat.add_le_add_left inside.readyCost_le _) 2

theorem Rows.CutStep.readyCost_le {family : Family} {d : Nat} {source target : Rows family d}
    (step : source.CutStep target) : target.readyCost ≤ source.readyCost :=
  match step with
  | .line _ inside _ => Nat.add_le_add_right (Nat.add_le_add_right inside.readyCost_le _) 2
  | .tail _ _ inside => Nat.add_le_add_right (Nat.add_le_add_left inside.readyCost_le _) 2

end

/-- The checked code is unchanged by contraction. The difference of
the two syntax costs counts exactly the omitted ready nodes. -/
theorem Term.CutStep.compile_cost {term reduct : Term family d} (step : term.CutStep reduct)
    {source : family.Field d} (accepted : term.infer = some source) :
    ∃ reduced, reduct.infer = some reduced ∧ reduced.code = source.code ∧
      (compileField family.formation reduced).program.count + (term.readyCost - reduct.readyCost) =
        (compileField family.formation source).program.count := by
  have code : reduct.inferCode = some source.code :=
    step.inferCode_eq.symm.trans (by rw [Term.inferCode_exact, accepted]; rfl)
  rw [Term.inferCode_exact, Option.map_eq_some_iff] at code
  obtain ⟨reduced, checked, same⟩ := code
  refine ⟨reduced, checked, same, ?_⟩
  have le := step.readyCost_le
  rw [compileField_readyCost, compileField_readyCost, term.infer_readyCost accepted,
    reduct.infer_readyCost checked]
  omega

/-- An accepted normalized formed judgement consists of the prepared
formation, one value node and one judgement readback node. -/
theorem Term.cutNormal_compile_cost {term : Term family d} {source : family.Field d}
    (accepted : term.infer = some source) :
    ∃ normalized : Term family d, ∃ reduced : family.Field d,
      term.cutNormal = some normalized ∧ term.CutSteps normalized ∧ normalized.CutTerminal ∧
      normalized.infer = some reduced ∧ reduced.code = source.code ∧
      (compileField family.formation reduced).program.count = family.formation.prepare.size + 2 ∧
      (compileField family.formation reduced).program.count + (term.readyCost - 1) =
        (compileField family.formation source).program.count ∧
      ((compileField family.formation reduced).program.count <
        (compileField family.formation source).program.count ↔ 1 < term.readyCost) := by
  have exactCode : term.inferCode = some source.code := by rw [Term.inferCode_exact, accepted]; rfl
  let atom : Term family d := .given source.code
  let reduced : family.Field d := ⟨source.code, .given (family.codes.denote source.code)⟩
  refine ⟨atom, reduced, ?_, term.cutNormal_reaches exactCode, Term.cutAtom_terminal rfl,
    rfl, rfl, ?_, ?_, ?_⟩
  · simp [Term.cutNormal, exactCode, atom]
  · rw [compileField_readyCost]
    rfl
  · have positive := term.readyCost_pos
    rw [compileField_readyCost, compileField_readyCost, term.infer_readyCost accepted]
    change family.formation.prepare.size + 1 + 1 + (term.readyCost - 1) =
      family.formation.prepare.size + term.readyCost + 1
    omega
  · rw [compileField_readyCost, compileField_readyCost, term.infer_readyCost accepted]
    change family.formation.prepare.size + 1 + 1 < family.formation.prepare.size + term.readyCost + 1 ↔
      1 < term.readyCost
    omega

namespace PrincipalCostExample

private abbrev numerals := Example.discreteFamily Nat

private def known (d : Nat) : Term numerals d :=
  .known ⟨7, .given (numerals.codes.denote (d := d) 7)⟩

private def increment : Unary numerals numerals where
  value := ⟨fun value => ⟨(), value.2 + 1⟩, fun _ _ => rfl⟩
  code value := value + 1
  sound _ := rfl

private def partialBox : Term numerals 1 :=
  .compose () (.unary increment (known 1)) (.cons (.literal 0 true) (.given 8) .nil)

private def traceLength (term : Term numerals d) : Nat :=
  match term.compile with
  | none => 0
  | some ⟨_, _, graph⟩ => (ReadyCuts.run (ReadyCuts.initial graph.program)).nodes.length

#guard traceLength (known 1) == 3
#guard ((known 1).cutNormal.map traceLength) == some 3
#guard traceLength partialBox == 10
#guard (partialBox.cutNormal.map traceLength) == some 3
#guard (partialBox.cutNormal.bind Term.inferCode) == some 8

end PrincipalCostExample

end NatCubical.Glue.Sections.ComposedKanInference
