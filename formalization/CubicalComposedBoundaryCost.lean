import CubicalComposedBoundaryNormalization

namespace NatCubical.Glue.Sections

open AnnotatedJudgementCheck (Language RawBox)
open ScheduledRussellProducts (Small)

theorem JudgementCompiler.Value.compile_transport_count {family : Presheaf.{0}}
    {before after : family.At d} (equal : before = after)
    (derive : JudgementCompiler.Value family before) :
    ((equal ▸ derive : JudgementCompiler.Value family after).compile).program.count =
      derive.compile.program.count := by
  cases equal
  rfl

namespace RecursiveKanJudgements

variable {target : Language} {type : Small target.family} {codes : Codes target type}

abbrev Codes.Field.readyCost (field : codes.Field d) : Nat :=
  field.derive.compile.program.count

abbrev Codes.RowFields.readyCost (rows : codes.RowFields d) : Nat :=
  RawBox.rowsReadyCost codes.language rows.rows rows.derive

theorem Kernel.finish_readyCost (kernel : Kernel codes)
    (base : target.Code (d+1)) (cap : codes.Field d) (rows : codes.RowFields d)
    (valid : RawBox.Valid codes.projection ⟨base, cap.code, rows.rows⟩) :
    (kernel.finish base cap rows valid).readyCost = cap.readyCost + rows.readyCost + 2 := by
  let raw : RawBox codes.language target d := ⟨base, cap.code, rows.rows⟩
  let passed := (raw.check_iff codes.projection).mpr valid
  let checked := raw.certifyWith codes.projection passed cap.derive rows.derive
  simp only [Kernel.finish, Codes.Field.readyCost, JudgementCompiler.Value.compile_transport_count]
  change cap.readyCost + checked.sides.compile.program.count + 1 + 1 = _
  rw [RawBox.certifyWith_sides_readyCost]

theorem compileField_readyCost (formation : FormationCompiler.Derivation target.family type)
    (field : codes.Field d) :
    (compileField formation field).program.count = formation.prepare.size + field.readyCost + 1 := by
  change formation.prepare.compile.program.count + field.readyCost + 1 = _
  rw [FormationCompiler.Derivation.compile_count]

end RecursiveKanJudgements

namespace ComposedKanInference

open RecursiveKanJudgements

variable {family first second result : Family}

private theorem Unary.finish_readyCost (rule : Unary first result) (input : first.Field d) :
    (rule.finish input).readyCost = input.readyCost + 1 := by
  simp only [Unary.finish, Codes.Field.readyCost, JudgementCompiler.Value.compile_transport_count]
  rfl

private theorem Binary.finish_readyCost (rule : Binary first second result)
    (left : first.Field d) (right : second.Field d)
    (valid : rule.valid (first.codes.denote left.code) (second.codes.denote right.code)) :
    (rule.finish left right valid).readyCost = left.readyCost + right.readyCost + 1 :=
  rfl

mutual

/-- Number of value nodes in an accepted compilation, before the
fixed overhead for the formed judgement. -/
def Term.readyCost : {family : Family} → {d : Nat} → Term family d → Nat
  | _, _, .known field => field.readyCost
  | _, _, .given _ => 1
  | _, _, .unary _ input => input.readyCost + 1
  | _, _, .binary _ left right => left.readyCost + right.readyCost + 1
  | _, _, .compose _ cap rows => cap.readyCost + rows.readyCost + 2

def Rows.readyCost : {family : Family} → {d : Nat} → Rows family d → Nat
  | _, _, .nil => 1
  | _, _, .cons _ line rest => line.readyCost + rest.readyCost + 2

end

mutual

theorem Term.infer_readyCost : {family : Family} → {d : Nat} → (term : Term family d) →
    {field : family.Field d} → term.infer = some field → field.readyCost = term.readyCost
  | _, _, .known _, _, accepted => by cases Option.some.inj accepted; rfl
  | _, _, .given _, _, accepted => by cases Option.some.inj accepted; rfl
  | _, _, .unary rule input, field, accepted => by
    cases checked : input.infer with
    | none => simp [Term.infer, checked] at accepted
    | some chosen =>
      have final : rule.finish chosen = field := by simpa [Term.infer, checked] using accepted
      subst field
      rw [Unary.finish_readyCost, Term.infer_readyCost input checked]
      rfl
  | _, d, .binary rule left right, field, accepted => by
    cases l : left.infer with
    | none => simp [Term.infer, l] at accepted
    | some a =>
      cases r : right.infer with
      | none => simp [Term.infer, l, r] at accepted
      | some b =>
        by_cases valid : rule.check a.code b.code = true
        · let proof := (rule.check_iff a.code b.code).mp valid
          have final : rule.finish a b proof = field := by simpa [Term.infer, l, r, valid, proof] using accepted
          subst field
          rw [Binary.finish_readyCost, Term.infer_readyCost left l, Term.infer_readyCost right r]
          rfl
        · simp [Term.infer, l, r, valid] at accepted
  | family, d, .compose base cap rows, field, accepted => by
    cases c : cap.infer with
    | none => simp [Term.infer, c] at accepted
    | some a =>
      cases r : rows.infer with
      | none => simp [Term.infer, c, r] at accepted
      | some walls =>
        let raw : RawBox family.codes.language family.context d := ⟨base, a.code, walls.rows⟩
        by_cases valid : raw.check family.codes.projection = true
        · let proof := (raw.check_iff family.codes.projection).mp valid
          have final : family.kernel.finish base a walls proof = field := by
            simpa [Term.infer, c, r, raw, valid] using accepted
          subst field
          rw [Kernel.finish_readyCost, Term.infer_readyCost cap c, Rows.infer_readyCost rows r]
          rfl
        · simp [Term.infer, c, r, raw, valid] at accepted

theorem Rows.infer_readyCost : {family : Family} → {d : Nat} → (rows : Rows family d) →
    {fields : family.codes.RowFields d} → rows.infer = some fields → fields.readyCost = rows.readyCost
  | _, _, .nil, _, accepted => by cases Option.some.inj accepted; rfl
  | _, _, .cons guard line rest, fields, accepted => by
    cases l : line.infer with
    | none => simp [Rows.infer, l] at accepted
    | some checked =>
      cases r : rest.infer with
      | none => simp [Rows.infer, l, r] at accepted
      | some remaining =>
        have final : remaining.cons guard checked = fields := by simpa [Rows.infer, l, r] using accepted
        subst fields
        change checked.readyCost + remaining.readyCost + 2 = _
        rw [Term.infer_readyCost line l, Rows.infer_readyCost rest r]
        rfl

end

mutual

/-- Every source boundary step removes ready nodes. This counts the
actual graph compilation, including certificate readback and row unions. -/
theorem Term.FaceStep.readyCost_lt {family : Family} {d : Nat} {source target : Term family d}
    (step : source.FaceStep target) : target.readyCost < source.readyCost :=
  match step with
  | .full .. => by simp only [Term.readyCost]; omega
  | .unary _ inside => Nat.add_lt_add_right inside.readyCost_lt 1
  | .binaryLeft _ inside _ => Nat.add_lt_add_right (Nat.add_lt_add_right inside.readyCost_lt _) 1
  | .binaryRight _ _ inside => Nat.add_lt_add_right (Nat.add_lt_add_left inside.readyCost_lt _) 1
  | .cap _ inside _ => Nat.add_lt_add_right (Nat.add_lt_add_right inside.readyCost_lt _) 2
  | .sides _ _ inside => Nat.add_lt_add_right (Nat.add_lt_add_left inside.readyCost_lt _) 2

theorem Rows.FaceStep.readyCost_lt {family : Family} {d : Nat} {source target : Rows family d}
    (step : source.FaceStep target) : target.readyCost < source.readyCost :=
  match step with
  | .line _ inside _ => Nat.add_lt_add_right (Nat.add_lt_add_right inside.readyCost_lt _) 2
  | .tail _ _ inside => Nat.add_lt_add_right (Nat.add_lt_add_left inside.readyCost_lt _) 2

end

mutual

/-- A fixed context contributes a fixed count, so the saved nodes are
exactly the nodes saved at its hole. -/
theorem Term.Context.readyCost_offset {hole : Family} {d : Nat} {source target : Term hole d} :
    {family : Family} → {e : Nat} → (context : Term.Context hole d family e) →
    (context.plug source).readyCost + target.readyCost =
      (context.plug target).readyCost + source.readyCost
  | _, _, .here => Nat.add_comm _ _
  | _, _, .unary _ context => by
    have same := Term.Context.readyCost_offset (source := source) (target := target) context
    simp only [Term.Context.plug, Term.readyCost]
    omega
  | _, _, .binaryLeft _ context _ | _, _, .binaryRight _ _ context | _, _, .cap _ context _ => by
    have same := Term.Context.readyCost_offset (source := source) (target := target) context
    simp only [Term.Context.plug, Term.readyCost]
    omega
  | _, _, .sides _ _ context => by
    have same := Rows.Context.readyCost_offset (source := source) (target := target) context
    simp only [Term.Context.plug, Term.readyCost]
    omega

theorem Rows.Context.readyCost_offset {hole : Family} {d : Nat} {source target : Term hole d} :
    {family : Family} → {e : Nat} → (context : Rows.Context hole d family e) →
    (context.plug source).readyCost + target.readyCost =
      (context.plug target).readyCost + source.readyCost
  | _, _, .line _ context _ => by
    have same := Term.Context.readyCost_offset (source := source) (target := target) context
    simp only [Rows.Context.plug, Rows.readyCost]
    omega
  | _, _, .tail _ _ context => by
    have same := Rows.Context.readyCost_offset (source := source) (target := target) context
    simp only [Rows.Context.plug, Rows.readyCost]
    omega

end

theorem Term.FaceSteps.readyCost_le {source target : Term family d} (steps : source.FaceSteps target) :
    target.readyCost ≤ source.readyCost := by
  induction steps with
  | refl => exact Nat.le_refl _
  | more move _ ih => exact Nat.le_trans ih (Nat.le_of_lt move.readyCost_lt)

theorem Term.faceNormalize_readyCost_lt {term reduct : Term family d} (step : term.FaceStep reduct) :
    term.faceNormalize.readyCost < term.readyCost := by
  rw [step.literal_normal_eq]
  exact Nat.lt_of_le_of_lt reduct.faceNormalize_reaches.readyCost_le step.readyCost_lt

/-- Compiling the hereditary normal form returns the same actual
member. Relative to the source graph it saves exactly the difference
of the two syntax costs, with identical formation overhead. -/
theorem Term.faceNormalize_compile_cost {term : Term family d} {source : family.Field d}
    (accepted : term.infer = some source) :
    ∃ reduced,
      term.faceNormalize.infer = some reduced ∧ reduced.code = source.code ∧
      (compileField family.formation reduced).program.count +
          (term.readyCost - term.faceNormalize.readyCost) =
        (compileField family.formation source).program.count := by
  have code : term.faceNormalize.inferCode = some source.code :=
    (term.faceNormalize_reaches.inferCode_eq).symm.trans (by rw [Term.inferCode_exact, accepted]; rfl)
  rw [Term.inferCode_exact, Option.map_eq_some_iff] at code
  obtain ⟨reduced, checked, same⟩ := code
  refine ⟨reduced, checked, same, ?_⟩
  have le := term.faceNormalize_reaches.readyCost_le
  rw [compileField_readyCost, compileField_readyCost, term.infer_readyCost accepted,
    term.faceNormalize.infer_readyCost checked]
  omega

theorem Term.faceNormalize_compile_smaller {term reduct : Term family d} (step : term.FaceStep reduct)
    {source : family.Field d} (accepted : term.infer = some source) :
    ∃ reduced,
      term.faceNormalize.infer = some reduced ∧ reduced.code = source.code ∧
      (compileField family.formation reduced).program.count <
        (compileField family.formation source).program.count := by
  obtain ⟨reduced, checked, same, exactCount⟩ := Term.faceNormalize_compile_cost accepted
  have smaller := Term.faceNormalize_readyCost_lt step
  exact ⟨reduced, checked, same, by omega⟩

/-- Arbitrary ready schedules for the reduced value graph still read
the actual member indexed by the original successful source. -/
theorem Term.faceNormalize_terminal_member {term : Term family d} {source reduced : family.Field d}
    (accepted : term.infer = some source) (checked : term.faceNormalize.infer = some reduced)
    {state : ReadyCuts.State reduced.derive.compile.program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial reduced.derive.compile.program) state)
    (terminal : ReadyCuts.Terminal state) :
    (state.values reduced.derive.compile.root).map
        (fun stored => (cast reduced.derive.compile.resultType stored).val) =
      some (family.codes.denote source.code) := by
  obtain ⟨normal, found, same, _⟩ := Term.faceNormalize_compile_cost accepted
  have exactField := Option.some.inj (found.symm.trans checked)
  subst reduced
  have read := JudgementCompiler.Value.terminal normal.derive reached terminal
  rw [Option.map_map] at read
  exact read.trans (congrArg some (congrArg family.codes.denote same))

/-- A ready trace reaching a terminal store from the initial store
executes exactly one node at each step. -/
private theorem terminalTrace_length {program : ReadyCuts.Program.{1}} {state : ReadyCuts.State program}
    {nodes : List (Fin program.count)}
    (trace : ReadyCuts.Trace (ReadyCuts.initial program) nodes state) (terminal : ReadyCuts.Terminal state) :
    nodes.length = program.count := by
  have length := trace.pending_length
  rw [ReadyCuts.terminal_eq_finished trace.reaches terminal] at length
  simpa only [ReadyCuts.initial, ReadyCuts.finished, List.length_nil, Nat.zero_add, List.length_finRange] using length

theorem Term.faceNormalize_terminal_trace_cost {term : Term family d} {source reduced : family.Field d}
    (accepted : term.infer = some source) (checked : term.faceNormalize.infer = some reduced)
    {sourceState : ReadyCuts.State (compileField family.formation source).program}
    {reducedState : ReadyCuts.State (compileField family.formation reduced).program}
    {sourceNodes : List (Fin (compileField family.formation source).program.count)}
    {reducedNodes : List (Fin (compileField family.formation reduced).program.count)}
    (sourceTrace : ReadyCuts.Trace (ReadyCuts.initial (compileField family.formation source).program)
      sourceNodes sourceState)
    (reducedTrace : ReadyCuts.Trace (ReadyCuts.initial (compileField family.formation reduced).program)
      reducedNodes reducedState)
    (sourceTerminal : ReadyCuts.Terminal sourceState) (reducedTerminal : ReadyCuts.Terminal reducedState) :
    reducedNodes.length + (term.readyCost - term.faceNormalize.readyCost) = sourceNodes.length := by
  obtain ⟨normal, found, _, exactCount⟩ := Term.faceNormalize_compile_cost accepted
  have exactField := Option.some.inj (found.symm.trans checked)
  subst reduced
  rw [terminalTrace_length sourceTrace sourceTerminal, terminalTrace_length reducedTrace reducedTerminal]
  exact exactCount

namespace BoundaryCostExample

private abbrev numerals := Example.discreteFamily Nat

private def fullBox (d : Nat) : Term numerals d :=
  .compose () (.given 7) (.cons .top (.given 7) .nil)

private def nested : Term numerals 1 :=
  .compose () (fullBox 1) (.cons .top (fullBox 2) .nil)

private def traceLength (term : Term numerals d) : Nat :=
  match term.compile with
  | none => 0
  | some ⟨_, _, graph⟩ => (ReadyCuts.run (ReadyCuts.initial graph.program)).nodes.length

#guard nested.readyCost == 19
#guard traceLength nested == 21
#guard traceLength nested.faceNormalize == 3
#guard nested.faceNormalize.inferCode == some 7

end BoundaryCostExample

end ComposedKanInference
end NatCubical.Glue.Sections
