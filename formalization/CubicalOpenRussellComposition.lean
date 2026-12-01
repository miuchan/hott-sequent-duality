import CubicalOpenRussellValue
import CubicalRussellChartKernel

namespace ReadyCuts.Process

universe u v w
variable {R : Type u}

/-- Keep the checked graph and its continuation when combining
processes whose stored node types live at different levels. -/
def liftGraphs : Process.{u,v} R → Process.{u,max v w} R
  | .done value => .done value
  | .delay prepare => .delay (fun token => liftGraphs (prepare token))
  | .visit graph next => .visit (graph.lift.{w,v}) (fun value => liftGraphs (next value.down))

theorem liftGraphs_result : (process : Process.{u,v} R) → (process.liftGraphs.{u,v,w}).result = process.result
  | .done _ => rfl
  | .delay prepare => liftGraphs_result (prepare ())
  | .visit graph next => by
    change (liftGraphs (next (graph.lift.{w,v}).canonical.down)).result = _
    rw [ReadyCuts.Rooted.canonical_lift]
    exact liftGraphs_result (next graph.canonical)

end ReadyCuts.Process

namespace NatCubical.Glue.Sections.OpenRussellComposition

open BoundSides (CubeSub Dimension Profile profileDimension)
open AnnotatedJudgementCheck (Language CodedMap RawBox terminalLanguage Row)
open ComposedKanInference (Family Term Rows)
open ComposedKanInference.NestedSystems (Expr Lines CheckedTerm Aligned related_bind)
open ComposedKanInference.NestedSystems.OpenPrograms
  (OpenExpr OpenLines Environment canonicalSchedule ComputationsWithFusion ComputationWithFusion)
open SimpleFunctions (ReductionPath)
open RecursiveKanJudgements (Codes rowExtentObservations)
open ReadyCuts (Process Rooted)
open Russell (universeProjection universeKan)
open RussellChartKernel (terminalMap)
open OpenRussellValue (Interpretation)
open FaithfulCodeQuotient (quoteOpen quoteOpenLines quoteEnvironment quoteRow)

variable {Γ : List Family} {carrier : Family} {d e f : Nat}

structure Source (Γ : List Family) (carrier : Family) (d : Nat) where
  cap : OpenExpr Γ carrier d
  sides : OpenLines Γ carrier d

/-- Both fields retain the derivations of the open checked expressions. -/
structure Prepared (carrier : Family) (d : Nat) where
  cap : carrier.Field d
  sides : carrier.codes.RowFields d

private noncomputable def readRaw (meaning : Interpretation carrier)
    (raw : RawBox carrier.codes.language terminalLanguage d) : Option (RussellCode.{0} d) :=
  let over := terminalMap carrier.codes.language
  if ready : raw.check over = true then
    let checked := raw.certify over ready
    some (universeKan.compose (CheckedRussellComposition.interpretedBox meaning checked) checked.allowed)
  else none

private def quoteRaw (raw : RawBox carrier.codes.language terminalLanguage d) :
    RawBox (FaithfulCodeQuotient.family carrier).codes.language terminalLanguage d :=
  ⟨(), FaithfulCodeQuotient.quote carrier.codes.language raw.cap, raw.rows.map quoteRow⟩

private theorem quoteRaw_check (raw : RawBox carrier.codes.language terminalLanguage d) :
    (quoteRaw raw).check (terminalMap (FaithfulCodeQuotient.family carrier).codes.language) =
      raw.check (terminalMap carrier.codes.language) := by
  apply Bool.eq_iff_iff.mpr
  rw [RawBox.check_iff, RawBox.check_iff]
  constructor
  · intro proved
    refine ⟨Unit.ext _ _, ?_, fun _ _ {_} _ _ => Unit.ext _ _, ?_⟩
    · intro row listed
      exact proved.lower (quoteRow row) (List.mem_map.mpr ⟨row, listed, rfl⟩)
    · exact List.pairwise_map.mp proved.agrees
  · intro proved
    refine ⟨Unit.ext _ _, ?_, fun _ _ {_} _ _ => Unit.ext _ _, ?_⟩
    · intro row listed
      obtain ⟨old, prior, rfl⟩ := List.mem_map.mp listed
      exact proved.lower old prior
    · exact List.pairwise_map.mpr proved.agrees

private theorem quoteRaw_box (raw : RawBox carrier.codes.language terminalLanguage d)
    (first : RawBox.Checked (terminalMap carrier.codes.language) raw)
    (next : RawBox.Checked (terminalMap (FaithfulCodeQuotient.family carrier).codes.language) (quoteRaw raw)) :
    first.box = next.box := by
  refine Box.ext_components (Unit.ext _ _) ?_
    (first.cap_exact.trans next.cap_exact.symm) ?_
  · apply Extent.ext_holds
    intro e sub
    constructor
    · intro active
      obtain ⟨row, listed, onRow⟩ := (first.extent_exact sub).mp active
      exact (next.extent_exact sub).mpr ⟨quoteRow row, List.mem_map.mpr ⟨row, listed, rfl⟩, onRow⟩
    · intro active
      obtain ⟨row, listed, onRow⟩ := (next.extent_exact sub).mp active
      obtain ⟨original, prior, rfl⟩ := List.mem_map.mp listed
      exact (first.extent_exact sub).mpr ⟨original, prior, onRow⟩
  · intro e sub before after
    obtain ⟨row, listed, onRow⟩ := (first.extent_exact sub).mp before
    exact (first.row_exact sub before row listed onRow).trans
      (next.row_exact sub after (quoteRow row) (List.mem_map.mpr ⟨row, listed, rfl⟩) onRow).symm

private theorem readRaw_quote (meaning : Interpretation carrier)
    (raw : RawBox carrier.codes.language terminalLanguage d) :
    readRaw (carrier := FaithfulCodeQuotient.family carrier) meaning (quoteRaw raw) = readRaw meaning raw := by
  unfold readRaw
  by_cases found : raw.check (terminalMap carrier.codes.language) = true
  · have quoted := (quoteRaw_check raw).trans found
    rw [dite_eq_left found, dite_eq_left quoted]
    apply congrArg some
    apply universeKan.compose_equal
    exact congrArg (fun (box : Box (terminalMap carrier.codes.language).map d) =>
      box.map (targetOver := universeProjection) meaning (fun _ => Unit.ext _ _))
      (quoteRaw_box raw (raw.certify _ found) ((quoteRaw raw).certify _ quoted)).symm
  · rw [dite_eq_right found, dite_eq_right (fun accepted => found ((quoteRaw_check raw).symm.trans accepted))]

namespace Prepared

def rawFor (fields : Prepared carrier d) {target : Language} (base : target.Code (d+1)) :
    RawBox carrier.codes.language target d :=
  ⟨base, fields.cap.code, fields.sides.rows⟩

def raw (fields : Prepared carrier d) : RawBox carrier.codes.language terminalLanguage d :=
  fields.rawFor ()

def check (fields : Prepared carrier d) : Bool :=
  fields.raw.check (terminalMap carrier.codes.language)

def certified (fields : Prepared carrier d) (ready : fields.check = true) :
    RawBox.Checked (terminalMap carrier.codes.language) fields.raw :=
  fields.raw.certifyWith _ ready fields.cap.derive fields.sides.derive

def graph (meaning : Interpretation carrier) (fields : Prepared carrier d) (ready : fields.check = true) :=
  CheckedRussellComposition.compile meaning (fields.certified ready)

noncomputable def code (meaning : Interpretation carrier) (fields : Prepared carrier d) (ready : fields.check = true) :
    RussellCode.{0} d :=
  universeKan.compose
    (CheckedRussellComposition.interpretedBox meaning (fields.certified ready)) (fields.certified ready).allowed

theorem graph_code (meaning : Interpretation carrier) (fields : Prepared carrier d)
    (ready : fields.check = true) : (fields.graph meaning ready).canonical.code = fields.code meaning ready :=
  (fields.graph meaning ready).canonical.selected

theorem graph_decoded (meaning : Interpretation carrier) (fields : Prepared carrier d)
    (ready : fields.check = true) : (fields.graph meaning ready).canonical.decoded = fields.code meaning ready :=
  (fields.graph meaning ready).canonical.decodedCode.trans (fields.graph_code meaning ready)

theorem code_onRow (meaning : Interpretation carrier) (fields : Prepared carrier d)
    (ready : fields.check = true) (row : Row carrier.codes.language d) (listed : row ∈ fields.raw.rows)
    (probe : CubeSub d e) (active : (Extent.formula row.guard).holds probe) :
    (fields.code meaning ready).reindex (cubeMap probe) =
      (meaning.apply (carrier.codes.denote row.line)).reindex (cubeMap (probe.lift.thenDo (CubeSub.close true))) := by
  rw [← fields.graph_decoded meaning ready]
  have accepted := CheckedRussellComposition.compile_onRow meaning (fields.certified ready) row listed probe active
  exact accepted.trans (russellUniverse.compose _ _ _)

def Same (first next : Prepared carrier d) : Prop :=
  carrier.codes.denote first.cap.code = carrier.codes.denote next.cap.code ∧
    rowExtentObservations carrier.codes first.sides.rows = rowExtentObservations carrier.codes next.sides.rows

private theorem matching {first next : Prepared carrier d}
    (same : rowExtentObservations carrier.codes first.sides.rows = rowExtentObservations carrier.codes next.sides.rows)
    (row : Row carrier.codes.language d) (listed : row ∈ first.sides.rows) :
    ∃ other ∈ next.sides.rows, Extent.formula row.guard = Extent.formula other.guard ∧
      carrier.codes.denote row.line = carrier.codes.denote other.line := by
  have observed : (Extent.formula row.guard, carrier.codes.denote row.line) ∈
      rowExtentObservations carrier.codes first.sides.rows := List.mem_map.mpr ⟨row, listed, rfl⟩
  rw [same] at observed
  obtain ⟨other, present, values⟩ := List.mem_map.mp observed
  exact ⟨other, present, (congrArg Prod.fst values).symm, (congrArg Prod.snd values).symm⟩

theorem Same.symm {first next : Prepared carrier d} (same : first.Same next) : next.Same first :=
  ⟨same.1.symm, same.2.symm⟩

theorem Same.coverFor {first next : Prepared carrier d} (same : first.Same next)
    {target : Language} {over : CodedMap carrier.codes.language target} {base : target.Code (d+1)}
    (checked : RawBox.Checked over (first.rawFor base)) :
    RawBox.CoverReplacement (first.rawFor base) (next.rawFor base) := by
  apply RawBox.CoverReplacement.of_matches (next := next.rawFor base) checked rfl same.1
  · intro e sub covered
    obtain ⟨row, listed, active⟩ := covered
    obtain ⟨other, present, guard, _⟩ := matching same.2 row listed
    exact ⟨other, present, guard ▸ active⟩
  · intro e sub row listed active
    obtain ⟨other, present, guard, member⟩ := matching same.2.symm row listed
    exact ⟨other, present, guard ▸ active, congrArg (fun code => carrier.restrict code sub.lift) member.symm⟩

theorem Same.cover {first next : Prepared carrier d} (same : first.Same next) (ready : first.check = true) :
    RawBox.CoverReplacement first.raw next.raw :=
  same.coverFor (first.certified ready)

noncomputable def readCode (meaning : Interpretation carrier) (fields : Prepared carrier d) :
    Option (RussellCode.{0} d) :=
  if ready : fields.check = true then some (fields.code meaning ready) else none

theorem readCode_eq_raw (meaning : Interpretation carrier) (fields : Prepared carrier d) :
    fields.readCode meaning = readRaw meaning fields.raw := by
  unfold readCode readRaw
  by_cases ready : fields.check = true
  · have rawReady : fields.raw.check (terminalMap carrier.codes.language) = true := ready
    rw [dite_eq_left ready, dite_eq_left rawReady]
    let plain := fields.raw.certify _ rawReady
    let withGraphs := fields.certified ready
    have sameBox := (CheckedBoxComparison.compare_iff_box withGraphs plain).mp
      ((CheckedBoxComparison.compare_iff_box withGraphs withGraphs).mpr rfl)
    apply congrArg some
    apply universeKan.compose_equal
    exact congrArg (fun (box : Box (terminalMap carrier.codes.language).map d) =>
      box.map (targetOver := universeProjection) meaning (fun _ => Unit.ext _ _)) sameBox
  · rw [dite_eq_right ready, dite_eq_right (show ¬ fields.raw.check _ = true from ready)]

theorem Same.readCode {first next : Prepared carrier d} (same : first.Same next)
    (meaning : Interpretation carrier) : first.readCode meaning = next.readCode meaning := by
  unfold Prepared.readCode
  by_cases ready : first.check = true
  · have cover := same.cover ready
    have accepted : next.check = true := (cover.check_eq _).symm.trans ready
    rw [dite_eq_left ready, dite_eq_left accepted]
    apply congrArg some
    unfold code
    apply universeKan.compose_equal
    exact congrArg (fun box => box.map meaning (fun _ => Unit.ext _ _))
      (cover.box_eq (first.certified ready) (next.certified accepted))
  · have missing : ¬ next.check = true := fun accepted => ready
        (((same.symm.cover accepted).check_eq _).symm.trans accepted)
    rw [dite_eq_right ready, dite_eq_right missing]

end Prepared

namespace Source

def prepare (source : Source Γ carrier d) (env : Environment Γ d) (sub : CubeSub d e) :
    Process.{1,0} (Option (Prepared carrier e)) :=
  let current : Environment Γ e := env.reindex sub
  (source.cap.process sub current).checkedBind fun cap =>
    (source.sides.process sub current).checkedBind fun sides =>
      .done (cap.program.infer.bind (fun field => sides.infer.map (fun rows => ⟨field, rows⟩)))

def lexical (source : Source Γ carrier d) (env : Environment Γ d) (sub : CubeSub d e) :
    Option (Prepared carrier e) := do
  let cap ← (source.cap.instantiate env).elaborate sub
  let sides ← (source.sides.instantiate env).elaborate sub
  let cap ← cap.program.infer
  sides.infer.map (fun rows => ⟨cap, rows⟩)

private theorem relatedFields {first next : Term carrier e}
    {sides newSides : Rows carrier e} (caps : Term.SemanticShape first next)
    (wall : Rows.SemanticShape sides newSides) :
    Option.Rel Prepared.Same
      (first.infer.bind fun cap => sides.infer.map fun rows => ⟨cap, rows⟩)
      (next.infer.bind fun cap => newSides.infer.map fun rows => ⟨cap, rows⟩) := by
  cases left : first.infer with
  | none =>
    cases right : next.infer with
    | none => exact .none
    | some field =>
      obtain ⟨_, inFirst, _⟩ := caps.replacement.2 right
      rw [left] at inFirst
      contradiction
  | some field =>
    obtain ⟨nextField, inNext, capsEq⟩ := caps.replacement.1 left
    rw [inNext]
    cases lside : sides.infer with
    | none =>
      cases rside : newSides.infer with
      | none => exact .none
      | some rows =>
        obtain ⟨_, inSides, _⟩ := wall.replacement.2 rside
        rw [lside] at inSides
        contradiction
    | some rows =>
      obtain ⟨newRows, inSides, same⟩ := wall.replacement.1 lside
      rw [inSides]
      exact .some ⟨capsEq.symm, same.symm⟩

/-- Lowering the actual open graphs agrees with lexical elaboration
on the cap and on each guard's extent and whole line. -/
theorem prepare_lexical (source : Source Γ carrier d) (env : Environment Γ d) (sub : CubeSub d e) :
    Option.Rel Prepared.Same (source.prepare env sub).result (source.lexical env sub) := by
  simp only [prepare, Process.result_checkedBind, Process.result, OpenExpr.process_exact, OpenLines.process_exact, lexical,
    Option.bind_eq_bind]
  have along : Environment.Along env (Environment.reindex env sub) sub :=
    Environment.along_reindex env sub
  exact related_bind (source.cap.evaluate_exact canonicalSchedule sub along) _ _ (fun capEq =>
    related_bind (source.sides.evaluate_exact canonicalSchedule sub along) _ _ (fun wall =>
      relatedFields capEq wall))

def execute (meaning : Interpretation carrier) (source : Source Γ carrier d)
    (env : Environment Γ d) (sub : CubeSub d e) : Process.{1,1} (Option (RussellCode.{0} e)) :=
  (source.prepare env sub).liftGraphs.checkedBind fun fields =>
    if ready : fields.check = true then
      .visit (fields.graph meaning ready) fun actual => .done (some actual.decoded)
    else .done none

/-- The outer universe operation is the chosen native operation
on the interpreted actual cap and wall. -/
theorem execute_exact (meaning : Interpretation carrier) (source : Source Γ carrier d)
    (env : Environment Γ d) (sub : CubeSub d e) :
    (source.execute meaning env sub).run =
      (source.prepare env sub).result.bind (fun fields =>
        if ready : fields.check = true then some (fields.code meaning ready) else none) := by
  rw [Process.run_exact, execute, Process.result_checkedBind, Process.liftGraphs_result]
  cases read : (source.prepare env sub).result with
  | none => rfl
  | some fields =>
    by_cases ready : fields.check = true
    · simp only [Option.bind_some, dite_eq_left ready, Process.result, Prepared.graph_decoded]
    · simp only [Option.bind_some, dite_eq_right ready, Process.result]

private theorem readPrepared {first next : Option (Prepared carrier d)}
    (same : Option.Rel Prepared.Same first next) (meaning : Interpretation carrier) :
    (first.bind (Prepared.readCode meaning)) = (next.bind (Prepared.readCode meaning)) := by
  cases same with
  | none => rfl
  | some same => exact same.readCode meaning

theorem execute_lexical (meaning : Interpretation carrier) (source : Source Γ carrier d)
    (env : Environment Γ d) (sub : CubeSub d e) :
    (source.execute meaning env sub).run = (source.lexical env sub).bind (Prepared.readCode meaning) :=
  (source.execute_exact meaning env sub).trans (readPrepared (source.prepare_lexical env sub) meaning)

def rawAt (source : Source Γ carrier d) (env : Environment Γ d) (sub : CubeSub d e) :
    Option (RawBox carrier.codes.language terminalLanguage e) :=
  (source.cap.inferAt env sub).bind fun cap =>
    ((source.sides.instantiate env).elaborate sub).bind
      (fun sides => sides.inferCode.map fun rows => ⟨(), cap, rows⟩)

theorem lexical_rawAt (source : Source Γ carrier d) (env : Environment Γ d) (sub : CubeSub d e) :
    (source.lexical env sub).map Prepared.raw = source.rawAt env sub := by
  unfold lexical rawAt OpenExpr.inferAt Expr.inferAt
  cases given : (source.cap.instantiate env).elaborate sub with
  | none => rfl
  | some cap =>
    cases wall : (source.sides.instantiate env).elaborate sub with
    | none => rfl
    | some sides =>
      have inCap := cap.accepted
      rw [Term.inferCode_exact] at inCap
      obtain ⟨field, capFound, capEq⟩ := Option.map_eq_some_iff.mp inCap
      simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some,
        capFound, Rows.inferCode_exact, Option.map_map]
      cases sides.infer <;> simp [Prepared.raw, Prepared.rawFor, capEq]

private theorem execute_raw (meaning : Interpretation carrier) (source : Source Γ carrier d)
    (env : Environment Γ d) (sub : CubeSub d e) :
    (source.execute meaning env sub).run = (source.rawAt env sub).bind (readRaw meaning) := by
  rw [source.execute_lexical, ← source.lexical_rawAt env sub]
  cases source.lexical env sub with
  | none => rfl
  | some fields => exact fields.readCode_eq_raw meaning

def quote (source : Source Γ carrier d) : Source (Γ.map FaithfulCodeQuotient.family)
    (FaithfulCodeQuotient.family carrier) d :=
  ⟨quoteOpen source.cap, quoteOpenLines source.sides⟩

private theorem rawAt_quote (source : Source Γ carrier d) (env : Environment Γ d) (sub : CubeSub d e) :
    source.quote.rawAt (quoteEnvironment Γ env) sub = (source.rawAt env sub).map quoteRaw := by
  unfold rawAt
  change ((quoteOpen source.cap).inferAt (quoteEnvironment Γ env) sub).bind
      (fun cap => ((quoteOpenLines source.sides).instantiate (quoteEnvironment Γ env)).elaborate sub |>.bind
        (fun sides => sides.inferCode.map fun rows =>
          (⟨(), cap, rows⟩ : RawBox (FaithfulCodeQuotient.family carrier).codes.language terminalLanguage e))) = _
  rw [FaithfulCodeQuotient.quote_open_infer, FaithfulCodeQuotient.quoteOpenLines_instantiate,
    FaithfulCodeQuotient.quote_lines_elaborate]
  cases source.cap.inferAt env sub with
  | none => rfl
  | some cap =>
    cases (source.sides.instantiate env).elaborate sub with
    | none => rfl
    | some sides =>
      simp only [Option.bind_some, Option.map_some, FaithfulCodeQuotient.quoteTerms_infer, Option.map_map]
      cases sides.inferCode <;> rfl

theorem execute_quote (meaning : Interpretation carrier) (source : Source Γ carrier d)
    (env : Environment Γ d) (sub : CubeSub d e) :
    (execute (carrier := FaithfulCodeQuotient.family carrier) meaning source.quote
      (quoteEnvironment Γ env) sub).run = (source.execute meaning env sub).run := by
  rw [execute_raw (carrier := FaithfulCodeQuotient.family carrier) meaning source.quote (quoteEnvironment Γ env),
    execute_raw meaning source, source.rawAt_quote]
  cases source.rawAt env sub with
  | none => rfl
  | some raw => exact readRaw_quote meaning raw

def reindex (source : Source Γ carrier d) (sub : CubeSub d e) : Source Γ carrier e :=
  ⟨source.cap.reindex sub, source.sides.reindex sub⟩

theorem execute_afterReindex (meaning : Interpretation carrier) (source : Source Γ carrier d)
    (env : Environment Γ d) (first : CubeSub d e) (next : CubeSub e f) :
    ((source.reindex first).execute meaning (env.reindex first) next).run =
      (source.execute meaning env (first.thenDo next)).run := by
  rw [execute_lexical, execute_lexical]
  apply readPrepared
  have along : Environment.Along env (Environment.reindex env first) first :=
    Environment.along_reindex env first
  exact related_bind (source.cap.instantiate_after_reindex next along) _ _ (fun cap =>
    related_bind (source.sides.instantiate_after_reindex next along) _ _ (fun wall => relatedFields cap wall))

theorem lexical_congr {first next : Source Γ carrier d}
    (caps : first.cap.Same next.cap) (sides : first.sides.Same next.sides)
    (env : Environment Γ d) (sub : CubeSub d e) :
    Option.Rel Prepared.Same (first.lexical env sub) (next.lexical env sub) :=
  related_bind (caps env sub) _ _ (fun cap =>
    related_bind (sides env sub) _ _ (fun wall => relatedFields cap wall))

theorem execute_congr (meaning : Interpretation carrier) {first next : Source Γ carrier d}
    (caps : first.cap.Same next.cap) (sides : first.sides.Same next.sides)
    (env : Environment Γ d) (sub : CubeSub d e) :
    (first.execute meaning env sub).run = (next.execute meaning env sub).run := by
  rw [execute_lexical, execute_lexical]
  exact readPrepared (lexical_congr caps sides env sub) meaning

private theorem normalization_sound {first next : OpenExpr Γ carrier d}
    (path : ComputationsWithFusion first next) : first.Same next := by
  induction path with
  | refl term => exact OpenExpr.Same.refl term
  | more move _ tail => exact (ComputationWithFusion.sound move).trans tail

private def normalizeSides : OpenLines Γ carrier d → OpenLines Γ carrier d
  | .nil => .nil
  | .cons guard body tail => .cons guard body.normalizeWithFusion.normal (normalizeSides tail)

private theorem normalizeSides_sound : (sides : OpenLines Γ carrier d) → sides.Same (normalizeSides sides)
  | .nil => OpenLines.Same.refl _
  | .cons _ body tail =>
    OpenLines.Same.cons rfl (normalization_sound body.normalizeWithFusion.path) (normalizeSides_sound tail)

def normalizeOperands (source : Source Γ carrier d) : Source Γ carrier d :=
  ⟨source.cap.normalizeWithFusion.normal, normalizeSides source.sides⟩

theorem lexical_normalize (source : Source Γ carrier d) (env : Environment Γ d) (sub : CubeSub d e) :
    Option.Rel Prepared.Same (source.lexical env sub) (source.normalizeOperands.lexical env sub) :=
  lexical_congr (normalization_sound source.cap.normalizeWithFusion.path) (normalizeSides_sound source.sides) env sub

theorem execute_normalize (meaning : Interpretation carrier) (source : Source Γ carrier d)
    (env : Environment Γ d) (sub : CubeSub d e) :
    (source.normalizeOperands.execute meaning env sub).run = (source.execute meaning env sub).run :=
  (execute_congr meaning (first := source) (next := source.normalizeOperands)
    (normalization_sound source.cap.normalizeWithFusion.path) (normalizeSides_sound source.sides) env sub).symm

private theorem field_code {checked : CheckedTerm carrier d} {field : carrier.Field d}
    (found : checked.program.infer = some field) : field.code = checked.code := by
  have quoted := checked.accepted
  rw [checked.program.inferCode_exact, found, Option.map_some] at quoted
  exact Option.some.inj quoted

/-- The recompiled cap and guarded lines represent the pulled box
for any coded base, even if the canonical list of charts changes. -/
theorem lexical_pull_cover (source : Source Γ carrier d)
    (env : Environment Γ d) (sub : CubeSub d e) (probe : CubeSub e f)
    {target : Language} {over : CodedMap carrier.codes.language target}
    {base : target.Code (e+1)} {fields : Prepared carrier e}
    (read : source.lexical env sub = some fields) (ready : RawBox.Valid over (fields.rawFor base)) :
    ∃ pulled, source.lexical env (sub.thenDo probe) = some pulled ∧
      RawBox.CoverReplacement ((fields.rawFor base).reindex probe)
        (pulled.rawFor (target.rename base probe.lift)) := by
  unfold lexical at read
  obtain ⟨oldCap, oldCapRead, rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨oldSides, oldSidesRead, other⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨cap, oldField, rowFields⟩ := Option.bind_eq_some_iff.mp other
  obtain ⟨rows, oldRows, built⟩ := Option.map_eq_some_iff.mp rowFields
  subst fields
  have oldCodes : oldSides.inferCode = some rows.rows := by
    rw [Rows.inferCode_exact, oldRows, Option.map_some]
  obtain ⟨freshCap, foundCap, capMeaning⟩ :=
    (source.cap.instantiate env).elaborate_stable sub probe oldCapRead
  obtain ⟨freshSides, freshRows, foundSides, rowsCode, extent, matched⟩ :=
    (source.sides.instantiate env).elaborate_cover_stable sub probe oldSidesRead oldCodes
  obtain ⟨newCap, readCap, newCode⟩ := Option.map_eq_some_iff.mp
    (freshCap.program.inferCode_exact.symm.trans freshCap.accepted)
  obtain ⟨newSides, readSides, newRows⟩ := Option.map_eq_some_iff.mp
    ((Rows.inferCode_exact freshSides).symm.trans rowsCode)
  let old : Prepared carrier e := ⟨cap, rows⟩
  let fresh : Prepared carrier f := ⟨newCap, newSides⟩
  let newBase := target.rename base probe.lift
  let restricted := (old.rawFor base).reindex probe
  have valid : restricted.Valid over := ready.reindex probe
  let restrictedChecked := restricted.certify over ((restricted.check_iff over).mpr valid)
  have capEq : carrier.codes.denote restricted.cap = carrier.codes.denote (fresh.rawFor newBase).cap := by
    change carrier.codes.denote (carrier.codes.rename cap.code probe) = carrier.codes.denote newCap.code
    rw [carrier.codes.rename_denote, field_code oldField, newCode, capMeaning]
  have comparison : RawBox.CoverReplacement restricted (fresh.rawFor newBase) := by
    apply RawBox.CoverReplacement.of_matches (next := fresh.rawFor newBase) restrictedChecked rfl capEq
    · intro g map covered
      have oldExtent : ∃ row ∈ rows.rows, (Extent.formula row.guard).holds (probe.thenDo map) := by
        obtain ⟨row, listed, active⟩ := covered
        obtain ⟨prior, present, rfl⟩ := List.mem_map.mp listed
        refine ⟨prior, present, ?_⟩
        change (Extent.formula (prior.guard.subst probe)).holds map at active
        rwa [← Extent.formula_pull] at active
      change ∃ row ∈ newSides.rows, (Extent.formula row.guard).holds map
      rw [newRows]
      exact (extent map).mp oldExtent
    · intro g map row listed active
      have listedFresh : row ∈ freshRows := newRows ▸ listed
      obtain ⟨prior, occurs, exposed, equal⟩ := matched map row listedFresh active
      refine ⟨prior.reindex probe, List.mem_map.mpr ⟨prior, occurs, rfl⟩, ?_, ?_⟩
      · change (Extent.formula (prior.guard.subst probe)).holds map
        rwa [← Extent.formula_pull]
      · change carrier.restrict (carrier.codes.denote (carrier.codes.rename prior.line probe.lift)) map.lift = _
        rw [carrier.codes.rename_denote]
        exact (carrier.type.family.total.compose _ _ _).trans (by rwa [CubeSub.lift_compose])

  exact ⟨fresh, by simp [lexical, foundCap, foundSides, readCap, readSides, fresh], comparison⟩

theorem lexical_recheck (meaning : Interpretation carrier) (source : Source Γ carrier d)
    (env : Environment Γ d) (sub : CubeSub d e) (probe : CubeSub e f)
    {fields : Prepared carrier e} (read : source.lexical env sub = some fields) (ready : fields.check = true) :
    ∃ pulled, source.lexical env (sub.thenDo probe) = some pulled ∧
      ∃ checked : pulled.check = true, pulled.code meaning checked = (fields.code meaning ready).reindex (cubeMap probe) := by
  let over := terminalMap carrier.codes.language
  let oldBox := fields.certified ready
  let restricted := fields.raw.reindex probe
  have sourceValid : RawBox.Valid over (fields.rawFor ()) := (fields.raw.check_iff over).mp ready
  have valid : restricted.Valid over := sourceValid.reindex probe
  let restrictedChecked := restricted.certify over ((restricted.check_iff over).mpr valid)
  obtain ⟨fresh, freshRead, cover⟩ := source.lexical_pull_cover env sub probe read sourceValid
  have comparison : RawBox.CoverReplacement restricted fresh.raw := cover
  have newCheck : fresh.check = true :=
    (fresh.raw.check_iff over).mpr (comparison.valid restrictedChecked)
  refine ⟨fresh, freshRead, newCheck, ?_⟩
  unfold Prepared.code
  have pulledBox := CheckedRussellComposition.interpretedBox_reindex meaning oldBox probe restrictedChecked
  have boxEq := comparison.box_eq restrictedChecked (fresh.certified newCheck)
  have same : CheckedRussellComposition.interpretedBox meaning (fresh.certified newCheck) =
      (CheckedRussellComposition.interpretedBox meaning oldBox).pull probe :=
    (congrArg (fun box : Box over.map f => box.map (targetOver := universeProjection) meaning
      (fun _ => Unit.ext _ _)) boxEq.symm).trans pulledBox
  exact (universeKan.compose_equal same _ _).trans (universeKan.natural _ _ probe).symm

theorem execute_pull (meaning : Interpretation carrier) (source : Source Γ carrier d)
    (env : Environment Γ d) (sub : CubeSub d e) (probe : CubeSub e f)
    {code : RussellCode.{0} e} (accepted : (source.execute meaning env sub).run = some code) :
    (source.execute meaning env (sub.thenDo probe)).run = some (code.reindex (cubeMap probe)) := by
  rw [source.execute_lexical] at accepted ⊢
  obtain ⟨fields, read, found⟩ := Option.bind_eq_some_iff.mp accepted
  unfold Prepared.readCode at found
  split at found
  · rename_i ready
    have exactCode := Option.some.inj found
    obtain ⟨fresh, checked, accepted, same⟩ := source.lexical_recheck meaning env sub probe read ready
    rw [checked, Option.bind_some, Prepared.readCode, dite_eq_left accepted, same, exactCode]
  · contradiction

def cut {R : Type} (meaning : Interpretation carrier) (source : Source Γ carrier d)
    (env : Environment Γ d) (sub : CubeSub d e)
    (body : (code : RussellCode.{0} e) → FormationCompiler.Derivation (representable e) code →
      Process.{0,0} (Option R)) : Process.{0,1} (Option R) :=
  (source.execute meaning env sub).checkedBind fun code =>
    (body code (OpenRussellValue.formation code)).liftGraphs

theorem cut_beta {R : Type} (meaning : Interpretation carrier) (source : Source Γ carrier d)
    (env : Environment Γ d) (sub : CubeSub d e)
    (body : (code : RussellCode.{0} e) → FormationCompiler.Derivation (representable e) code →
      Process.{0,0} (Option R)) :
    (source.cut meaning env sub body).run =
      (source.execute meaning env sub).run.bind (fun code =>
        (body code (OpenRussellValue.formation code)).run) := by
  rw [Process.run_exact, cut, Process.result_checkedBind, Process.run_exact]
  cases seen : (source.execute meaning env sub).result with
  | none => rfl
  | some code => exact (Process.liftGraphs_result _).trans (Process.run_exact _).symm

end Source

namespace NumericTypes

open ComposedKanInference.Example (discreteFamily)

private abbrev numbers := discreteFamily Nat

private def meaning : Interpretation numbers :=
  (⟨Sigma.snd, fun _ _ => rfl⟩ : Map numbers.type.family.total PresheafNat.naturals).thenMap
    (PresheafNat.discreteMotive (fun n => Fin (n+1))).classify

private def environment (n : Nat) : Environment [numbers] 1 :=
  Environment.extend (Γ := []) (fun {_} name => nomatch name)
    (.ordinary (.given n) : Expr numbers 1)

private def variableCode : OpenExpr [numbers] numbers 1 :=
  .cut (.var .here) (.var .here)

/-- The ordinary argument selects the formed Russell type. The
carrier language remains the small language of numerals. -/
theorem selects_actual_fibre (n : Nat) :
    ∃ code : RussellCode.{0} 1,
      (OpenRussellValue.execute meaning variableCode (environment n) CubeSub.identity).run = some code ∧
        code.family.fibre (genericCube 1) = Fin (n+1) := by
  refine ⟨meaning.apply ⟨(), n⟩, ?_, rfl⟩
  rw [OpenRussellValue.execute_infer]
  rfl

private def guarded : Source [numbers] numbers 1 where
  cap := variableCode
  sides := .cons (.literal 0 true) (.var .here) .nil

private def visible : CubeSub 1 0 := fun _ => .top
private def hidden : CubeSub 1 0 := fun _ => .bottom

private def supplied := (guarded.lexical (environment 3) CubeSub.identity).get (by decide)

private theorem lexical_found : guarded.lexical (environment 3) CubeSub.identity = some supplied :=
  (Option.some_get (by decide)).symm

private theorem supplied_check : supplied.check = true := by decide

theorem guarded_actual :
    (guarded.execute meaning (environment 3) CubeSub.identity).run =
      some (supplied.code meaning supplied_check) := by
  rw [guarded.execute_lexical, lexical_found, Option.bind_some, Prepared.readCode, dite_eq_left supplied_check]

theorem guard_visible :
    ∃ code : RussellCode.{0} 0,
      (guarded.execute meaning (environment 3) visible).run = some code ∧
        code.family.fibre (genericCube 0) = Fin 4 := by
  let row := supplied.raw.rows.head (by decide)
  have listed : row ∈ supplied.raw.rows := List.head_mem (by decide)
  have active : (Extent.formula row.guard).holds visible :=
    (Extent.formula_holds _ _).mpr (by decide)
  have pulled := guarded.execute_pull meaning (environment 3) CubeSub.identity visible guarded_actual
  rw [cube_left_identity] at pulled
  rw [supplied.code_onRow meaning supplied_check row listed visible active] at pulled
  exact ⟨_, pulled, rfl⟩

theorem guard_hidden :
    (guarded.execute meaning (environment 3) hidden).run =
      some ((supplied.code meaning supplied_check).reindex (cubeMap hidden)) := by
  exact (cube_left_identity hidden) ▸
    guarded.execute_pull meaning (environment 3) CubeSub.identity hidden guarded_actual

#guard ((guarded.lexical (environment 3) visible).map (fun result => result.raw.rows.length)) == some 1
#guard ((guarded.lexical (environment 3) hidden).map (fun result => result.raw.rows.length)) == some 0

private def wrongSide : Source [numbers] numbers 1 :=
  ⟨variableCode, .cons (.literal 0 true) (.closed (.ordinary (.given 4))) .nil⟩

theorem incompatible_rejected : (wrongSide.execute meaning (environment 3) visible).run = none := by
  rw [wrongSide.execute_lexical]
  rfl

#guard ((wrongSide.lexical (environment 3) hidden).map Prepared.check) == some true

end NumericTypes
end NatCubical.Glue.Sections.OpenRussellComposition
