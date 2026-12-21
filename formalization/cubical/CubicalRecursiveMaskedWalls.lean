import CubicalMaskedWallCompilation
import CubicalComposedRecheckingCoherence

namespace NatCubical.Glue.Sections.ComposedKanInference.RecursiveMasks

open BoundSides (CubeSub Dimension Profile profileDimension)
open AnnotatedJudgementCheck (RawBox Row)
open MaskedWalls (Side)

variable {family : Family} {d : Nat}

def writtenRows : List (Side family d) → Rows family d
  | [] => .nil
  | side :: rest => .cons side.guard side.line (writtenRows rest)

mutual

/-- Translate in the current cube, splitting every written mask
before recursively translating its body. The body receives the entire
accumulated substitution, with the composition dimension still free. -/
def lower : {family : Family} → {d e : Nat} → Term family d → CubeSub d e → Term family e
  | _, _, _, .known field, sub => (Term.known field).reindex sub
  | family, _, _, .given code, sub => .given (family.codes.rename code sub)
  | _, _, _, .unary rule inside, sub => .unary rule (lower inside sub)
  | _, _, _, .binary rule left right, sub => .binary rule (lower left sub) (lower right sub)
  | family, _, _, .compose base cap sides, sub =>
    .compose (family.context.rename base sub.lift) (lower cap sub) (writtenRows (chartTerms sides sub))

def chartTerms : {family : Family} → {d e : Nat} → Rows family d → CubeSub d e → List (Side family e)
  | _, _, _, .nil, _ => []
  | _, _, _, .cons guard line rest, sub =>
    (FaceCharts.canonical (guard.subst sub)).map (fun chart =>
      ⟨profileDimension chart, lower line (sub.thenDo (GeneratedGuard.clampClause chart)).lift⟩) ++
      chartTerms rest sub

end

def inferAt (term : Term family d) (sub : CubeSub d e) : Option (family.Code e) :=
  (lower term sub).inferCode

def compileAt (term : Term family d) (sub : CubeSub d e) :
    Option (CheckedKanJudgement.AcceptedJudgement family.context.family family.type e) :=
  (lower term sub).compile

def normalizeAt (term : Term family d) (sub : CubeSub d e) : Option (Term family e) :=
  (lower term sub).cutNormal

theorem compileAt_accepted (term : Term family d) (sub : CubeSub d e) :
    (compileAt term sub).isSome = true ↔ (inferAt term sub).isSome = true :=
  (lower term sub).compile_accepted

theorem normalizeAt_exact (term : Term family d) (sub : CubeSub d e) {code : family.Code e}
    (accepted : inferAt term sub = some code) :
    normalizeAt term sub = some (.given code) ∧
    (lower term sub).CutSteps (.given code) ∧
    (Term.given code : Term family e).CutTerminal :=
  ⟨by simp [normalizeAt, Term.cutNormal, show (lower term sub).inferCode = some code from accepted],
    Term.cutNormal_reaches _ accepted, Term.cutAtom_terminal rfl⟩

def sourceSides : Rows family d → List (Side family d)
  | .nil => []
  | .cons guard line rest => ⟨guard, line⟩ :: sourceSides rest

theorem chartTerms_mem : (sides : Rows family d) → (sub : CubeSub d e) → (target : Side family e) →
    target ∈ chartTerms sides sub ↔
      ∃ source ∈ sourceSides sides, ∃ chart ∈ FaceCharts.canonical (source.guard.subst sub),
        target = ⟨profileDimension chart, lower source.line (sub.thenDo (GeneratedGuard.clampClause chart)).lift⟩
  | .nil, _, _ => by simp [chartTerms, sourceSides]
  | .cons guard line rest, sub, target => by
    rw [chartTerms, List.mem_append, chartTerms_mem rest sub target]
    simp [sourceSides, eq_comm]

theorem writtenRows_defined (sides : List (Side family d)) :
    (writtenRows sides).inferCode.isSome = true ↔
      ∀ side ∈ sides, side.line.inferCode.isSome = true := by
  induction sides with
  | nil => simp [writtenRows, Rows.inferCode]
  | cons head rest ih =>
    cases first : head.line.inferCode <;> cases next : (writtenRows rest).inferCode <;>
      simp [writtenRows, Rows.inferCode, first, next, ← ih]

theorem writtenRows_member {sides : List (Side family d)} {rows : List (Row family.codes.language d)}
    (found : (writtenRows sides).inferCode = some rows) (row : Row family.codes.language d) :
    row ∈ rows ↔ ∃ side ∈ sides, row.guard = side.guard ∧ side.line.inferCode = some row.line := by
  induction sides generalizing rows with
  | nil =>
    cases Option.some.inj found
    simp
  | cons head rest ih =>
    cases first : head.line.inferCode with
    | none => simp [writtenRows, Rows.inferCode, first] at found
    | some code =>
      cases next : (writtenRows rest).inferCode with
      | none => simp [writtenRows, Rows.inferCode, first, next] at found
      | some tail =>
        have hits : (⟨head.guard, code⟩ : Row family.codes.language d) :: tail = rows := by
          simpa [writtenRows, Rows.inferCode, first, next] using found
        subst rows
        cases row
        simp [ih next, first, eq_comm]

theorem all_charts_checked (sides : Rows family d) (sub : CubeSub d e) :
    (writtenRows (chartTerms sides sub)).inferCode.isSome = true ↔
      ∀ side ∈ sourceSides sides, ∀ chart ∈ FaceCharts.canonical (side.guard.subst sub),
        (inferAt side.line (sub.thenDo (GeneratedGuard.clampClause chart)).lift).isSome = true := by
  rw [writtenRows_defined]
  constructor
  · intro all side listed chart available
    let restricted : Side family e :=
      ⟨profileDimension chart, lower side.line (sub.thenDo (GeneratedGuard.clampClause chart)).lift⟩
    exact all restricted ((chartTerms_mem sides sub restricted).mpr ⟨side, listed, chart, available, rfl⟩)
  · intro all restricted listed
    obtain ⟨side, original, chart, available, rfl⟩ := (chartTerms_mem sides sub restricted).mp listed
    exact all side original chart available

theorem chartCodes_mem (sides : Rows family d) (sub : CubeSub d e)
    {rows : List (Row family.codes.language e)} (accepted : (writtenRows (chartTerms sides sub)).inferCode = some rows)
    (row : Row family.codes.language e) :
    row ∈ rows ↔ ∃ side ∈ sourceSides sides, ∃ chart ∈ FaceCharts.canonical (side.guard.subst sub),
      row.guard = profileDimension chart ∧
      inferAt side.line (sub.thenDo (GeneratedGuard.clampClause chart)).lift = some row.line := by
  rw [writtenRows_member accepted]
  constructor
  · rintro ⟨localSide, listed, guard, checked⟩
    obtain ⟨side, original, chart, available, rfl⟩ := (chartTerms_mem sides sub localSide).mp listed
    exact ⟨side, original, chart, available, guard, checked⟩
  · rintro ⟨side, original, chart, available, guard, checked⟩
    let localSide : Side family e :=
      ⟨profileDimension chart, lower side.line (sub.thenDo (GeneratedGuard.clampClause chart)).lift⟩
    exact ⟨localSide, (chartTerms_mem sides sub localSide).mpr ⟨side, original, chart, available, rfl⟩,
      guard, checked⟩

theorem chartCodes_extent (sides : Rows family d) (sub : CubeSub d e)
    {rows : List (Row family.codes.language e)} (accepted : (writtenRows (chartTerms sides sub)).inferCode = some rows)
    (next : CubeSub e f) :
    (∃ row ∈ rows, (Extent.formula row.guard).holds next) ↔
      ∃ side ∈ sourceSides sides, (Extent.formula side.guard).holds (sub.thenDo next) := by
  constructor
  · rintro ⟨row, listed, active⟩
    obtain ⟨side, original, chart, available, guard, _⟩ := (chartCodes_mem sides sub accepted row).mp listed
    refine ⟨side, original, ?_⟩
    rw [Extent.formula_holds, ← Dimension.subst_compose, ← Extent.formula_holds]
    exact (FaceCharts.covers_iff _ _).mpr ⟨chart, available, guard ▸ active⟩
  · rintro ⟨side, original, active⟩
    have onPull : (Extent.formula (side.guard.subst sub)).holds next := by
      rw [← Extent.formula_pull]
      exact active
    obtain ⟨chart, available, exposed⟩ := (FaceCharts.covers_iff _ _).mp onPull
    have all := (all_charts_checked sides sub).mp (by simp [accepted]) side original chart available
    cases ready : inferAt side.line (sub.thenDo (GeneratedGuard.clampClause chart)).lift with
    | none => simp [ready] at all
    | some line =>
      let row : Row family.codes.language e := ⟨profileDimension chart, line⟩
      exact ⟨row, (chartCodes_mem sides sub accepted row).mpr ⟨side, original, chart, available, rfl, ready⟩,
        exposed⟩

structure Composition (base : family.context.Code (d+1)) (cap : Term family d) (sides : Rows family d)
    (sub : CubeSub d e) (result : family.Code e) where
  capCode : family.Code e
  rows : List (Row family.codes.language e)
  capReady : inferAt cap sub = some capCode
  wallReady : (writtenRows (chartTerms sides sub)).inferCode = some rows
  valid : RawBox.Valid family.codes.projection ⟨family.context.rename base sub.lift, capCode, rows⟩
  exactCode : family.kernel.result ⟨family.context.rename base sub.lift, capCode, rows⟩ valid = result

theorem compose_exact (base : family.context.Code (d+1)) (cap : Term family d) (sides : Rows family d)
    (sub : CubeSub d e) (code : family.Code e) :
    inferAt (.compose base cap sides) sub = some code ↔ Nonempty (Composition base cap sides sub code) := by
  change (Term.compose (family.context.rename base sub.lift) (lower cap sub)
    (writtenRows (chartTerms sides sub))).inferCode = some code ↔ _
  constructor
  · intro accepted
    cases capReady : (lower cap sub).inferCode with
    | none => simp [Term.inferCode, capReady] at accepted
    | some capCode =>
      cases wallReady : (writtenRows (chartTerms sides sub)).inferCode with
      | none => simp [Term.inferCode, capReady, wallReady] at accepted
      | some rows =>
        let raw : RawBox family.codes.language family.context e :=
          ⟨family.context.rename base sub.lift, capCode, rows⟩
        by_cases checked : raw.check family.codes.projection = true
        · let valid := (raw.check_iff family.codes.projection).mp checked
          have codeEq : family.kernel.result raw valid = code := by
            simpa [Term.inferCode, capReady, wallReady, raw, checked, valid] using accepted
          exact ⟨⟨capCode, rows, capReady, wallReady, valid, codeEq⟩⟩
        · simp [Term.inferCode, capReady, wallReady, raw, checked] at accepted
  · rintro ⟨cert⟩
    let raw := (⟨family.context.rename base sub.lift, cert.capCode, cert.rows⟩ :
      RawBox family.codes.language family.context e)
    have checked := (raw.check_iff family.codes.projection).mpr cert.valid
    have capReady : (lower cap sub).inferCode = some cert.capCode := cert.capReady
    simpa [Term.inferCode, capReady, cert.wallReady, raw, checked] using cert.exactCode

namespace Composition

variable {base : family.context.Code (d+1)} {cap : Term family d} {sides : Rows family d}
  {sub : CubeSub d e} {code : family.Code e}

def raw (cert : Composition base cap sides sub code) : RawBox family.codes.language family.context e :=
  ⟨family.context.rename base sub.lift, cert.capCode, cert.rows⟩

def box (cert : Composition base cap sides sub code) :=
  cert.raw.certify family.codes.projection ((cert.raw.check_iff family.codes.projection).mpr cert.valid)

theorem value (cert : Composition base cap sides sub code) :
    family.codes.denote code = family.type.kan.compose cert.box.box cert.box.allowed :=
  (congrArg family.codes.denote cert.exactCode).symm.trans (family.kernel.result_exact cert.raw cert.valid)

theorem extent (cert : Composition base cap sides sub code) (next : CubeSub e f) :
    cert.box.box.extent.holds next ↔
      ∃ side ∈ sourceSides sides, (Extent.formula side.guard).holds (sub.thenDo next) :=
  (cert.box.extent_exact next).trans (chartCodes_extent sides sub cert.wallReady next)

theorem wall_at (cert : Composition base cap sides sub code) (next : CubeSub e f)
    (active : cert.box.box.extent.holds next) {side : Side family d} (listed : side ∈ sourceSides sides)
    {chart : Profile e} (chartIn : chart ∈ FaceCharts.canonical (side.guard.subst sub))
    (onChart : (Extent.formula (profileDimension chart)).holds next)
    {line : family.Code (e+1)}
    (ready : inferAt side.line (sub.thenDo (GeneratedGuard.clampClause chart)).lift = some line) :
    cert.box.box.side.value next active = family.restrict (family.codes.denote line) next.lift := by
  let row : Row family.codes.language e := ⟨profileDimension chart, line⟩
  exact cert.box.row_exact next active row
    ((chartCodes_mem sides sub cert.wallReady row).mpr ⟨side, listed, chart, chartIn, rfl, ready⟩)
    onChart

end Composition


private theorem chart_block_agrees (charts : List (Profile d))
    (left right : Profile d → Term family (d+1))
    (lineEq : ∀ chart, (left chart).SemanticShape (right chart))
    {first next : List (Side family d)}
    (rest : (writtenRows first).SemanticShape (writtenRows next)) :
    (writtenRows (charts.map (fun c => ⟨profileDimension c, left c⟩) ++ first)).SemanticShape
      (writtenRows (charts.map (fun c => ⟨profileDimension c, right c⟩) ++ next)) := by
  induction charts with
  | nil => exact rest
  | cons chart tail ih => exact .cons rfl (lineEq chart) ih

mutual

/-- Equivalent signed maps give the same canonical covers, even for a
term whose generic annotations have no successful inference. -/
theorem lower_equivalent : {family : Family} → {d e : Nat} → (term : Term family d) →
    {first next : CubeSub d e} → CubeEquivalent first next →
    (lower term first).SemanticShape (lower term next)
  | _, _, _, .given code, _, _, same => (Term.given code).reindex_equivalent same
  | _, _, _, .known field, _, _, same => (Term.known field).reindex_equivalent same
  | _, _, _, .unary rule inside, _, _, same => .unary rule (lower_equivalent inside same)
  | _, _, _, .binary rule left right, _, _, same =>
    .binary rule (lower_equivalent left same) (lower_equivalent right same)
  | family, _, _, .compose base cap sides, _, _, same =>
    .compose (by
      rw [family.context.rename_denote, family.context.rename_denote]
      exact family.context.family.congruent _ same.lift)
      (lower_equivalent cap same) (charts_equivalent sides same)

theorem charts_equivalent : {family : Family} → {d e : Nat} → (sides : Rows family d) →
    {first next : CubeSub d e} → CubeEquivalent first next →
    (writtenRows (chartTerms sides first)).SemanticShape (writtenRows (chartTerms sides next))
  | _, _, _, .nil, _, _, _ => .nil
  | _, _, _, .cons guard line tail, first, next, same => by
    have cover := (FaceCharts.canonical_eq_iff _ _).mpr (extent_formula_subst_equivalent guard same)
    rw [chartTerms, chartTerms, cover]
    exact chart_block_agrees _
      (fun chart => lower line (first.thenDo (GeneratedGuard.clampClause chart)).lift)
      (fun chart => lower line (next.thenDo (GeneratedGuard.clampClause chart)).lift)
      (fun chart => lower_equivalent line ((same.after (GeneratedGuard.clampClause chart)).lift))
      (charts_equivalent tail same)

end

theorem inferAt_equivalent (term : Term family d) {first next : CubeSub d e}
    (same : CubeEquivalent first next) :
    (inferAt term first).map family.codes.denote = (inferAt term next).map family.codes.denote :=
  (lower_equivalent term same).inferCode_eq


mutual

theorem lower_after_reindex : {family : Family} → {d e f : Nat} → (term : Term family d) →
    (first : CubeSub d e) → (next : CubeSub e f) →
    (lower (term.reindex first) next).SemanticShape (lower term (first.thenDo next))
  | _, _, _, _, .known field, first, next => (Term.known field).reindex_compose_shape first next
  | _, _, _, _, .given code, first, next => (Term.given code).reindex_compose_shape first next
  | _, _, _, _, .unary rule inside, first, next => .unary rule (lower_after_reindex inside first next)
  | _, _, _, _, .binary rule left right, first, next =>
    .binary rule (lower_after_reindex left first next) (lower_after_reindex right first next)
  | family, _, _, _, .compose base cap sides, first, next =>
    .compose (by
      change family.context.denote (family.context.rename (family.context.rename base first.lift) next.lift) =
        family.context.denote (family.context.rename base (first.thenDo next).lift)
      rw [family.context.rename_denote, family.context.rename_denote, family.context.rename_denote,
        family.context.family.compose, CubeSub.lift_compose])
      (lower_after_reindex cap first next) (charts_after_reindex sides first next)

theorem charts_after_reindex : {family : Family} → {d e f : Nat} → (sides : Rows family d) →
    (first : CubeSub d e) → (next : CubeSub e f) →
    (writtenRows (chartTerms (sides.reindex first) next)).SemanticShape
      (writtenRows (chartTerms sides (first.thenDo next)))
  | _, _, _, _, .nil, _, _ => .nil
  | _, _, _, _, .cons guard line tail, first, next => by
    rw [Rows.reindex, chartTerms, chartTerms, Dimension.subst_compose]
    exact chart_block_agrees _
      (fun chart => lower (line.reindex first.lift) (next.thenDo (GeneratedGuard.clampClause chart)).lift)
      (fun chart => lower line ((first.thenDo next).thenDo (GeneratedGuard.clampClause chart)).lift)
      (fun chart => by
        have agrees := lower_after_reindex line first.lift (next.thenDo (GeneratedGuard.clampClause chart)).lift
        rw [CubeSub.lift_compose, ← cube_compose] at agrees
        exact agrees)
      (charts_after_reindex tail first next)

end

theorem inferAt_after_reindex (term : Term family d) (first : CubeSub d e) (next : CubeSub e f) :
    (inferAt (term.reindex first) next).map family.codes.denote =
      (inferAt term (first.thenDo next)).map family.codes.denote :=
  (lower_after_reindex term first next).inferCode_eq


namespace Example

noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

open AnnotatedJudgementCheck (terminalLanguage)
open VertexLabelKernel (Vertex)

private abbrev labels : Family :=
  ⟨terminalLanguage, VertexLabelKernel.family Bool, .given (VertexLabelKernel.family Bool),
    VertexLabelKernel.codes Bool, VertexLabelKernel.kernel Bool⟩

private def deepSide (v : Vertex 5) : Bool :=
  if v 0 then v 1 && v 2 && v 3 && v 4 else !v 4

private def deep : Term labels 4 :=
  .compose () (.given (fun _ => false)) (.cons .top (.given deepSide) .nil)

private def middle : Term labels 3 :=
  .compose () (.given (fun _ => false)) (.cons (.literal 2 true) deep .nil)

private def written : Term labels 2 :=
  .compose () (.given (fun _ => false)) (.cons (.literal 0 true) middle .nil)

private def shallow : MaskedWalls.Source labels 2 :=
  ⟨(), .given (fun _ => false), [⟨.literal 0 true, middle⟩]⟩

theorem one_level_rejected :
    written.inferCode.isNone = true ∧ shallow.inferCode.isNone = true :=
  ⟨rfl, rfl⟩

private def result := inferAt written CubeSub.identity

theorem nested_chart_values :
    result.map (fun code => code (fun _ => false)) = some false ∧
    result.map (fun code => code (fun k => k.val == 0)) = some false ∧
    result.map (fun code => code (fun k => k.val == 1)) = some false ∧
    result.map (fun code => code (fun _ => true)) = some true :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem recursive_compiled : (compileAt written CubeSub.identity).isSome = true :=
  (compileAt_accepted written _).mpr rfl

private def reflected : CubeSub 2 2 := fun i => .literal i (i.val != 0)

theorem reflected_chart_values :
    (inferAt written reflected).map (fun code => code (fun k => k.val == 1)) = some true ∧
    (inferAt written reflected).map (fun code => code (fun _ => true)) = some false :=
  ⟨rfl, rfl⟩

end
end Example
end NatCubical.Glue.Sections.ComposedKanInference.RecursiveMasks
