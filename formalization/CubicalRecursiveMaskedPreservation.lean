import CubicalRecursiveMaskedWalls
import CubicalOpenBoxCoverReplacement

namespace NatCubical.Glue.Sections.ComposedKanInference.RecursiveMasks

open BoundSides (CubeSub Dimension Profile profileDimension)
open AnnotatedJudgementCheck (RawBox Row)
open MaskedWalls (Side)

variable {family : Family} {d : Nat}

private theorem written_sourceSides : (sides : Rows family d) → writtenRows (sourceSides sides) = sides
  | .nil => rfl
  | .cons guard line rest => by simp [writtenRows, sourceSides, written_sourceSides rest]

private theorem original_member (sides : Rows family d) {rows : List (Row family.codes.language d)}
    (ready : sides.inferCode = some rows) (row : Row family.codes.language d) :
    row ∈ rows ↔ ∃ side ∈ sourceSides sides, row.guard = side.guard ∧
      side.line.inferCode = some row.line :=
  writtenRows_member (by rwa [written_sourceSides]) row

theorem listed_size : (sides : Rows family d) → {side : Side family d} →
    side ∈ sourceSides sides → sizeOf side.line < sizeOf sides
  | .nil, _, listed => by simp [sourceSides] at listed
  | .cons guard line tail, side, listed => by
    rw [sourceSides, List.mem_cons] at listed
    rcases listed with same | inTail
    · subst side
      change sizeOf line < sizeOf (Rows.cons guard line tail)
      rw [Rows.cons.sizeOf_spec]
      omega
    · have smaller := listed_size tail inTail
      rw [Rows.cons.sizeOf_spec]
      omega

private theorem original_line_code (sides : Rows family d) {rows : List (Row family.codes.language d)}
    (ready : sides.inferCode = some rows) {side : Side family d} (listed : side ∈ sourceSides sides) :
    ∃ code, side.line.inferCode = some code := by
  apply Option.isSome_iff_exists.mp
  apply (writtenRows_defined _).mp _ side listed
  rw [written_sourceSides, ready]
  rfl

private theorem ordinary_extent (sides : Rows family d) {rows : List (Row family.codes.language d)}
    (ready : sides.inferCode = some rows) (sub : CubeSub d e) :
    (∃ row ∈ rows, (Extent.formula row.guard).holds sub) ↔
      ∃ side ∈ sourceSides sides, (Extent.formula side.guard).holds sub := by
  constructor
  · rintro ⟨row, listed, onRow⟩
    obtain ⟨side, inSource, guard, _⟩ := (original_member sides ready row).mp listed
    exact ⟨side, inSource, guard ▸ onRow⟩
  · rintro ⟨side, listed, onSide⟩
    obtain ⟨code, read⟩ := original_line_code sides ready listed
    exact ⟨⟨side.guard, code⟩, (original_member sides ready _).mpr ⟨side, listed, rfl, read⟩, onSide⟩

theorem raw_covered_pull (raw : RawBox family.codes.language family.context d)
    (sub : CubeSub d e) (probe : CubeSub e f) :
    (raw.reindex sub).Covered probe ↔ raw.Covered (sub.thenDo probe) := by
  constructor
  · rintro ⟨row, listed, active⟩
    obtain ⟨original, found, rfl⟩ := List.mem_map.mp listed
    change (Extent.formula (original.guard.subst sub)).holds probe at active
    rw [← Extent.formula_pull] at active
    exact ⟨original, found, active⟩
  · rintro ⟨original, listed, active⟩
    refine ⟨original.reindex sub, List.mem_map.mpr ⟨original, listed, rfl⟩, ?_⟩
    change (Extent.formula (original.guard.subst sub)).holds probe
    rw [← Extent.formula_pull]
    exact active

theorem restrict_chart (member : family.At (d+1)) (sub : CubeSub d e)
    (chart : Profile e) (probe : CubeSub e f)
    (active : (Extent.formula (profileDimension chart)).holds probe) :
    family.restrict (family.restrict member (sub.thenDo (GeneratedGuard.clampClause chart)).lift)
        probe.lift =
      family.restrict (family.restrict member sub.lift) probe.lift := by
  obtain ⟨chosen, inChart, _, factors⟩ := GeneratedGuard.selectClause _ probe active
  rw [FaceCharts.chart_clauses, List.mem_singleton] at inChart
  subst chosen
  change family.type.family.total.restrict
      (family.type.family.total.restrict member (sub.thenDo (GeneratedGuard.clampClause chart)).lift) probe.lift =
    family.type.family.total.restrict (family.type.family.total.restrict member sub.lift) probe.lift
  rw [family.type.family.total.compose, family.type.family.total.compose,
    CubeSub.lift_compose, CubeSub.lift_compose, cube_compose]
  exact family.type.family.total.congruent member (factors.before sub).lift

private theorem preserved_from_shape {term : Term family d} (sub : CubeSub d e)
    {code : family.Code d} (checked : term.inferCode = some code)
    (relation : (lower term sub).SemanticShape (term.reindex sub)) :
    ∃ result, inferAt term sub = some result ∧
      family.codes.denote result = family.restrict (family.codes.denote code) sub := by
  obtain ⟨pulled, newRead, value⟩ := term.inferCode_reindex sub checked
  have equal := relation.inferCode_eq
  rw [newRead, Option.map_some] at equal
  obtain ⟨result, found, correct⟩ := Option.map_eq_some_iff.mp equal
  exact ⟨result, found, correct.trans value⟩

private theorem operand_shape {term : Term family d} (sub : CubeSub d e)
    {code : family.Code d} (original : term.inferCode = some code)
    (newResult : ∃ result, inferAt term sub = some result ∧
      family.codes.denote result = family.restrict (family.codes.denote code) sub) :
    (lower term sub).SemanticShape (term.reindex sub) := by
  obtain ⟨result, found, value⟩ := newResult
  obtain ⟨pulled, checked, ordinary⟩ := term.inferCode_reindex sub original
  apply Term.SemanticShape.interpreted
  change (inferAt term sub).map family.codes.denote = _
  rw [found, checked, Option.map_some, Option.map_some, value, ordinary]

/-- When ordinary inference already checks a term, recursive mask
compilation checks it in every signed cube and returns exactly the
restricted original member. Splitting a side reconstructs the very
same pulled open box before taking its chosen composite. -/
theorem inferAt_preserves : {family : Family} → {d e : Nat} → (term : Term family d) →
    (sub : CubeSub d e) → {code : family.Code d} → term.inferCode = some code →
    ∃ result, inferAt term sub = some result ∧
      family.codes.denote result = family.restrict (family.codes.denote code) sub
  | _, _, _, .given value, sub, _, checked => (Term.given value).inferCode_reindex sub checked
  | _, _, _, .known field, sub, _, checked => (Term.known field).inferCode_reindex sub checked
  | _, _, _, .unary rule operand, sub, _, checked => by
    cases ready : operand.inferCode with
    | none => simp [Term.inferCode, ready] at checked
    | some value =>
      exact preserved_from_shape sub checked
        (.unary rule (operand_shape sub ready (inferAt_preserves operand sub ready)))
  | _, _, _, .binary rule left right, sub, _, checked => by
    cases first : left.inferCode with
    | none => simp [Term.inferCode, first] at checked
    | some leftCode =>
      cases second : right.inferCode with
      | none => simp [Term.inferCode, first, second] at checked
      | some rightCode =>
        exact preserved_from_shape sub checked
          (.binary rule (operand_shape sub first (inferAt_preserves left sub first))
            (operand_shape sub second (inferAt_preserves right sub second)))
  | family, _, e, .compose base cap sides, sub, code, checked => by
    cases capRead : cap.inferCode with
    | none => simp [Term.inferCode, capRead] at checked
    | some capCode =>
      cases rowsRead : sides.inferCode with
      | none => simp [Term.inferCode, capRead, rowsRead] at checked
      | some rows =>
        let raw : RawBox family.codes.language family.context _ := ⟨base, capCode, rows⟩
        by_cases check : raw.check family.codes.projection = true
        · let valid := (raw.check_iff family.codes.projection).mp check
          have output : family.kernel.result raw valid = code := by
            simpa [Term.inferCode, capRead, rowsRead, raw, check, valid] using checked
          obtain ⟨preparedCap, readyCap, capValue⟩ := inferAt_preserves cap sub capRead
          have lineResult (side : Side family _) (listed : side ∈ sourceSides sides)
              (chart : Profile e) {line : family.Code _} (ready : side.line.inferCode = some line) :
              ∃ result, inferAt side.line (sub.thenDo (GeneratedGuard.clampClause chart)).lift = some result ∧
                family.codes.denote result =
                  family.restrict (family.codes.denote line) (sub.thenDo (GeneratedGuard.clampClause chart)).lift := by
            have smaller := listed_size sides listed
            exact inferAt_preserves side.line (sub.thenDo (GeneratedGuard.clampClause chart)).lift ready
          have all :
              (writtenRows (chartTerms sides sub)).inferCode.isSome = true := by
            apply (all_charts_checked sides sub).mpr
            intro side listed chart available
            obtain ⟨lineCode, ready⟩ := original_line_code sides rowsRead listed
            obtain ⟨result, found, _⟩ := lineResult side listed chart ready
            simp [found]
          obtain ⟨preparedRows, readyRows⟩ := Option.isSome_iff_exists.mp all
          let pulled := raw.reindex sub
          let old := raw.certify family.codes.projection check
          let before := pulled.certify family.codes.projection
            ((pulled.check_iff family.codes.projection).mpr (valid.reindex sub))
          let new : RawBox family.codes.language family.context e :=
            ⟨family.context.rename base sub.lift, preparedCap, preparedRows⟩
          have coverage {f : Nat} (probe : CubeSub e f) : pulled.Covered probe → new.Covered probe :=
            fun active => (chartCodes_extent sides sub readyRows probe).mpr
              ((ordinary_extent sides rowsRead (sub.thenDo probe)).mp ((raw_covered_pull raw sub probe).mp active))
          have matchingRows {f : Nat} (probe : CubeSub e f) (row : Row family.codes.language e) (listed : row ∈ new.rows)
              (active : (Extent.formula row.guard).holds probe) :
              ∃ previous ∈ pulled.rows, (Extent.formula previous.guard).holds probe ∧
                RawBox.rowAt previous probe = RawBox.rowAt row probe := by
            obtain ⟨side, original, chart, available, guard, chartRead⟩ :=
              (chartCodes_mem sides sub readyRows row).mp listed
            obtain ⟨oldLine, oldRead⟩ := original_line_code sides rowsRead original
            let previous : Row family.codes.language _ := ⟨side.guard, oldLine⟩
            have previousListed := (original_member sides rowsRead previous).mpr ⟨side, original, rfl, oldRead⟩
            have onChart : (Extent.formula (profileDimension chart)).holds probe := guard ▸ active
            have oldActive := (FaceCharts.covers_iff (side.guard.subst sub) probe).mpr ⟨chart, available, onChart⟩
            obtain ⟨newLine, readyLine, meaning⟩ := lineResult side original chart oldRead
            have selected := Option.some.inj (chartRead.symm.trans readyLine)
            subst newLine
            refine ⟨previous.reindex sub, List.mem_map.mpr ⟨previous, previousListed, rfl⟩, oldActive, ?_⟩
            change family.restrict (family.codes.denote (family.codes.rename oldLine sub.lift)) probe.lift =
              family.restrict (family.codes.denote row.line) probe.lift
            rw [family.codes.rename_denote, meaning]
            exact (restrict_chart (family.codes.denote oldLine) sub chart probe onChart).symm
          have capEq : family.codes.denote pulled.cap = family.codes.denote new.cap :=
            (family.codes.rename_denote capCode sub).trans capValue.symm
          let compare := RawBox.CoverReplacement.of_matches (next := new) before rfl capEq coverage matchingRows
          let newValid := compare.valid before
          let compiled := new.certify family.codes.projection ((new.check_iff family.codes.projection).mpr newValid)
          let result := family.kernel.result new newValid
          have newAccepted := (compose_exact base cap sides sub result).mpr
            ⟨⟨preparedCap, preparedRows, readyCap, readyRows, newValid, rfl⟩⟩
          have sameBox : old.box.pull sub = compiled.box :=
            (old.reindex_box sub before).symm.trans (compare.box_eq before compiled)
          refine ⟨result, newAccepted, ?_⟩
          calc
            family.codes.denote result = family.type.kan.compose compiled.box compiled.allowed :=
              family.kernel.result_exact new newValid
            _ = family.type.kan.compose (old.box.pull sub) (Cofibrations.original.pull old.allowed sub) :=
              family.type.kan.compose_equal sameBox.symm _ _
            _ = family.restrict (family.type.kan.compose old.box old.allowed) sub :=
              (family.type.kan.natural old.box old.allowed sub).symm
            _ = family.restrict (family.codes.denote code) sub := by
              rw [← family.kernel.result_exact raw valid, output]
        · simp [Term.inferCode, capRead, rowsRead, raw, check] at checked
termination_by _family _d _e term => sizeOf term
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- Ordinary inference at a specialized cube already suffices. No
ordinary inference at the unpulled source cube is needed. -/
theorem inferAt_preserves_recheck (term : Term family d) (sub : CubeSub d e) {code : family.Code e}
    (checked : (term.reindex sub).inferCode = some code) :
    ∃ result, inferAt term sub = some result ∧ family.codes.denote result = family.codes.denote code := by
  obtain ⟨result, read, member⟩ := inferAt_preserves (term.reindex sub) CubeSub.identity checked
  have agreement := inferAt_after_reindex term sub CubeSub.identity
  rw [cube_right_identity, read, Option.map_some] at agreement
  obtain ⟨translated, found, equal⟩ := Option.map_eq_some_iff.mp agreement.symm
  exact ⟨translated, found, equal.trans (member.trans (family.type.family.total.identity _))⟩

namespace Example

open ComposedKanInference.Example (discreteFamily)

private abbrev numerals := discreteFamily Nat

private def covered : Term numerals 2 :=
  .compose () (.given 7) (.cons (.join (.literal 0 true) (.literal 1 true)) (.given 7) .nil)

private def reversal : CubeSub 2 2 := fun i => .literal i (i.val != 0)

#guard (covered.inferCode : Option Nat) == some 7
#guard (inferAt covered reversal : Option Nat) == some 7

private def rejected : Term numerals 1 :=
  .compose () (.given 7) (.cons (.literal 0 true) (.given 8) .nil)

private def endpoint : CubeSub 1 0 := fun _ => .bottom

#guard rejected.inferCode.isNone
#guard ((rejected.reindex endpoint).inferCode : Option Nat) == some 7
#guard (inferAt rejected endpoint : Option Nat) == some 7

end Example

end NatCubical.Glue.Sections.ComposedKanInference.RecursiveMasks
