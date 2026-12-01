import CubicalComposedFaceReduction
import CubicalCanonicalFaceCharts
import CubicalVertexLabelKernel

namespace NatCubical.Glue.Sections.ComposedKanInference

open AnnotatedJudgementCheck (Row)
open BoundSides (CubeSub Dimension)
open RecursiveKanJudgements (rowObservations)

variable {family : Family}

private theorem findIndex_congr {n m : Nat} (lengthEq : n = m) (left : Fin n → Bool)
    (right : Fin m → Bool) (tests : ∀ i, left i = right (i.cast lengthEq)) :
    ((List.finRange n).find? left).map Fin.val = ((List.finRange m).find? right).map Fin.val := by
  subst m
  have predicates : left = right := funext tests
  rw [predicates]

/-- Rescanning the independently inferred pulled rows selects the same
written position as scanning directly along the composite substitution.
The selected position may differ from the one on the first chart. -/
theorem activeRow_reindex_position {rows : family.codes.RowFields d}
    {pulled : family.codes.RowFields e} (first : CubeSub d e) (next : CubeSub e f)
    (observed : rowObservations family.codes (rows.rows.map (fun row => row.reindex first)) =
      rowObservations family.codes pulled.rows) :
    (activeRow rows (first.thenDo next)).map Fin.val = (activeRow pulled next).map Fin.val := by
  have guards : rows.rows.map (fun row => row.guard.subst first) = pulled.rows.map Row.guard := by
    have projected := congrArg (List.map (fun value : Dimension e × family.At (e+1) => value.1)) observed
    simpa only [rowObservations, List.map_map, Function.comp_def, Row.reindex] using projected
  have lengthEq : rows.rows.length = pulled.rows.length := by
    simpa only [List.length_map] using congrArg List.length guards
  unfold activeRow
  apply findIndex_congr lengthEq
  intro i
  have bounded : i.val < (rows.rows.map (fun row => row.guard.subst first)).length := by
    simpa only [List.length_map] using i.isLt
  have guardEq : (rows.rows.get i).guard.subst first = (pulled.rows.get (i.cast lengthEq)).guard := by
    simpa only [List.getElem_map, List.get_eq_getElem, Fin.val_cast] using List.getElem_of_eq guards bounded
  rw [← Dimension.subst_compose, guardEq]

/-- The selected written position is invariant under the semantic
equivalence of signed representatives. -/
theorem activeRow_congruent (rows : family.codes.RowFields d)
    {first next : CubeSub d e} (same : CubeEquivalent first next) :
    activeRow rows first = activeRow rows next := by
  unfold activeRow
  congr 1
  funext i
  let face := (rows.rows.get i).guard
  change (((face.subst first).erase).holds []) = (((face.subst next).erase).holds [])
  apply Bool.eq_iff_iff.mpr
  exact (Extent.formula_holds face first).symm.trans
    (((Extent.formula face).congruent same).trans (Extent.formula_holds face next))

/-- Recover the result directly over an accepted source member. -/
theorem Term.reduceOnFace_exact_of_infer (term : Term family d) (sub : CubeSub d e)
    {source : family.Field d} (accepted : term.infer = some source)
    {reduced : Term family e} (step : term.reduceOnFace sub = some reduced) :
    ∃ field, reduced.infer = some field ∧
      family.codes.denote field.code = family.restrict (family.codes.denote source.code) sub := by
  obtain ⟨pulled, pulledReady, pulledValue⟩ := term.infer_reindex sub accepted
  obtain ⟨checked, reduct, checkedReady, reductReady, reductValue⟩ := term.reduceOnFace_sound sub step
  have same := Option.some.inj (checkedReady.symm.trans pulledReady)
  subst checked
  exact ⟨reduct, reductReady, reductValue.trans pulledValue⟩

/-- Boundary reduction persists under further signed specialization.
Restricting the first reduct, rescanning the pulled term, and directly
scanning along the composite all check and give the same actual member. -/
theorem Term.reduceOnFace_reindex (base : family.context.Code (d+1)) (cap : Term family d)
    (sides : Rows family d) {source : family.Field d}
    (accepted : (Term.compose base cap sides).infer = some source)
    {rows : family.codes.RowFields d} (sidesReady : sides.infer = some rows)
    (first : CubeSub d e) (next : CubeSub e f) {reduced : Term family e}
    (step : (Term.compose base cap sides).reduceOnFace first = some reduced) :
    ∃ direct staged : Term family f,
      (Term.compose base cap sides).reduceOnFace (first.thenDo next) = some direct ∧
      ((Term.compose base cap sides).reindex first).reduceOnFace next = some staged ∧
      ∃ residualField directField stagedField,
        (reduced.reindex next).infer = some residualField ∧
        direct.infer = some directField ∧ staged.infer = some stagedField ∧
        family.codes.denote directField.code = family.codes.denote residualField.code ∧
        family.codes.denote stagedField.code = family.codes.denote residualField.code := by
  cases firstSelected : activeRow rows first with
  | none => simp [reduceOnFace, accepted, sidesReady, firstSelected] at step
  | some firstIndex =>
    have activeFirst := activeRow_sound rows first firstSelected
    have activeNext := (Extent.formula _).stable activeFirst next
    obtain ⟨directIndex, directPicked⟩ := activeRow_complete rows _ firstIndex activeNext
    obtain ⟨pulled, pulledReady, pulledValue⟩ := Term.infer_reindex _ first accepted
    obtain ⟨pulledRows, pulledRowsReady, observations⟩ := Rows.infer_reindex sides first sidesReady
    have equalPositions := activeRow_reindex_position first next observations
    rw [directPicked] at equalPositions
    cases stagedPicked : activeRow pulledRows next with
    | none => simp [stagedPicked] at equalPositions
    | some stagedIndex =>
      let direct := upperRow rows directIndex (first.thenDo next)
      let staged := upperRow pulledRows stagedIndex next
      have directStep : (Term.compose base cap sides).reduceOnFace (first.thenDo next) = some direct := by
        simp [reduceOnFace, accepted, sidesReady, directPicked, direct]
      have stagedStep : ((Term.compose base cap sides).reindex first).reduceOnFace next = some staged := by
        have stagedReady :
            (Term.compose (family.context.rename base first.lift) (cap.reindex first) (sides.reindex first)).infer =
              some pulled := pulledReady
        change Term.reduceOnFace next
          (Term.compose (family.context.rename base first.lift) (cap.reindex first) (sides.reindex first)) = some staged
        simp [reduceOnFace, stagedReady, pulledRowsReady, stagedPicked, staged]
      obtain ⟨firstField, firstReady, firstValue⟩ := Term.reduceOnFace_exact_of_infer _ first accepted step
      obtain ⟨residual, residualReady, residualValue⟩ := Term.infer_reindex reduced next firstReady
      obtain ⟨directField, directReady, directValue⟩ := Term.reduceOnFace_exact_of_infer _ _ accepted directStep
      obtain ⟨stagedField, stagedReady, stagedValue⟩ := Term.reduceOnFace_exact_of_infer _ next pulledReady stagedStep
      refine ⟨direct, staged, directStep, stagedStep, residual, directField, stagedField,
        residualReady, directReady, stagedReady, ?_, ?_⟩
      · rw [directValue, residualValue, firstValue]
        exact (family.type.family.total.compose (family.codes.denote source.code) first next).symm
      · rw [stagedValue, residualValue, firstValue, pulledValue]

/-- Every inclusion-minimal chart exposing a written row supports
boundary reduction, as do all signed maps into that chart. -/
theorem Term.reduceOnFace_canonical_chart (base : family.context.Code (d+1))
    (cap : Term family d) (sides : Rows family d) {source : family.Field d}
    (accepted : (Term.compose base cap sides).infer = some source)
    {rows : family.codes.RowFields d} (sidesReady : sides.infer = some rows)
    (index : Fin rows.rows.length) {chart : BoundSides.Profile d}
    (listed : chart ∈ FaceCharts.canonical (rows.rows.get index).guard) (next : CubeSub d e) :
    ∃ reduced, (Term.compose base cap sides).reduceOnFace
      ((GeneratedGuard.clampClause chart).thenDo next) = some reduced := by
  have active := (Extent.formula _).stable (FaceCharts.canonical_active listed) next
  exact Term.reduceOnFace_complete base cap sides accepted sidesReady _ index active

end NatCubical.Glue.Sections.ComposedKanInference

namespace NatCubical.Glue.Sections.ComposedKanInference.FaceReindexExample

open BoundSides (CubeSub)
open VertexLabelKernel (codes family kernel)
open AnnotatedJudgementCheck (terminalLanguage)

noncomputable section

private abbrev labels : Family :=
  ⟨terminalLanguage, family Bool, .given (family Bool), codes Bool, kernel Bool⟩

private def rows : Rows labels 1 :=
  .cons (.literal 0 true) (.compose () (.given (fun v => v 1 || v 0)) .nil)
    (.cons .top (.given (fun v => v 1)) .nil)

private def source : Term labels 1 := .compose () (.given (fun v => v 0)) rows

private def reverse : CubeSub 1 1 := fun i => .literal i false
private def endpoint : CubeSub 1 0 := fun _ => .bottom

private def checkedRows : labels.codes.RowFields 1 := rows.infer.get (by rfl)
private def pulledRows : labels.codes.RowFields 1 := (rows.reindex reverse).infer.get (by rfl)

/-- The default second wall owns the reversed generic chart. The first
wall takes over at the new lower endpoint, which is the original upper endpoint. -/
theorem reselected_row :
    (activeRow checkedRows reverse).map Fin.val = some 1 ∧
    (activeRow checkedRows (reverse.thenDo endpoint)).map Fin.val = some 0 ∧
    (activeRow pulledRows endpoint).map Fin.val = some 0 :=
  ⟨rfl, rfl, rfl⟩

private def initialReduction : Term labels 1 :=
  (source.reduceOnFace reverse).get (by rfl)

private def observe (term : Term labels 0) : Option Bool :=
  term.inferCode.map (fun table => table Fin.elim0)

/-- The three checked routes realize the same nonconstant composite
at the endpoint, while the proof-relevant row derivations differ. -/
theorem reselected_value :
    observe (initialReduction.reindex endpoint) = some true ∧
    (source.reduceOnFace (reverse.thenDo endpoint)).map observe = some (some true) ∧
    ((source.reindex reverse).reduceOnFace endpoint).map observe = some (some true) :=
  ⟨rfl, rfl, rfl⟩

end
end NatCubical.Glue.Sections.ComposedKanInference.FaceReindexExample
