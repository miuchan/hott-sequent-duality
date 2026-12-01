import CubicalComposedKanInference

namespace NatCubical.Glue.Sections.RecursiveKanJudgements

open AnnotatedJudgementCheck (Language RawBox Row)
open BoundSides (CubeSub)
open ScheduledRussellProducts (Small)

variable {target : Language} {type : Small target.family} {codes : Codes target type}

/-- Restriction retains the actual compiled subderivation and renames its code. -/
def Codes.Field.restrict (field : codes.Field d) (sub : CubeSub d e) : codes.Field e :=
  ⟨codes.rename field.code sub, (codes.rename_denote field.code sub).symm ▸ field.derive.restricted sub⟩

def Codes.RowFields.atRow (rows : codes.RowFields d) (index : Fin rows.rows.length) : codes.Field (d+1) :=
  ⟨(rows.rows.get index).line, rows.derive index⟩

theorem Kernel.finish_onRow (kernel : Kernel codes)
    (base : target.Code (d+1)) (cap : codes.Field d) (rows : codes.RowFields d)
    (valid : RawBox.Valid codes.projection ⟨base, cap.code, rows.rows⟩) (sub : CubeSub d e)
    (index : Fin rows.rows.length) (active : (Extent.formula (rows.rows.get index).guard).holds sub) :
    type.family.total.restrict (codes.denote (kernel.finish base cap rows valid).code) sub =
      codes.denote (((rows.atRow index).restrict sub.lift).restrict (CubeSub.close true)).code := by
  let raw : RawBox codes.language target d := ⟨base, cap.code, rows.rows⟩
  let checked := raw.certify codes.projection ((raw.check_iff codes.projection).mpr valid)
  let row := rows.rows.get index
  have listed : row ∈ raw.rows := List.get_mem ..
  have full := (checked.extent_exact sub).mpr ⟨row, listed, active⟩
  calc
    _ = type.family.total.restrict (type.kan.compose checked.box checked.allowed) sub :=
      congrArg (fun member => type.family.total.restrict member sub) (kernel.finish_value base cap rows valid)
    _ = (checked.box.side.endpoint true).value sub full := type.kan.onSide checked.box checked.allowed sub full
    _ = type.family.total.restrict (type.family.total.restrict (codes.denote row.line) sub.lift) (CubeSub.close true) :=
      congrArg (fun line => type.family.total.restrict line (CubeSub.close true))
        (checked.row_exact sub full row listed active)
    _ = _ := by
      change _ = codes.denote (codes.rename (codes.rename row.line sub.lift) (CubeSub.close true))
      rw [codes.rename_denote, codes.rename_denote]

end NatCubical.Glue.Sections.RecursiveKanJudgements

namespace NatCubical.Glue.Sections.ComposedKanInference

open AnnotatedJudgementCheck (RawBox)
open BoundSides (CubeSub)
open RecursiveKanJudgements (Codes)

variable {family : Family}

/-- On a signed chart that exposes a written row, replace the outer
composition by the restricted upper endpoint of that row's checked
derivation. The retained derivation can contain rules at other families. -/
def upperRow (rows : family.codes.RowFields d) (index : Fin rows.rows.length)
    (sub : CubeSub d e) : Term family e :=
  .known (((rows.atRow index).restrict sub.lift).restrict (CubeSub.close true))

theorem Term.infer_onRow (base : family.context.Code (d+1)) (cap : Term family d) (sides : Rows family d)
    {field : family.Field d} (accepted : (Term.compose base cap sides).infer = some field)
    {rows : family.codes.RowFields d} (sidesAccepted : sides.infer = some rows)
    (sub : CubeSub d e) (index : Fin rows.rows.length)
    (active : (Extent.formula (rows.rows.get index).guard).holds sub) :
    ∃ reduct,
      (upperRow rows index sub).infer = some reduct ∧
      family.codes.denote reduct.code = family.restrict (family.codes.denote field.code) sub := by
  cases capAccepted : cap.infer with
  | none => simp [infer, capAccepted] at accepted
  | some checkedCap =>
    let raw : RawBox family.codes.language family.context d := ⟨base, checkedCap.code, rows.rows⟩
    by_cases checked : raw.check family.codes.projection = true
    · have valid := (raw.check_iff family.codes.projection).mp checked
      have chosen : some (family.kernel.finish base checkedCap rows valid) = some field := by
        simpa [infer, capAccepted, sidesAccepted, raw, checked] using accepted
      cases Option.some.inj chosen
      exact ⟨_, rfl, (family.kernel.finish_onRow base checkedCap rows valid sub index active).symm⟩
    · simp [infer, capAccepted, sidesAccepted, raw, checked] at accepted

/-- Test the written faces at the current chart in their source order. -/
def activeRow (rows : family.codes.RowFields d) (sub : CubeSub d e) :
    Option (Fin rows.rows.length) :=
  (List.finRange rows.rows.length).find? fun index =>
    (((rows.rows.get index).guard.subst sub).erase).holds []

theorem activeRow_sound (rows : family.codes.RowFields d) (sub : CubeSub d e)
    {index : Fin rows.rows.length} (found : activeRow rows sub = some index) :
    (Extent.formula (rows.rows.get index).guard).holds sub := by
  have exposed := List.find?_some (show _ = some index from found)
  exact (Extent.formula_holds _ _).mpr exposed

theorem activeRow_complete (rows : family.codes.RowFields d) (sub : CubeSub d e)
    (index : Fin rows.rows.length) (active : (Extent.formula (rows.rows.get index).guard).holds sub) :
    ∃ selected, activeRow rows sub = some selected := by
  cases found : activeRow rows sub with
  | some selected => exact ⟨selected, rfl⟩
  | none =>
    let exposed : Fin rows.rows.length → Bool := fun i =>
      (((rows.rows.get i).guard.subst sub).erase).holds []
    have absent : (List.finRange rows.rows.length).find? exposed = none := found
    have missing := List.find?_eq_none.mp absent index (List.mem_finRange index)
    exact False.elim (missing ((Extent.formula_holds _ _).mp active))

/-- A checked head reduction is present precisely when inference succeeds
and one written side is exposed at the supplied chart. -/
def Term.reduceOnFace (sub : CubeSub d e) : Term family d → Option (Term family e)
  | .compose base cap sides => do
    let _ ← (Term.compose base cap sides).infer
    let rows ← sides.infer
    match activeRow rows sub with
    | some index => some (upperRow rows index sub)
    | none => none
  | _ => none

theorem Term.reduceOnFace_complete (base : family.context.Code (d+1)) (cap : Term family d)
    (sides : Rows family d) {field : family.Field d}
    (accepted : (Term.compose base cap sides).infer = some field)
    {rows : family.codes.RowFields d} (sidesAccepted : sides.infer = some rows)
    (sub : CubeSub d e) (index : Fin rows.rows.length)
    (active : (Extent.formula (rows.rows.get index).guard).holds sub) :
    ∃ reduced, (Term.compose base cap sides).reduceOnFace sub = some reduced := by
  obtain ⟨selected, found⟩ := activeRow_complete rows sub index active
  exact ⟨upperRow rows selected sub, by simp [reduceOnFace, accepted, sidesAccepted, found]⟩

/-- The selected reduct is accepted in the original actual family and
denotes the same member as independently checking the pulled source. -/
theorem Term.reduceOnFace_sound (term : Term family d) (sub : CubeSub d e)
    {reduced : Term family e} (found : term.reduceOnFace sub = some reduced) :
    ∃ pulled reduct, (term.reindex sub).infer = some pulled ∧ reduced.infer = some reduct ∧
      family.codes.denote reduct.code = family.codes.denote pulled.code := by
  cases term with
  | known _ => simp [reduceOnFace] at found
  | given _ => simp [reduceOnFace] at found
  | unary _ _ => simp [reduceOnFace] at found
  | binary _ _ _ => simp [reduceOnFace] at found
  | compose base cap sides =>
    cases accepted : (Term.compose base cap sides).infer with
    | none => simp [reduceOnFace, accepted] at found
    | some field =>
      cases ready : sides.infer with
      | none => simp [reduceOnFace, accepted, ready] at found
      | some rows =>
        cases selected : activeRow rows sub with
        | none => simp [reduceOnFace, accepted, ready, selected] at found
        | some index =>
          have equal : upperRow rows index sub = reduced := by
            simpa [reduceOnFace, accepted, ready, selected] using found
          subst reduced
          obtain ⟨pulled, pulledReady, pulledMember⟩ := Term.infer_reindex _ sub accepted
          obtain ⟨reduct, reductReady, reductMember⟩ :=
            Term.infer_onRow base cap sides accepted ready sub index (activeRow_sound rows sub selected)
          exact ⟨pulled, reduct, pulledReady, reductReady, reductMember.trans pulledMember.symm⟩

end NatCubical.Glue.Sections.ComposedKanInference

namespace NatCubical.Glue.Sections.ComposedKanInference.FaceReductionExample

open BoundSides (CubeSub)

private abbrev labels := Example.discreteFamily Bool
private abbrev values := Example.discreteFamily Nat

private def readLabel (flag : Bool) : Nat := if flag then 7 else 0

private def translate : Unary labels values where
  value := ⟨fun label => ⟨(), readLabel label.2⟩, fun _ _ => rfl⟩
  code := readLabel
  sound _ := rfl

private def row : Term values 2 :=
  .unary translate (.compose () (.given true) (.cons .top (.given true) .nil))

private def source : Term values 1 :=
  .compose () (.given (7 : Nat)) (.cons (.literal 0 true) row .nil)

private def exposed : CubeSub 1 0 := fun _ => .top
private def hidden : CubeSub 1 0 := fun _ => .bottom

private def nodeCount (term : Term values d) : Nat :=
  match term.infer with
  | some field => field.derive.compile.program.count
  | none => 0

#guard (source.reduceOnFace hidden).isNone
#guard match source.reduceOnFace exposed with
  | none => false
  | some reduced =>
    reduced.inferCode == some 7 && nodeCount reduced < nodeCount (source.reindex exposed)

end NatCubical.Glue.Sections.ComposedKanInference.FaceReductionExample
