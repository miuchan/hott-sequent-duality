import CubicalCheckedRussellComposition
import CubicalNamedKernelPullback
import CubicalMovingFaceGlueInference

namespace NatCubical.Glue.Sections.RussellChartKernel

open BoundSides (CubeSub Dimension)
open AnnotatedJudgementCheck (Language CodedMap RawBox Row terminalLanguage)
open ComposedKanInference (Family Term)
open RecursiveKanJudgements (Codes Kernel)
open ScheduledRussellProducts (Small)
open ReadyCuts (Rooted)
open NamedKernelPullback (cubeLanguage namedMap pullFamily)

def terminalMap (source : Language) : CodedMap source terminalLanguage :=
  ⟨⟨fun _ => (), fun _ _ => rfl⟩, fun _ => (), fun _ => rfl⟩

section Chart

variable (template : Family)

abbrev interpretation : CheckedRussellComposition.Interpretation.{0} template.context :=
  template.type.classify

variable {raw : RawBox template.context terminalLanguage d}
variable (checked : RawBox.Checked (terminalMap template.context) raw)
variable (row : Row template.context d) (sub : CubeSub d e)

/-- Restrict the whole written line to the exterior chart, then take
its upper code. No extensional search over Russell types is needed. -/
def writtenUpper : template.context.Code e :=
  template.context.rename (template.context.rename row.line sub.lift) (CubeSub.close true)

abbrev graph := CheckedRussellComposition.compile (interpretation template) checked

abbrev Stored := ScheduledRussell.DecodedOutput
  (CheckedRussellComposition.interpretedBox (interpretation template) checked) checked.allowed

def predicted : Family :=
  pullFamily template (namedMap (writtenUpper template row sub)
    (template.context.denote (writtenUpper template row sub)) rfl)

private theorem read_upper :
    russellUniverse.restrict
      (russellUniverse.restrict ((interpretation template).apply (template.context.denote row.line)) sub.lift)
      (CubeSub.close true) = (predicted template row sub).type := by
  change _ = (interpretation template).apply (template.context.denote (writtenUpper template row sub))
  rw [writtenUpper, template.context.rename_denote, template.context.rename_denote,
    (interpretation template).natural, (interpretation template).natural]

/-- Any stored output of the checked universe graph has the kernel
presentation of the selected chart. The equality includes the actual
chosen Kan structure of the restricted Russell code. -/
theorem chart_exact (listed : row ∈ raw.rows) (active : (Extent.formula row.guard).holds sub)
    (stored : Stored template checked) :
    stored.decoded.reindex (cubeMap sub) = (predicted template row sub).type := by
  let canonical := (graph template checked).canonical
  have decoded : stored.decoded = canonical.decoded :=
    stored.decodedCode.trans (stored.selected.trans (canonical.selected.symm.trans canonical.decodedCode.symm))
  exact (congrArg (fun code : RussellCode.{0} d => code.reindex (cubeMap sub)) decoded).trans
    ((CheckedRussellComposition.compile_onRow (interpretation template) checked row listed sub active).trans
      (read_upper template row sub))

variable (listed : row ∈ raw.rows) (active : (Extent.formula row.guard).holds sub)

private def retarget (before : Family) (after : Small before.context.family)
    (same : before.type = after) : Family where
  context := before.context
  type := after
  formation := same ▸ before.formation
  codes := same ▸ before.codes
  kernel := by subst after; exact before.kernel

private theorem retarget_eq (before : Family) (after : Small before.context.family)
    (same : before.type = after) : retarget before after same = before := by
  subst after
  cases before
  rfl

/-- A checked recursive family whose type field is the restriction of
the stored decoded universe output, with the kernel transported along
the exact Russell equality. -/
def familyAt (stored : Stored template checked) : Family :=
  retarget (predicted template row sub) (stored.decoded.reindex (cubeMap sub))
    (chart_exact template checked row sub listed active stored).symm

private theorem familyAt_eq (stored : Stored template checked) :
    familyAt template checked row sub listed active stored = predicted template row sub :=
  retarget_eq _ _ _

variable (next : Term (predicted template row sub) e)

private def inActual (stored : Stored template checked) :
    Term (familyAt template checked row sub listed active stored) e :=
  cast (congrArg (fun family => Term family e)
    (familyAt_eq template checked row sub listed active stored).symm) next

private def finishTerm {family : Family} (term : Term family e) :
    Rooted (ULift.{1,0} (Option (family.At e))) :=
  match term.infer with
  | none => .atom ⟨none⟩
  | some ready => (ready.derive.compile.lift.{1,0}).map fun value => ⟨some value.down.val⟩

/-- Compile the continuation after reading the universe result. The
dynamic-cut universe contains the small continuation result by a lift. -/
def continueAt (stored : Stored template checked) :
    Rooted (ULift.{1,0} (Option ((familyAt template checked row sub listed active stored).At e))) :=
  finishTerm (inActual template checked row sub listed active next stored)

def execute :=
  ReadyCuts.DynamicCut.run (graph template checked) (continueAt template checked row sub listed active next)

/-- Project an actual chart output back into the originally presented
family. Its result is typed at the interpreted upper row's context. -/
def project (stored : Stored template checked)
    (value : (familyAt template checked row sub listed active stored).At e) : template.At e :=
  let read := cast (congrArg (fun family => family.At e)
    (familyAt_eq template checked row sub listed active stored)) value
  (template.type.family.reindexFamilyMap
    (nameMap (template.context.denote (writtenUpper template row sub)))).value.apply read

theorem continuation_projects (stored : Stored template checked) :
    ((continueAt template checked row sub listed active next stored).canonical.down.map
      (project template checked row sub listed active stored)) =
      next.infer.map (fun field => (template.type.family.reindexFamilyMap
        (nameMap (template.context.denote (writtenUpper template row sub)))).value.apply
          ((predicted template row sub).codes.denote field.code)) := by
  let previous := predicted template row sub
  let observe : previous.At e → template.At e := (template.type.family.reindexFamilyMap
    (nameMap (template.context.denote (writtenUpper template row sub)))).value.apply
  have exactRead (actual : Family) (same : actual = previous) :
      (finishTerm (cast (congrArg (fun family => Term family e) same.symm) next)).canonical.down.map
        (observe ∘ cast (congrArg (fun family => family.At e) same)) =
        next.infer.map (fun field => observe (previous.codes.denote field.code)) := by
    subst actual
    change (finishTerm next).canonical.down.map observe = _
    unfold finishTerm
    cases ready : next.infer with
    | none => simp [Rooted.canonical_atom]
    | some value =>
      rw [Rooted.canonical_map, Rooted.canonical_lift]
      exact congrArg (fun result => some (observe result)) value.derive.compile.canonical.property
  exact exactRead _ (familyAt_eq template checked row sub listed active stored)

end Chart


namespace Example

open VertexLabelKernel (Vertex)

private noncomputable abbrev model := MovingFaceGlueInference.glueFamily

private def upperLine : Dimension 3 := .meet (.literal 0 true) (.literal 2 true)
private def outerRow : Row MovingFaceGlueInference.interval 2 := ⟨.literal 0 true, upperLine⟩

private def program : RawBox MovingFaceGlueInference.interval terminalLanguage 2 :=
  ⟨(), .bottom, [outerRow]⟩

#guard program.check (terminalMap MovingFaceGlueInference.interval)

private def checked : RawBox.Checked (terminalMap MovingFaceGlueInference.interval) program :=
  program.certify (terminalMap MovingFaceGlueInference.interval) (by rfl)

-- Force the first exterior coordinate while leaving the second free.
private def chart : CubeSub 2 1 := Fin.cases .top (fun _ => .literal 0 true)

private theorem listed : outerRow ∈ program.rows := List.Mem.head []

private theorem visible : (Extent.formula outerRow.guard).holds chart := by
  apply (Extent.formula_holds _ _).mpr
  rfl

private noncomputable abbrev selected := predicted model outerRow chart
private noncomputable abbrev selectedName := namedMap (writtenUpper model outerRow chart)
  (model.context.denote (writtenUpper model outerRow chart)) rfl

private def movingLine : CubeSub 1 2 := fun _ => .literal 0 true

private noncomputable def cap :
    NamedKernelPullback.PullCode selectedName MovingFaceGlueInference.glueCodes 1 :=
  (NamedKernelPullback.checkPair selectedName MovingFaceGlueInference.glueCodes
    (fun _ => .bottom) (.bottom, fun _ => false)).get (by rfl)

private noncomputable def side :
    NamedKernelPullback.PullCode selectedName MovingFaceGlueInference.glueCodes 2 :=
  (NamedKernelPullback.checkPair selectedName MovingFaceGlueInference.glueCodes
    movingLine (.literal 0 true, fun v => v 0)).get (by rfl)

private noncomputable def continuation : Term selected 1 :=
  .compose movingLine (.given cap) (.cons (.literal 0 true) (.given side) .nil)

private noncomputable def inferred : selected.Field 1 := continuation.infer.get (by rfl)

private theorem code_labels (v : Vertex 1) : inferred.code.source.2 v = v 0 := by
  have named : v = fun _ => v 0 := funext fun i => Fin.cases rfl (fun rest => rest.elim0) i
  conv => lhs; rw [named]
  cases v 0 <;> rfl

private theorem code_parameter :
    MovingFaceGlueInference.interval.denote inferred.code.source.1 =
      MovingFaceGlueInference.interval.denote (.top : Dimension 1) := by
  apply (MovingFaceGlueInference.interval.equal_iff _ _).mp
  rfl

private noncomputable def readback (stored : Stored model checked)
    (member : (familyAt model checked outerRow chart listed visible stored).At 1) :
    MovingFaceGlueInference.base.family.total.At 1 :=
  MovingFaceGlueInference.data.unglue.apply (project model checked outerRow chart listed visible stored member)

private def expected : MovingFaceGlueInference.base.family.total.At 1 :=
  ⟨MovingFaceGlueInference.interval.denote .top, fun v => v 0⟩

private theorem predicted_read :
    MovingFaceGlueInference.data.unglue.apply
      ((model.type.family.reindexFamilyMap
        (nameMap (model.context.denote (writtenUpper model outerRow chart)))).value.apply
        (selected.codes.denote inferred.code)) = expected := by
  let value : NamedKernelPullback.PullCode selectedName MovingFaceGlueInference.glueCodes 1 := inferred.code
  have source := (model.type.family.reindexLift selectedName.map).lift_value
    ((cubeLanguage 1).denote value.site) (MovingFaceGlueInference.glueCodes.denote value.source) value.over
  refine (congrArg MovingFaceGlueInference.data.unglue.apply source).trans ?_
  exact Sigma.ext code_parameter (heq_of_eq (funext code_labels))

private noncomputable def computed := execute model checked outerRow chart listed visible continuation

/-- The first graph computes the actual universe composite on a proper
exterior face. On its active chart the decoded family still varies.
The second graph crosses that moving line and returns its actual
indexed Boolean labels after ungluing. -/
theorem selected_chart_terminal :
    let result := computed.value
    result.2.down.map (readback result.1) = some expected := by
  rw [computed.value_exact]
  let stored := (graph model checked).canonical
  change (continueAt model checked outerRow chart listed visible continuation stored).canonical.down.map
    (readback stored) = some expected
  have actual := continuation_projects model checked outerRow chart listed visible continuation stored
  let finish : model.At 1 → MovingFaceGlueInference.base.family.total.At 1 :=
    fun value => MovingFaceGlueInference.data.unglue.apply value
  refine (Option.map_map finish (project model checked outerRow chart listed visible stored) _).symm.trans ?_
  refine (congrArg (Option.map finish) actual).trans ?_
  have accepted : continuation.infer = some inferred := rfl
  rw [accepted]
  exact congrArg some predicted_read


private def labelBox : RecursiveKanJudgements.Term (VertexLabelKernel.codes Bool) 1 :=
  .compose () (.given fun _ => false) (.cons (.literal 0 true) (.given fun v => v 0) .nil)

/-- An erased execution of the displayed fixture. It checks the
finite universe box, selects the forcing row, checks the written
coordinates of the continuation and runs the ordinary label kernel. -/
def runWritten : Option (MovingFaceGlueInference.TableCode 1) := do
  if !(program.check (terminalMap MovingFaceGlueInference.interval)) then none else
    let visible ← program.rows.find? (fun written => (GeneratedGuard.face written.guard).check chart)
    let upper := (visible.line.subst chart.lift).subst (CubeSub.close true)
    let line := upper.subst movingLine
    if MovingFaceGlueInference.interval.equal line (.literal 0 true) &&
        MovingFaceGlueInference.interval.equal (line.subst (CubeSub.close false)) .bottom then
      let table ← VertexLabelKernel.inferCode Bool labelBox
      some (line.subst (CubeSub.close true), table)
    else none

#guard runWritten.map (fun code => (code.1.erase.eval (fun _ => false),
  code.2 (fun _ => false), code.2 (fun _ => true))) == some (true, false, true)

private def actualWritten := runWritten.get (by rfl)

private theorem written_labels (v : Vertex 1) : actualWritten.2 v = v 0 := by
  have named : v = fun _ => v 0 := funext fun i => Fin.cases rfl (fun rest => rest.elim0) i
  conv => lhs; rw [named]
  cases v 0 <;> rfl

private def interpretWritten (code : MovingFaceGlueInference.TableCode 1) :
    MovingFaceGlueInference.base.family.total.At 1 :=
  ⟨MovingFaceGlueInference.interval.denote code.1, code.2⟩

theorem runWritten_exact :
    let result := computed.value
    result.2.down.map (readback result.1) = runWritten.map interpretWritten := by
  refine selected_chart_terminal.trans ?_
  have site : MovingFaceGlueInference.interval.denote actualWritten.1 =
      MovingFaceGlueInference.interval.denote (.top : Dimension 1) :=
    (MovingFaceGlueInference.interval.equal_iff _ _).mp (by rfl)
  have index : (interpretWritten actualWritten).1 = expected.1 := site
  have same : interpretWritten actualWritten = expected :=
    Sigma.ext index (heq_of_eq (funext written_labels))
  exact congrArg some same.symm

end Example

end NatCubical.Glue.Sections.RussellChartKernel
