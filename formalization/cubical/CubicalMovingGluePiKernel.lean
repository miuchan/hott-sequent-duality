import CubicalMovingGluePathKernel
import CubicalPresheafPiBaseChange

namespace NatCubical.Glue.Sections.MovingGluePiKernel

open BoundSides (CubeSub Dimension)
open AnnotatedJudgementCheck (Language CodedMap RawBox Row terminalLanguage)
open ComposedKanInference (Family PiPresentation Term)
open RecursiveKanJudgements (Codes Kernel)
open ScheduledRussellProducts (Small)
open MovingFaceGlueInference (stage interval glueType glueFamily glueCodes data)
open VertexLabelKernel (Vertex)

section Transport

variable {context : Language} {source target : Small context.family}
variable (iso : FibrantIso source target) (codes : Codes context target)

abbrev transportedCodes : Codes context source where
  Code := codes.Code
  denote code := iso.backward.value.apply (codes.denote code)
  rename := codes.rename
  rename_denote code sub := (congrArg iso.backward.value.apply (codes.rename_denote code sub)).trans
    (iso.backward.value.natural _ sub).symm
  equal := codes.equal
  equal_iff left right := (codes.equal_iff left right).trans
    ⟨congrArg iso.backward.value.apply, fun same => (iso.forward_backward _).symm.trans
      ((congrArg iso.forward.value.apply same).trans (iso.forward_backward _))⟩
  encode := codes.encode
  sound code := (codes.sound code).trans (iso.backward.over (codes.denote code)).symm

private def transportedRow (row : Row (transportedCodes iso codes).language d) : Row codes.language d :=
  ⟨row.guard, row.line⟩

private def transportedBox (raw : RawBox (transportedCodes iso codes).language context d) :
    RawBox codes.language context d :=
  ⟨raw.parameter, raw.cap, raw.rows.map (transportedRow iso codes)⟩

private theorem readLine (code : codes.Code d) (sub : CubeSub d e) :
    iso.forward.value.apply (source.family.total.restrict (iso.backward.value.apply (codes.denote code)) sub) =
      target.family.total.restrict (codes.denote code) sub :=
  (iso.forward.value.natural _ sub).symm.trans
    (congrArg (fun value => target.family.total.restrict value sub) (iso.forward_backward _))

private theorem forwardedValid (raw : RawBox (transportedCodes iso codes).language context d)
    (valid : RawBox.Valid (transportedCodes iso codes).projection raw) :
    RawBox.Valid codes.projection (transportedBox iso codes raw) := by
  constructor
  · exact (iso.backward.over _).symm.trans valid.capAt
  · intro row listed e sub active
    obtain ⟨sourceRow, given, rfl⟩ := List.mem_map.mp listed
    have equal := congrArg iso.forward.value.apply (valid.lower sourceRow given sub active)
    exact (congrArg (fun value => target.family.total.restrict value (CubeSub.close false))
      (readLine iso codes sourceRow.line sub.lift)).symm.trans
      ((iso.forward.value.natural _ _).trans (equal.trans (readLine iso codes raw.cap sub)))
  · intro row listed e sub active
    obtain ⟨sourceRow, given, rfl⟩ := List.mem_map.mp listed
    have original := valid.overLine sourceRow given sub active
    exact (congrArg target.family.projection.apply (readLine iso codes sourceRow.line sub.lift)).symm.trans
      ((iso.forward.over _).trans original)
  · apply List.pairwise_map.mpr
    apply valid.agrees.imp
    intro first next agree e sub before after
    exact (readLine iso codes first.line sub.lift).symm.trans
      ((congrArg iso.forward.value.apply (agree sub before after)).trans
        (readLine iso codes next.line sub.lift))

private theorem checkedBoxes (raw : RawBox (transportedCodes iso codes).language context d)
    (before : RawBox.Checked (transportedCodes iso codes).projection raw)
    (after : RawBox.Checked codes.projection (transportedBox iso codes raw)) :
    iso.forward.mapBox before.box = after.box := by
  apply Box.ext_components
  · exact before.parameter_exact.trans after.parameter_exact.symm
  · apply Extent.ext_holds
    intro e sub
    change before.box.extent.holds sub ↔ after.box.extent.holds sub
    rw [before.extent_exact, after.extent_exact]
    constructor
    · rintro ⟨row, listed, active⟩
      exact ⟨transportedRow iso codes row, List.mem_map.mpr ⟨row, listed, rfl⟩, active⟩
    · rintro ⟨row, listed, active⟩
      obtain ⟨sourceRow, given, rfl⟩ := List.mem_map.mp listed
      exact ⟨sourceRow, given, active⟩
  · exact (congrArg iso.forward.value.apply before.cap_exact).trans
      ((iso.forward_backward _).trans after.cap_exact.symm)
  · intro e sub active afterActive
    obtain ⟨row, listed, visible⟩ := (before.extent_exact sub).mp active
    have there : transportedRow iso codes row ∈ (transportedBox iso codes raw).rows :=
      List.mem_map.mpr ⟨row, listed, rfl⟩
    exact (congrArg iso.forward.value.apply (before.row_exact sub active row listed visible)).trans
      ((readLine iso codes row.line sub.lift).trans (after.row_exact sub afterActive _ there visible).symm)

/-- Exact relative isomorphisms transfer an effective kernel, including
proof that it computes the source's chosen CCHM operation. -/
def transportedKernel (kernel : Kernel codes) : Kernel (transportedCodes iso codes) where
  result raw valid := kernel.result (transportedBox iso codes raw) (forwardedValid iso codes raw valid)
  result_exact raw valid := by
    intro checked
    let projected := transportedBox iso codes raw
    let validProjected := forwardedValid iso codes raw valid
    let other := projected.certify codes.projection ((projected.check_iff codes.projection).mpr validProjected)
    have exactRead := (kernel.result_exact projected validProjected).trans
      ((target.kan.compose_equal (checkedBoxes iso codes raw checked other).symm _ _).trans
        (iso.forward_preserves checked.box checked.allowed).symm)
    exact (congrArg iso.backward.value.apply exactRead).trans (iso.backward_forward _)

end Transport


def forgetInterval : CodedMap interval terminalLanguage :=
  ⟨⟨fun _ => (), fun _ _ => rfl⟩, fun _ => (), fun _ => rfl⟩

noncomputable def unglueComparison :
    FamilyMap glueType.family.projection (VertexLabelKernel.family Bool).family.projection forgetInterval.map :=
  MixedTemplatePatching.Moving.presentationIso.forward.thenFamily
    ((VertexLabelKernel.family Bool).family.reindexFamilyMap forgetInterval.map)

private noncomputable def openLift :
    MixedTemplatePatching.Moving.presentationIso.forward.Lift where
  lift _ value _ := MixedTemplatePatching.Moving.presentationIso.backward.value.apply value
  lift_parameter _ value atValue :=
    (MixedTemplatePatching.Moving.presentationIso.backward.over value).trans atValue
  lift_value _ value _ := MixedTemplatePatching.Moving.presentationIso.forward_backward value
  ext _ same := (MixedTemplatePatching.Moving.presentationIso.backward_forward _).symm.trans
    ((congrArg MixedTemplatePatching.Moving.presentationIso.backward.value.apply same).trans
      (MixedTemplatePatching.Moving.presentationIso.backward_forward _))

noncomputable def unglueLift : unglueComparison.Lift :=
  openLift.thenLift ((VertexLabelKernel.family Bool).family.reindexLift forgetInterval.map)

theorem unglue_preserves :
    unglueComparison.Preserves glueType.kan (VertexLabelKernel.family Bool).kan :=
  FamilyMap.Preserves.thenFamily MixedTemplatePatching.Moving.presentationIso.forward_preserves
    ((VertexLabelKernel.family Bool).reindex_preserves forgetInterval.map)

noncomputable def grades : CodedMap glueCodes.language (VertexLabelKernel.language Bool) where
  map := unglueComparison.value
  encode code := code.2
  sound _ := rfl

section Product

variable {b : Bool → Type} [BEq (Sigma b)] [LawfulBEq (Sigma b)]
variable [BEq ((flag : Bool) → b flag)] [LawfulBEq ((flag : Bool) → b flag)]
variable (fallback : (flag : Bool) → b flag)

private noncomputable abbrev reference := VertexLabelPiKernel.presentation fallback
private noncomputable abbrev originalTail := VertexLabelSigmaKernel.tail b fallback

/-- The output display is dependent on the actual moving Glue member
through its unglued labels. Its context is the full raw Glue value. -/
noncomputable abbrev codomain := (originalTail fallback).reindex grades.map

noncomputable abbrev tailMap := (originalTail fallback).family.reindexFamilyMap grades.map
noncomputable abbrev tailLift := (originalTail fallback).family.reindexLift grades.map

private noncomputable abbrev piMap :=
  DependentProduct.productMap unglueComparison (tailMap fallback) unglueLift

private noncomputable abbrev piLift :=
  DependentProduct.productLift unglueComparison (tailMap fallback) unglueLift (tailLift fallback)

private theorem pi_preserves :
    (piMap fallback).Preserves (glueType.pi (codomain fallback)).kan
      (reference fallback).functionFamily.type.kan :=
  DependentProduct.productMap_preserves unglueComparison (tailMap fallback) unglueLift unglue_preserves
    ((originalTail fallback).reindex_preserves grades.map)

private noncomputable abbrev relativePi :=
  NamedKernelPullback.pullFamily (reference fallback).functionFamily forgetInterval

/-- The Cartesian product comparison preserves the actual chosen
product operation over the changing Glue domain. -/
noncomputable def productIso :
    FibrantIso (glueType.pi (codomain fallback)) (relativePi fallback).type :=
  Fibrant.reindexIso (piMap fallback) (piLift fallback) (pi_preserves fallback)

private noncomputable abbrev functionCodes :=
  transportedCodes (productIso fallback) (relativePi fallback).codes

private noncomputable abbrev outputCodes :=
  NamedKernelPullback.pullCodes grades (reference fallback).outputs

private noncomputable def outputCode (fn : (functionCodes fallback).Code d) (arg : glueFamily.Code d) :
    (outputCodes fallback).Code d :=
  ⟨arg, (reference fallback).application fn.source arg.2 (Unit.ext _ _), rfl⟩

private theorem function_reads (fn : (functionCodes fallback).Code d) :
    (piMap fallback).value.apply ((functionCodes fallback).denote fn) =
      (reference fallback).functions.denote fn.source := by
  let function := (functionCodes fallback).denote fn
  let old := (reference fallback).functionFamily.type
  let project := old.family.reindexFamilyMap forgetInterval.map
  have sameProjection := Fibrant.reindexIso_forward_project
    (source := glueType.pi (codomain fallback)) (target := (reference fallback).functionFamily.type)
    (piMap fallback) (piLift fallback) (pi_preserves fallback) function
  have selected := (productIso fallback).forward_backward ((relativePi fallback).codes.denote fn)
  have liftRead := (old.family.reindexLift forgetInterval.map).lift_value
    (interval.denote fn.site) ((reference fallback).functions.denote fn.source) fn.over
  exact sameProjection.symm.trans ((congrArg project.value.apply selected).trans liftRead)

private theorem application_exact (fn : (functionCodes fallback).Code d) (arg : glueFamily.Code d)
    (fit : glueType.family.projection.apply (glueCodes.denote arg) = ((functionCodes fallback).denote fn).1) :
    (outputCodes fallback).denote (outputCode fallback fn arg) =
      DependentProduct.evaluate ((functionCodes fallback).denote fn) (glueCodes.denote arg) fit := by
  let originalArg := (reference fallback).outputs
  let actualArg := glueCodes.denote arg
  let function := (functionCodes fallback).denote fn
  let translated := (reference fallback).application fn.source arg.2 (Unit.ext _ _)
  apply (tailLift fallback).ext
  · have chosen := DependentProduct.evaluate_at function actualArg fit
    exact chosen.symm
  · have translatedExact := (reference fallback).application_sound fn.source arg.2 (Unit.ext _ _)
    have encoded := (tailLift fallback).lift_value actualArg (originalArg.denote translated) rfl
    have evaluated := DependentProduct.productMap_evaluate
      unglueComparison (tailMap fallback) unglueLift function actualArg fit (Unit.ext _ _)
    exact encoded.trans (translatedExact.trans
      ((DependentProduct.evaluate_eq (function_reads fallback fn).symm rfl _ _).trans evaluated.symm))

/-- The standard dependent application rule now checks the exact
nonterminal interval index and computes the chosen Glue-domain product. -/
noncomputable def presentation : PiPresentation glueFamily where
  codomain := codomain fallback
  formation := .pull (.given (originalTail fallback)) grades.map
  outputs := outputCodes fallback
  outputKernel := NamedKernelPullback.pullKernel grades (reference fallback).outputs (reference fallback).outputKernel
  functions := functionCodes fallback
  functionKernel := transportedKernel (productIso fallback) (relativePi fallback).codes (relativePi fallback).kernel
  application fn arg _ := outputCode fallback fn arg
  application_sound := application_exact fallback

end Product


namespace Example

private abbrev Grade : Bool → Type
  | false => Fin 2
  | true => Fin 3

private instance (flag : Bool) : DecidableEq (Grade flag) := by
  cases flag <;> (unfold Grade; infer_instance)

private abbrev labelBEq (flag : Bool) : BEq (Grade flag) := inferInstance

private theorem labelLawful (flag : Bool) : @LawfulBEq (Grade flag) (labelBEq flag) := by
  unfold labelBEq
  infer_instance

private instance : BEq ((flag : Bool) → Grade flag) :=
  VertexLabelPiKernel.finiteFunctionBEq [false, true] labelBEq

private instance : LawfulBEq ((flag : Bool) → Grade flag) :=
  VertexLabelPiKernel.finiteFunctionLawful [false, true] (fun flag => by cases flag <;> simp)
    labelBEq labelLawful

private def fallback : (flag : Bool) → Grade flag
  | false => 0
  | true => 0

private def capFunction : (flag : Bool) → Grade flag
  | false => 1
  | true => 0

private def upperFunction : (flag : Bool) → Grade flag
  | false => 0
  | true => 2

private def signed : Dimension 1 := .join (.literal 0 true) (.literal 0 false)

private def movingLine : Dimension 2 := .meet (.literal 0 true) (signed.subst CubeSub.weaken)

private def upperLine : MovingFaceGlueInference.TableCode 2 :=
  (signed.subst CubeSub.weaken, fun v => v 0 || v 1)

private noncomputable abbrev product := presentation fallback

private noncomputable def functionCode (site : Dimension d) (values : VertexLabelPiKernel.FunctionTable Grade d) :
    product.functionFamily.Code d :=
  (⟨site, values, rfl⟩ : NamedKernelPullback.PullCode forgetInterval (reference fallback).functions d)

private noncomputable def argument : Term glueFamily 1 :=
  .compose movingLine (.given (.bottom, fun _ => false))
    (.cons (.literal 0 true) (.given (movingLine, fun v => v 0)) .nil)

private noncomputable def functions : Term product.functionFamily 1 :=
  .compose movingLine (.given (functionCode .bottom fun _ => capFunction))
    (.cons (.literal 0 true) (.given (functionCode movingLine fun v => if v 0 then upperFunction else capFunction)) .nil)

private noncomputable def applied : Term product.resultFamily 1 :=
  .binary product.rule functions argument

/-- The argument and the functions are separately composed over the
moving ambient line. Their application supplies a cap for a change of
grade in the actual dependent output family. -/
noncomputable def nested : Term product.resultFamily 1 := .compose upperLine applied .nil

private noncomputable def appliedField : product.resultFamily.Field 1 := applied.infer.get (by rfl)
private noncomputable def resultField : product.resultFamily.Field 1 := nested.infer.get (by rfl)

private theorem vertex_one (v : Vertex 1) : v = fun _ => v 0 :=
  funext fun i => Fin.cases rfl (fun past => past.elim0) i

theorem applied_labels (v : Vertex 1) :
    appliedField.code.source v = if v 0 then ⟨true, 2⟩ else ⟨false, 1⟩ := by
  conv => lhs; rw [vertex_one v]
  cases v 0 <;> rfl

private def expectedSite : MovingFaceGlueInference.TableCode 1 :=
  (upperLine.1.subst (CubeSub.close true), fun _ => true)

private def expectedLabels : Vertex 1 → Sigma Grade :=
  fun v => ⟨true, if v 0 then 2 else 0⟩

private def expectedCode : product.resultFamily.Code 1 :=
  ⟨expectedSite, expectedLabels, rfl⟩

private theorem site_index : resultField.code.site.1 = expectedSite.1 := rfl

private theorem site_grade (v : Vertex 1) : resultField.code.site.2 v = true := by
  conv => lhs; rw [vertex_one v]
  cases v 0 <;> rfl

private theorem result_labels (v : Vertex 1) : resultField.code.source v = expectedLabels v := by
  conv => lhs; rw [vertex_one v]
  unfold expectedLabels
  cases v 0 <;> rfl

private theorem pullCode_ext {left right : product.resultFamily.Code 1}
    (site : left.site = right.site) (source : left.source = right.source) : left = right := by
  cases left
  cases right
  cases site
  cases source
  rfl

theorem nested_inferCode : nested.inferCode = some expectedCode :=
  congrArg some (pullCode_ext (Prod.ext site_index (funext site_grade)) (funext result_labels))

/-- Full signed equality is checked before application. Replacing the
argument's ambient parameter by top keeps its label table but fails. -/
theorem wrong_parameter_rejected :
    (Term.binary product.rule functions (.given (.top, fun v => v 0))).inferCode = none := rfl

theorem nested_terminal
    {state : ReadyCuts.State resultField.derive.compile.program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial resultField.derive.compile.program) state)
    (terminal : ReadyCuts.Terminal state) :
    ((state.values resultField.derive.compile.root).map (cast resultField.derive.compile.resultType)).map
      Subtype.val = some (product.outputs.denote expectedCode) := by
  rw [resultField.derive.terminal reached terminal]
  exact congrArg (fun code => some (product.outputs.denote code))
    (pullCode_ext (Prod.ext site_index (funext site_grade)) (funext result_labels))


private def argumentLabels : RecursiveKanJudgements.Term (VertexLabelKernel.codes Bool) 1 :=
  .compose () (.given fun _ => false) (.cons (.literal 0 true) (.given fun v => v 0) .nil)

private def functionLabels :
    RecursiveKanJudgements.Term (VertexLabelKernel.codes ((flag : Bool) → Grade flag)) 1 :=
  .compose () (.given fun _ => capFunction)
    (.cons (.literal 0 true) (.given fun v => if v 0 then upperFunction else capFunction) .nil)

private abbrev Written := MovingFaceGlueInference.TableCode 1 × (Vertex 1 → Sigma Grade)

/-- Code-only run for the fixture. Use the existing vertex selectors
for the arguments and functions, exact signed equality for their
base indices, and the graded cap rule in the final empty box. -/
def runWritten (argumentParameter : Dimension 2) : Option Written := do
  if interval.equal (argumentParameter.subst (CubeSub.close false)) .bottom &&
      interval.equal (movingLine.subst (CubeSub.close false)) .bottom then
    let argumentTable ← VertexLabelKernel.inferCode Bool argumentLabels
    let functions ← VertexLabelKernel.inferCode ((flag : Bool) → Grade flag) functionLabels
    let site := argumentParameter.subst (CubeSub.close true)
    let lower := fun v => upperLine.2 (VertexLabelKernel.pre (CubeSub.close false) v)
    let higher := fun v => upperLine.2 (VertexLabelKernel.pre (CubeSub.close true) v)
    if interval.equal site (movingLine.subst (CubeSub.close true)) &&
        interval.equal site (upperLine.1.subst (CubeSub.close false)) &&
        (VertexLabelKernel.language Bool).equal argumentTable lower then
      let labels := fun v => if same : argumentTable v = higher v then
        ⟨higher v, cast (congrArg Grade same) (functions v (argumentTable v))⟩
        else ⟨higher v, fallback (higher v)⟩
      some ((upperLine.1.subst (CubeSub.close true), higher), labels)
    else none
  else none

private def payload : Sigma Grade → Nat
  | ⟨false, label⟩ => label.val
  | ⟨true, label⟩ => label.val

#guard (runWritten movingLine).map (fun output =>
  (payload (output.2 (fun _ => false)), payload (output.2 (fun _ => true)))) == some (0, 2)
#guard (runWritten (.literal 0 true)).isNone

private def runResult : Written := (runWritten movingLine).get (by rfl)

private theorem runResult_exact : runResult = (expectedSite, expectedLabels) := by
  have site : runResult.1 = expectedSite := by
    apply Prod.ext rfl
    funext v
    conv => lhs; rw [vertex_one v]
    cases v 0 <;> rfl
  have labels : runResult.2 = expectedLabels := by
    funext v
    conv => lhs; rw [vertex_one v]
    unfold expectedLabels
    cases v 0 <;> rfl
  exact Prod.ext site labels

theorem executable_exact :
    runWritten movingLine = nested.inferCode.map (fun code => (code.site, code.source)) := by
  rw [nested_inferCode]
  exact congrArg some runResult_exact

end Example

end NatCubical.Glue.Sections.MovingGluePiKernel
