import CubicalMovingGluePiKernel

namespace NatCubical.Glue.Sections.MovingGlueSigmaKernel

open BoundSides (CubeSub Dimension)
open AnnotatedJudgementCheck (terminalLanguage)
open ComposedKanInference (Family Unary Binary Term)
open RecursiveKanJudgements (Kernel)
open ScheduledRussellProducts (Small)
open MovingFaceGlueInference (stage interval glueType glueFamily glueCodes data inverse)
open MovingGluePiKernel (transportedCodes transportedKernel forgetInterval unglueComparison unglueLift
  unglue_preserves grades tailMap tailLift codomain)
open VertexLabelKernel (Vertex)

variable {b : Bool → Type} (fallback : (grade : Bool) → b grade)

private noncomputable abbrev reference := VertexLabelSigmaKernel.sum b fallback
private noncomputable abbrev head := VertexLabelKernel.family Bool
private noncomputable abbrev tail := VertexLabelSigmaKernel.tail b fallback

/-- The live sum uses the whole Glue member as first component. The
second type reads its unglued grades without forgetting its index. -/
noncomputable abbrev sumType := glueType.sigma (codomain fallback)

private noncomputable abbrev liveNested := glueType.family.sigmaNested (codomain fallback).family
private noncomputable abbrev oldNested := (head).family.sigmaNested (tail fallback).family

private noncomputable def flatten :
    FamilyMap ((tail fallback).family.projection.thenMap (head).family.projection)
      (reference fallback).family.projection (Map.identityMap terminalLanguage.family) :=
  ⟨⟨fun value => ⟨value.1.1, ⟨value.1.2, value.2⟩⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private noncomputable def flattenLift : (flatten fallback).Lift where
  lift _ value _ := (oldNested fallback).value.apply value
  lift_parameter _ _ over := over
  lift_value _ _ _ := rfl
  ext _ values := congrArg (oldNested fallback).value.apply values

private noncomputable abbrev nestedMap := DependentSum.changeFamily unglueComparison (tailMap fallback)

private noncomputable def sumMap :
    FamilyMap (sumType fallback).family.projection (reference fallback).family.projection forgetInterval.map :=
  ((liveNested fallback).thenFamily (nestedMap fallback)).thenFamily (flatten fallback)

private noncomputable def sumLift : (sumMap fallback).Lift :=
  ((glueType.family.sigmaNestedLift (codomain fallback).family).thenLift
    (DependentSum.changeLift unglueComparison (tailMap fallback) unglueLift (tailLift fallback))).thenLift
      (flattenLift fallback)

/-- In this comparison, the actual first filler and actual second
composition project to the corresponding chosen reference operations. -/
theorem sum_preserves :
    (sumMap fallback).Preserves (sumType fallback).kan (reference fallback).kan := by
  intro d box allowed
  let now := liveNested fallback
  let old := oldNested fallback
  let oldKan := DependentSum.composedKan (head).kan (tail fallback).kan
  let actual := (sumType fallback).kan.compose box allowed
  let result := (reference fallback).kan.compose ((sumMap fallback).mapBox box) allowed
  have chosen := glueType.family.sigmaKan_nested (codomain fallback).family
    glueType.kan (codomain fallback).kan box allowed
  have transported := DependentSum.change_preserves unglueComparison (tailMap fallback) unglue_preserves
    ((tail fallback).reindex_preserves grades.map) (now.mapBox box) allowed
  have chosenReference := (head).family.sigmaKan_nested (tail fallback).family (head).kan (tail fallback).kan
    ((sumMap fallback).mapBox box) allowed
  have boxes : (nestedMap fallback).mapBox (now.mapBox box) = old.mapBox ((sumMap fallback).mapBox box) := by
    apply Box.ext_components rfl rfl rfl
    intros
    rfl
  have same : (nestedMap fallback).value.apply (now.value.apply actual) = old.value.apply result :=
    (congrArg (nestedMap fallback).value.apply chosen).trans (transported.trans
      ((oldKan.compose_equal boxes _ _).trans chosenReference.symm))
  exact congrArg (flatten fallback).value.apply same

section Codes

variable [BEq (Sigma b)] [LawfulBEq (Sigma b)]

private noncomputable def referenceFamily : Family :=
  ⟨terminalLanguage, reference fallback, .sigma (.given (head)) (.given (tail fallback)),
    VertexLabelSigmaKernel.sumCodes b fallback, VertexLabelSigmaKernel.sumKernel b fallback⟩

private noncomputable abbrev relative := NamedKernelPullback.pullFamily (referenceFamily fallback) forgetInterval

/-- Compare the actual moving sum with the reindexed reference sum,
preserving both selected Kan operations. -/
noncomputable def sumIso : FibrantIso (sumType fallback) (relative fallback).type :=
  Fibrant.reindexIso (sumMap fallback) (sumLift fallback) (sum_preserves fallback)

noncomputable abbrev sumCodes := transportedCodes (sumIso fallback) (relative fallback).codes

noncomputable def sumKernel : Kernel (sumCodes fallback) :=
  transportedKernel (sumIso fallback) (relative fallback).codes (relative fallback).kernel

noncomputable abbrev sumFamily : Family :=
  ⟨interval, sumType fallback, .sigma (.given glueType) (.pull (.given (tail fallback)) grades.map),
    sumCodes fallback, sumKernel fallback⟩

noncomputable abbrev tailCodes :=
  NamedKernelPullback.pullCodes grades (VertexLabelSigmaKernel.tailCodes b fallback)

noncomputable abbrev tailFamily : Family :=
  ⟨glueCodes.language, codomain fallback, .pull (.given (tail fallback)) grades.map, tailCodes fallback,
    NamedKernelPullback.pullKernel grades (VertexLabelSigmaKernel.tailCodes b fallback)
      (VertexLabelSigmaKernel.tailKernel b fallback)⟩

private theorem sum_reads (code : (sumCodes fallback).Code d) :
    (sumMap fallback).value.apply ((sumCodes fallback).denote code) =
      (VertexLabelSigmaKernel.sumCodes b fallback).denote code.source := by
  let member := (sumCodes fallback).denote code
  let old := reference fallback
  let referenceProject := old.family.reindexFamilyMap forgetInterval.map
  have mapped := Fibrant.reindexIso_forward_project (source := sumType fallback) (target := old)
    (sumMap fallback) (sumLift fallback) (sum_preserves fallback) member
  have inverse := (sumIso fallback).forward_backward ((relative fallback).codes.denote code)
  have read := (old.family.reindexLift forgetInterval.map).lift_value
    (interval.denote code.site) ((VertexLabelSigmaKernel.sumCodes b fallback).denote code.source) code.over
  exact mapped.symm.trans ((congrArg referenceProject.value.apply inverse).trans read)


private noncomputable abbrev firstMap : Map (sumType fallback).family.total glueType.family.total :=
  (liveNested fallback).value.thenMap (codomain fallback).family.projection

private def firstCode (code : (sumCodes fallback).Code d) : glueFamily.Code d :=
  (code.site, fun v => (code.source v).1)

private theorem first_exact (code : (sumCodes fallback).Code d) :
    glueCodes.denote (firstCode fallback code) = (firstMap fallback).apply ((sumCodes fallback).denote code) := by
  apply ProperFaceGlueKernel.unglue_injective inverse
  let value := (firstMap fallback).apply ((sumCodes fallback).denote code)
  have site : (data.unglue.apply (glueCodes.denote (firstCode fallback code))).1 = (data.unglue.apply value).1 :=
    ((sumCodes fallback).sound code).trans value.2.base_at.symm
  have table := congrArg (fun read : (reference fallback).family.total.At d => read.2.1) (sum_reads fallback code)
  exact Sigma.ext site (heq_of_eq table.symm)

/-- The first projection reads the actual Glue component, retaining
the complete signed index. -/
noncomputable def firstRule : Unary (sumFamily fallback) glueFamily where
  value := firstMap fallback
  code := firstCode fallback
  sound := first_exact fallback

private def secondCode (code : (sumCodes fallback).Code d) : (tailCodes fallback).Code d :=
  ⟨firstCode fallback code, code.source, rfl⟩

private theorem second_exact (code : (sumCodes fallback).Code d) :
    (tailCodes fallback).denote (secondCode fallback code) =
      (liveNested fallback).value.apply ((sumCodes fallback).denote code) := by
  apply (tailLift fallback).ext
  · exact first_exact fallback code
  · have read := (tailLift fallback).lift_value (glueCodes.denote (firstCode fallback code))
      ((VertexLabelSigmaKernel.tailCodes b fallback).denote code.source) rfl
    have actual := congrArg (oldNested fallback).value.apply (sum_reads fallback code)
    exact read.trans actual.symm

/-- The second projection is in the actual dependent fibre above the
first Glue output, with an exact code usable by another box. -/
noncomputable def secondRule : Unary (sumFamily fallback) (tailFamily fallback) where
  value := (liveNested fallback).value
  code := secondCode fallback
  sound := second_exact fallback

private noncomputable def pairValue : Map (codomain fallback).family.total (sumType fallback).family.total :=
  ⟨fun member => ⟨member.1.1, ⟨member.1.2, member.2⟩⟩, fun _ _ => rfl⟩

private def pairCode (next : (tailCodes fallback).Code d) : (sumCodes fallback).Code d :=
  ⟨next.site.1, next.source, rfl⟩

private theorem pair_exact (next : (tailCodes fallback).Code d) :
    (sumCodes fallback).denote (pairCode fallback next) =
      (pairValue fallback).apply ((tailCodes fallback).denote next) := by
  apply (sumLift fallback).ext
  · exact ((sumCodes fallback).sound (pairCode fallback next)).symm
  · have read := (tailLift fallback).lift_value (glueCodes.denote next.site)
      ((VertexLabelSigmaKernel.tailCodes b fallback).denote next.source) next.over
    exact (sum_reads fallback (pairCode fallback next)).trans (congrArg (flatten fallback).value.apply read).symm

/-- Pairing checks equality of the entire actual first Glue member,
not only its vertex table. The actual pair is typed over that member. -/
noncomputable def pairRule : Binary glueFamily (tailFamily fallback) (sumFamily fallback) where
  valid first next := (codomain fallback).family.projection.apply next = first
  check first next := glueCodes.equal next.site first
  check_iff first next := glueCodes.equal_iff next.site first
  evaluate _ next _ := (pairValue fallback).apply next
  code _ next _ := pairCode fallback next
  sound _ next _ := pair_exact fallback next
  valid_restrict valid sub := ((codomain fallback).family.projection.natural _ sub).symm.trans
    (congrArg (fun point => glueType.family.total.restrict point sub) valid)
  natural _ sub := (pairValue fallback).natural _ sub

theorem pair_first {first : glueFamily.At d} {next : (tailFamily fallback).At d}
    (fit : (pairRule fallback).valid first next) :
    (firstRule fallback).value.apply ((pairRule fallback).evaluate first next fit) = first := fit

theorem pair_second {first : glueFamily.At d} {next : (tailFamily fallback).At d}
    (fit : (pairRule fallback).valid first next) :
    (secondRule fallback).value.apply ((pairRule fallback).evaluate first next fit) = next := rfl

end Codes


namespace Example

private abbrev Grade : Bool → Type
  | false => Fin 2
  | true => Fin 3

private instance (flag : Bool) : DecidableEq (Grade flag) := by
  cases flag <;> (unfold Grade; infer_instance)

private def defaultLabel : (flag : Bool) → Grade flag
  | false => 0
  | true => 0

private def signed : Dimension 1 := .join (.literal 0 true) (.literal 0 false)
private def weakened : Dimension 2 := signed.subst CubeSub.weaken
private def moving : Dimension 2 := .meet (.literal 0 true) weakened

private def capLabel : Sigma Grade := ⟨false, 1⟩

private def firstLabel (flag : Bool) : Sigma Grade :=
  match flag with
  | false => capLabel
  | true => ⟨true, 2⟩

private def sideLabels (v : Vertex 2) : Sigma Grade :=
  if v 0 || v 1 then ⟨true, if v 1 then 2 else 0⟩ else capLabel

private def initialTailLine : MovingFaceGlueInference.TableCode 2 :=
  (moving, fun v => v 0 && v 1)

private def nextTailLine : MovingFaceGlueInference.TableCode 2 :=
  (weakened, fun v => !v 0 || v 1)

private noncomputable abbrev sums := sumFamily defaultLabel
private noncomputable abbrev tails := tailFamily defaultLabel

private def tailDatum (site : Dimension d) (table : Vertex d → Sigma Grade) : tails.Code d :=
  ⟨(site, fun v => (table v).1), table, rfl⟩

private noncomputable def firstOperand : Term glueFamily 1 :=
 .compose moving (.given (.bottom, fun _ => false)) (.cons (.literal 0 true) (.given (moving, fun v => v 0)) .nil)

private noncomputable def secondOperand : Term tails 1 :=
  .compose initialTailLine (.given (tailDatum .bottom fun _ => capLabel))
    (.cons (.literal 0 true) (.given (tailDatum moving fun v => firstLabel (v 0 && v 1))) .nil)

private noncomputable def paired : Term sums 1 :=
  .binary (pairRule defaultLabel) firstOperand secondOperand

private noncomputable def sumSide : Term sums 2 :=
  .binary (pairRule defaultLabel) (.given (weakened, fun v => v 0 || v 1))
    (.given (tailDatum weakened sideLabels))

private noncomputable def sumBox : Term sums 1 :=
  .compose weakened paired (.cons (.literal 0 false) sumSide .nil)

private noncomputable def projectedFirst : Term glueFamily 1 := .unary (firstRule defaultLabel) sumBox
private noncomputable def projectedSecond : Term tails 1 := .unary (secondRule defaultLabel) sumBox

/-- The second projection of the actual chosen sum composite supplies
the cap of a further box over a changing Glue argument. -/
noncomputable def nested : Term tails 1 := .compose nextTailLine projectedSecond .nil

private noncomputable def firstField : glueFamily.Field 1 := projectedFirst.infer.get (by rfl)
private noncomputable def secondField : tails.Field 1 := projectedSecond.infer.get (by rfl)
private noncomputable def resultField : tails.Field 1 := nested.infer.get (by rfl)

private theorem vertex_one (v : Vertex 1) : v = fun _ => v 0 :=
  funext fun i => Fin.cases rfl (fun impossible => impossible.elim0) i

theorem first_labels (v : Vertex 1) :
    firstField.code.1 = signed ∧ firstField.code.2 v = true := by
  refine ⟨rfl, ?_⟩
  conv => lhs; rw [vertex_one v]
  cases v 0 <;> rfl

theorem second_labels (v : Vertex 1) : secondField.code.source v = ⟨true, if v 0 then 2 else 0⟩ := by
  conv => lhs; rw [vertex_one v]
  cases v 0 <;> rfl

private def expected (v : Vertex 1) : Sigma Grade := if v 0 then ⟨true, 2⟩ else ⟨false, 0⟩

private def expectedCode : tails.Code 1 := tailDatum signed expected

private theorem result_labels (v : Vertex 1) : resultField.code.source v = expected v := by
  conv => lhs; rw [vertex_one v]
  unfold expected
  cases v 0 <;> rfl

private theorem result_grade (v : Vertex 1) : resultField.code.site.2 v = (expected v).1 := by
  conv => lhs; rw [vertex_one v]
  unfold expected
  cases v 0 <;> rfl

private theorem exact_result_code : resultField.code = expectedCode := by
  have site : resultField.code.site = expectedCode.site := Prod.ext rfl (funext result_grade)
  have labels : resultField.code.source = expectedCode.source := funext result_labels
  generalize resultField.code = first at *
  generalize expectedCode = second at *
  cases first
  cases second
  cases site
  cases labels
  rfl

theorem nested_inferCode : nested.inferCode = some expectedCode := congrArg some exact_result_code

/-- An identical Boolean table over the full face fails the exact first
member test when the required interval parameter is the signed join. -/
theorem wrong_pair_rejected :
    (Term.binary (pairRule defaultLabel) (.given (.top, fun v => v 0)) secondOperand).inferCode = none := rfl

theorem nested_terminal
    {state : ReadyCuts.State resultField.derive.compile.program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial resultField.derive.compile.program) state)
    (terminal : ReadyCuts.Terminal state) :
    ((state.values resultField.derive.compile.root).map (cast resultField.derive.compile.resultType)).map
      Subtype.val = some (tails.codes.denote expectedCode) := by
  rw [resultField.derive.terminal reached terminal]
  exact congrArg (fun code => some (tails.codes.denote code)) exact_result_code


private def firstTable : RecursiveKanJudgements.Term (VertexLabelKernel.codes Bool) 1 :=
  .compose () (.given fun _ => false) (.cons (.literal 0 true) (.given fun v => v 0) .nil)

private def secondTable : RecursiveKanJudgements.Term (VertexLabelKernel.codes (Sigma Grade)) 1 :=
  .compose () (.given fun _ => capLabel)
    (.cons (.literal 0 true) (.given fun v => firstLabel (v 0 && v 1)) .nil)

private abbrev Written := MovingFaceGlueInference.TableCode 1 × (Vertex 1 → Sigma Grade)

private def payload : Sigma Grade → Nat
  | ⟨false, label⟩ => label.val
  | ⟨true, label⟩ => label.val

/-- Execute the fixture on code fields, keeping full signed equality
separate from the finite Boolean label-table comparison. -/
def runWritten (firstSite : Dimension 1) : Option Written := do
  let left ← VertexLabelKernel.inferCode Bool firstTable
  let right ← VertexLabelKernel.inferCode (Sigma Grade) secondTable
  if interval.equal firstSite (initialTailLine.1.subst (CubeSub.close true)) &&
      interval.equal firstSite (weakened.subst (CubeSub.close false)) &&
      (VertexLabelKernel.language Bool).equal left (fun v => (right v).1) then
    let summed ← VertexLabelKernel.inferCode (Sigma Grade)
      (.compose () (.given right) (.cons (.literal 0 false) (.given sideLabels) .nil))
    let low := fun v => nextTailLine.2 (VertexLabelKernel.pre (CubeSub.close false) v)
    let high := fun v => nextTailLine.2 (VertexLabelKernel.pre (CubeSub.close true) v)
    if interval.equal (weakened.subst (CubeSub.close true)) (nextTailLine.1.subst (CubeSub.close false)) &&
        (VertexLabelKernel.language Bool).equal (fun v => (summed v).1) low then
      let table := fun v => if same : (summed v).1 = high v then
        ⟨high v, cast (congrArg Grade same) (summed v).2⟩
        else ⟨high v, defaultLabel (high v)⟩
      some ((nextTailLine.1.subst (CubeSub.close true), high), table)
    else none
  else none

#guard (runWritten (moving.subst (CubeSub.close true))).map (fun result =>
  (payload (result.2 (fun _ => false)), payload (result.2 (fun _ => true)))) == some (0, 2)
#guard (runWritten .top).isNone

private def runResult : Written := (runWritten (moving.subst (CubeSub.close true))).get (by rfl)

private theorem runResult_exact : runResult = (expectedCode.site, expectedCode.source) := by
  have site : runResult.1 = expectedCode.site := by
    have parameter : runResult.1.1 = expectedCode.site.1 := rfl
    apply Prod.ext parameter
    funext v
    change runResult.1.2 v = (expected v).1
    conv => lhs; rw [vertex_one v]
    unfold expected
    cases v 0 <;> rfl
  have table : runResult.2 = expected := by
    funext v
    conv => lhs; rw [vertex_one v]
    unfold expected
    cases v 0 <;> rfl
  exact Prod.ext site table

theorem executable_exact :
    runWritten (moving.subst (CubeSub.close true)) = nested.inferCode.map (fun code => (code.site, code.source)) := by
  rw [nested_inferCode]
  exact congrArg some runResult_exact

end Example

end NatCubical.Glue.Sections.MovingGlueSigmaKernel
