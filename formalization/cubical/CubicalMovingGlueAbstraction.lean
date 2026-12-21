import CubicalMovingGlueSigmaKernel

namespace NatCubical.Glue.Sections.MovingGlueAbstraction

open BoundSides (CubeSub Dimension)
open AnnotatedJudgementCheck (CodedMap terminalLanguage)
open ComposedKanInference (Family Binary Term)
open MovingFaceGlueInference (stage interval glueType glueFamily glueCodes inverse)
open MovingGluePiKernel (presentation codomain grades tailMap tailLift forgetInterval
  unglueComparison unglueLift unglue_preserves productIso)
open VertexLabelKernel (Vertex pre)

private noncomputable def constantGrade (flag : Bool) : CodedMap interval glueCodes.language where
  map :=
    { apply := fun site => (ProperFaceGlueKernel.pack inverse).apply ⟨site, fun _ => flag⟩
      natural _ sub := (ProperFaceGlueKernel.pack inverse).natural _ sub }
  encode site := (site, fun _ => flag)
  sound _ := rfl

variable {b : Bool → Type} [BEq (Sigma b)] [LawfulBEq (Sigma b)]
variable [BEq ((flag : Bool) → b flag)] [LawfulBEq ((flag : Bool) → b flag)]
variable (fallback : (flag : Bool) → b flag)

private noncomputable abbrev product := presentation fallback
private noncomputable abbrev reference := VertexLabelPiKernel.presentation fallback
private noncomputable abbrev originalTail := VertexLabelSigmaKernel.tail b fallback

/-- An open branch is compiled over the actual Glue section at a
fixed grade, with its full signed parameter still available. -/
noncomputable abbrev branch (flag : Bool) : Family :=
  NamedKernelPullback.pullFamily (product fallback).resultFamily (constantGrade flag)

private noncomputable abbrev branchMap (flag : Bool) :=
  (codomain fallback).family.reindexFamilyMap (constantGrade flag).map

private noncomputable abbrev branchLift (flag : Bool) :=
  (codomain fallback).family.reindexLift (constantGrade flag).map

private abbrev rawLabels (flag : Bool) (value : (branch fallback flag).At d) : Vertex d → b flag :=
  value.2

omit [BEq (Sigma b)] [LawfulBEq (Sigma b)] [BEq ((flag : Bool) → b flag)] [LawfulBEq ((flag : Bool) → b flag)] in
private theorem readPayload {first next : (originalTail fallback).family.total.At d}
    (same : first = next) (v : Vertex d) : HEq (first.2 v) (next.2 v) := by
  cases same
  rfl

private theorem labels_natural (flag : Bool) (value : (branch fallback flag).At d)
    (sub : CubeSub d e) (v : Vertex e) :
    rawLabels fallback flag ((branch fallback flag).restrict value sub) v =
      rawLabels fallback flag value (pre sub v) := by
  have same := ((branchMap fallback flag).value.thenMap (tailMap fallback).value).natural value sub
  exact (eq_of_heq (readPayload fallback same v)).symm

private def chooseGrade (low : b false) (high : b true) : (flag : Bool) → b flag
  | false => low
  | true => high

private theorem pre_compose (sub : CubeSub d e) (next : CubeSub e f) (v : Vertex f) :
    pre sub (pre next v) = pre (sub.thenDo next) v :=
  funext fun i => (VertexLabelKernel.evaluate_subst (sub i) next v).symm

private noncomputable abbrev label (value : glueFamily.At d) : Vertex d → Bool :=
  (grades.map.apply value).2

/-- Evaluate the open body on an arbitrary generalized Glue argument,
using the two actual branch values, and retain that argument literally. -/
noncomputable def body (low : (branch fallback false).At d) (high : (branch fallback true).At d)
    (sub : CubeSub d e) (arg : glueFamily.At e) : (codomain fallback).family.total.At e :=
  ⟨arg, fun v => chooseGrade (rawLabels fallback false low (pre sub v))
    (rawLabels fallback true high (pre sub v)) (label arg v)⟩

/-- The open body is a genuine dependent section. Its incoming cubes
are arbitrary signed substitutions, not merely Boolean point tests. -/
noncomputable def sectionOf (low : (branch fallback false).At d) (high : (branch fallback true).At d) :
    DependentProduct.Section glueType.family.projection (codomain fallback).family.projection low.1 where
  apply sub arg _ := body fallback low high sub arg
  atArgument _ _ _ := rfl
  natural sub arg _ next _ := by
    have head : ((codomain fallback).family.total.restrict (body fallback low high sub arg) next).1 =
        (body fallback low high (sub.thenDo next) (glueFamily.restrict arg next)).1 := rfl
    apply Sigma.ext head
    apply heq_of_eq
    funext v
    change chooseGrade (rawLabels fallback false low (pre sub (pre next v)))
      (rawLabels fallback true high (pre sub (pre next v))) (label arg (pre next v)) =
      chooseGrade (rawLabels fallback false low (pre (sub.thenDo next) v))
        (rawLabels fallback true high (pre (sub.thenDo next) v)) (label arg (pre next v))
    rw [pre_compose]
  congruent {_ _ _} same arg _ _ := by
    apply Sigma.ext (rfl : arg = arg)
    apply heq_of_eq
    funext v
    exact congrArg (fun w => chooseGrade (rawLabels fallback false low w) (rawLabels fallback true high w)
      (label arg v)) (VertexLabelKernel.pre_congruent same v)

noncomputable def abstract (low : (branch fallback false).At d) (high : (branch fallback true).At d) :
    (product fallback).functionFamily.At d :=
  ⟨low.1, sectionOf fallback low high⟩

/-- Literal β on the actual supplied Glue member, with its entire
nonterminal parameter retained in the codomain. -/
theorem beta (low : (branch fallback false).At d) (high : (branch fallback true).At d)
    (arg : glueFamily.At d) (fits : glueType.family.projection.apply arg = low.1) :
    DependentProduct.evaluate (abstract fallback low high) arg fits = body fallback low high CubeSub.identity arg := rfl

theorem abstract_restrict (low : (branch fallback false).At d) (high : (branch fallback true).At d)
    (sub : CubeSub d e) :
    (product fallback).functionFamily.restrict (abstract fallback low high) sub =
      abstract fallback ((branch fallback false).restrict low sub) ((branch fallback true).restrict high sub) := by
  have site : ((product fallback).functionFamily.restrict (abstract fallback low high) sub).1 =
      (abstract fallback ((branch fallback false).restrict low sub) ((branch fallback true).restrict high sub)).1 := rfl
  apply Sigma.ext site
  apply heq_of_eq
  apply DependentProduct.Section.ext
  intro f next arg atBase
  apply Sigma.ext (rfl : arg = arg)
  apply heq_of_eq
  funext v
  change chooseGrade (rawLabels fallback false low (pre (sub.thenDo next) v))
      (rawLabels fallback true high (pre (sub.thenDo next) v)) (label arg v) =
    chooseGrade (rawLabels fallback false ((branch fallback false).restrict low sub) (pre next v))
      (rawLabels fallback true ((branch fallback true).restrict high sub) (pre next v)) (label arg v)
  rw [labels_natural, labels_natural, pre_compose]


private theorem code_table (flag : Bool) (code : (branch fallback flag).Code d) :
    (tailMap fallback).value.apply ((branchMap fallback flag).value.apply ((branch fallback flag).codes.denote code)) =
      (VertexLabelSigmaKernel.tailCodes b fallback).denote code.source.source := by
  have branchRead := (branchLift fallback flag).lift_value (interval.denote code.site)
    ((product fallback).outputs.denote code.source) code.over
  have tailRead := (tailLift fallback).lift_value (glueCodes.denote code.source.site)
    ((VertexLabelSigmaKernel.tailCodes b fallback).denote code.source.source) code.source.over
  exact (congrArg (tailMap fallback).value.apply branchRead).trans tailRead

private theorem code_grade (flag : Bool) (code : (branch fallback flag).Code d) (v : Vertex d) :
    (code.source.source v).1 = flag :=
  (congrArg (fun value : (originalTail fallback).family.total.At d => value.1.2 v)
    (code_table fallback flag code)).symm

private def readCode (flag : Bool) (code : (branch fallback flag).Code d) (v : Vertex d) : b flag :=
  cast (congrArg b (code_grade fallback flag code v)) (code.source.source v).2

private theorem readCode_exact (flag : Bool) (code : (branch fallback flag).Code d) (v : Vertex d) :
    readCode fallback flag code v = rawLabels fallback flag ((branch fallback flag).codes.denote code) v :=
  eq_of_heq ((cast_heq _ _).trans (readPayload fallback (code_table fallback flag code) v).symm)

private noncomputable abbrev projection :=
  DependentProduct.productMap unglueComparison (tailMap fallback) unglueLift

private noncomputable abbrev lift :=
  DependentProduct.productLift unglueComparison (tailMap fallback) unglueLift (tailLift fallback)

private theorem preserves :
    (projection fallback).Preserves (product fallback).functionFamily.type.kan
      (reference fallback).functionFamily.type.kan :=
  DependentProduct.productMap_preserves unglueComparison (tailMap fallback) unglueLift unglue_preserves
    ((originalTail fallback).reindex_preserves grades.map)

private noncomputable def writtenFunction (low : (branch fallback false).Code d)
    (high : (branch fallback true).Code d) : (product fallback).functionFamily.Code d :=
  (⟨low.site, fun v => chooseGrade (readCode fallback false low v) (readCode fallback true high v), rfl⟩ :
    NamedKernelPullback.PullCode forgetInterval (reference fallback).functions d)

private theorem project_code (code : (product fallback).functionFamily.Code d) :
    (projection fallback).value.apply ((product fallback).functions.denote code) =
      (reference fallback).functions.denote code.source := by
  let first := (product fallback).functionFamily.type
  let next := (reference fallback).functionFamily.type
  let value := (product fallback).functions.denote code
  let moved := NamedKernelPullback.pullFamily (reference fallback).functionFamily forgetInterval
  have boundary := Fibrant.reindexIso_forward_project (source := first) (target := next)
    (projection fallback) (lift fallback) (preserves fallback) value
  have read := (productIso fallback).forward_backward (moved.codes.denote code)
  have expected := (next.family.reindexLift forgetInterval.map).lift_value
    (interval.denote code.site) ((reference fallback).functions.denote code.source) code.over
  exact boundary.symm.trans
    ((congrArg (next.family.reindexFamilyMap forgetInterval.map).value.apply read).trans expected)

private theorem project_abstract (low : (branch fallback false).At d) (high : (branch fallback true).At d) :
    (projection fallback).value.apply (abstract fallback low high) =
      VertexLabelPiKernel.denote (fun v => chooseGrade (rawLabels fallback false low v) (rawLabels fallback true high v)) := by
  have site : ((projection fallback).value.apply (abstract fallback low high)).1 = () := Unit.ext _ _
  apply Sigma.ext site
  apply DependentProduct.Section.dependent_ext site
  intro e sub arg over here
  let actual := unglueLift.lift (stage.restrict low.1 sub) arg (Unit.ext _ _)
  have read := unglueLift.lift_value (stage.restrict low.1 sub) arg (Unit.ext _ _)
  exact congrArg (fun (arg : (VertexLabelKernel.family Bool).family.total.At e) =>
    (⟨arg, fun v => chooseGrade (rawLabels fallback false low (pre sub v))
      (rawLabels fallback true high (pre sub v)) (arg.2 v)⟩ : (originalTail fallback).family.total.At e)) read

theorem written_exact (low : (branch fallback false).Code d) (high : (branch fallback true).Code d) :
    (product fallback).functions.denote (writtenFunction fallback low high) =
      abstract fallback ((branch fallback false).codes.denote low) ((branch fallback true).codes.denote high) := by
  apply (lift fallback).ext
  · exact ((product fallback).functions.sound (writtenFunction fallback low high)).symm
  · refine (project_code fallback _).trans ?_
    refine Eq.trans ?_ (project_abstract fallback _ _).symm
    apply congrArg VertexLabelPiKernel.denote
    funext v flag
    cases flag
    · exact readCode_exact fallback false low v
    · exact readCode_exact fallback true high v

/-- Check the full signed context before introducing a dependent
function from the two checked recursive open branches. -/
noncomputable def rule : Binary (branch fallback false) (branch fallback true)
    (product fallback).functionFamily where
  valid low high := low.1 = high.1
  check low high := interval.equal low.site high.site
  check_iff _ _ := interval.equal_iff _ _
  evaluate low high _ := abstract fallback low high
  code low high _ := writtenFunction fallback low high
  sound low high _ := written_exact fallback low high
  valid_restrict same sub := congrArg (fun site => stage.restrict site sub) same
  natural {_ _ low high} _ sub := abstract_restrict fallback low high sub

/-- β also holds on any incoming signed cube before term application. -/
theorem beta_reindexed (low : (branch fallback false).At d) (high : (branch fallback true).At d)
    (sub : CubeSub d e) (arg : glueFamily.At e)
    (fits : glueType.family.projection.apply arg = stage.restrict low.1 sub) :
    DependentProduct.evaluate
      ((product fallback).functionFamily.restrict (abstract fallback low high) sub) arg fits =
      body fallback low high sub arg := by
  have renames : sub.thenDo (CubeSub.identity : CubeSub e e) = sub := cube_right_identity sub
  have before : glueType.family.projection.apply arg = stage.restrict low.1 (sub.thenDo CubeSub.identity) :=
    fits.trans (congrArg (stage.restrict low.1) renames).symm
  change (sectionOf fallback low high).apply (sub.thenDo CubeSub.identity) arg before = _
  exact (sectionOf fallback low high).congruent (fun i truth => congrArg (fun s : CubeSub d e =>
    (s i).erase.eval truth) renames) arg before fits


namespace Example

private abbrev Grade : Bool → Type
  | false => Fin 2
  | true => Fin 3

private instance (flag : Bool) : DecidableEq (Grade flag) := by
  cases flag <;> (unfold Grade; infer_instance)

private abbrev gradeBEq (flag : Bool) : BEq (Grade flag) := inferInstance

private theorem gradeLawful (flag : Bool) : @LawfulBEq (Grade flag) (gradeBEq flag) := by
  unfold gradeBEq
  infer_instance

private instance : BEq ((flag : Bool) → Grade flag) :=
  VertexLabelPiKernel.finiteFunctionBEq [false, true] gradeBEq

private instance : LawfulBEq ((flag : Bool) → Grade flag) :=
  VertexLabelPiKernel.finiteFunctionLawful [false, true] (fun flag => by cases flag <;> simp) gradeBEq gradeLawful

private def defaultLabel : (flag : Bool) → Grade flag
  | false => 0
  | true => 0

private def signed : Dimension 1 := .join (.literal 0 true) (.literal 0 false)

private def moving : Dimension 2 := .meet (.literal 0 true) (signed.subst CubeSub.weaken)

private def branchCode (flag : Bool) (site : Dimension d) (table : Vertex d → Grade flag) :
    (branch defaultLabel flag).Code d :=
  ⟨site, ⟨(site, fun _ => flag), fun v => ⟨flag, table v⟩, rfl⟩, rfl⟩

private noncomputable def low : Term (branch defaultLabel false) 1 :=
  .compose moving (.given (branchCode false .bottom fun _ => 1))
    (.cons (.literal 0 true) (.given (branchCode false moving fun v => if v 0 then 0 else 1)) .nil)

private noncomputable def high (parameter : Dimension 2) : Term (branch defaultLabel true) 1 :=
  .compose parameter (.given (branchCode true .bottom fun _ => 1))
    (.cons (.literal 0 true) (.given (branchCode true parameter fun v => if v 0 then 2 else 1)) .nil)

private noncomputable def abstraction (parameter : Dimension 2) : Term (product defaultLabel).functionFamily 1 :=
  .binary (rule defaultLabel) low (high parameter)

private noncomputable def argument : Term glueFamily 1 :=
  .compose moving (.given (.bottom, fun _ => false))
    (.cons (.literal 0 true) (.given (moving, fun v => v 0)) .nil)

/-- Run recursively checked case branches, abstract them over the
actual moving Glue argument, then perform ordinary dependent application. -/
noncomputable def nested : Term (product defaultLabel).resultFamily 1 :=
  .binary (product defaultLabel).rule (abstraction moving) argument

private noncomputable def field : (product defaultLabel).resultFamily.Field 1 := nested.infer.get (by rfl)

private def expectedLabels (v : Vertex 1) : Sigma Grade := if v 0 then ⟨true, 2⟩ else ⟨false, 1⟩

private def expectedSite : MovingFaceGlueInference.TableCode 1 :=
  (moving.subst (CubeSub.close true), fun v => (expectedLabels v).1)

private def expected : (product defaultLabel).resultFamily.Code 1 :=
  ⟨expectedSite, expectedLabels, rfl⟩

private theorem vertex_one (v : Vertex 1) : v = fun _ => v 0 :=
  funext fun i => Fin.cases rfl (fun past => past.elim0) i

private theorem exact_code : field.code = expected := by
  have site : field.code.site = expected.site := by
    have parameter : field.code.site.1 = expected.site.1 := rfl
    apply Prod.ext parameter
    funext v
    change field.code.site.2 v = (expectedLabels v).1
    conv => lhs; rw [vertex_one v]
    unfold expectedLabels
    cases v 0 <;> rfl
  have source : field.code.source = expected.source := by
    funext v
    change field.code.source v = expectedLabels v
    conv => lhs; rw [vertex_one v]
    unfold expectedLabels
    cases v 0 <;> rfl
  generalize field.code = first at *
  generalize expected = next at *
  cases first
  cases next
  cases site
  cases source
  rfl

theorem nested_inferCode : nested.inferCode = some expected := congrArg some exact_code

/-- Each branch is accepted on its own. Abstracting the two branches
fails if the high branch uses the actual top parameter. -/
theorem mismatched_branch_rejected :
    (high (.literal 0 true)).inferCode.isSome = true ∧
      (abstraction (.literal 0 true)).inferCode = none := ⟨rfl, rfl⟩

theorem nested_terminal
    {state : ReadyCuts.State field.derive.compile.program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial field.derive.compile.program) state)
    (terminal : ReadyCuts.Terminal state) :
    ((state.values field.derive.compile.root).map (cast field.derive.compile.resultType)).map
      Subtype.val = some ((product defaultLabel).outputs.denote expected) := by
  rw [field.derive.terminal reached terminal]
  exact congrArg (fun code => some ((product defaultLabel).outputs.denote code)) exact_code

private def lowLabels : RecursiveKanJudgements.Term (VertexLabelKernel.codes (Fin 2)) 1 :=
  .compose () (.given fun _ => 1)
    (.cons (.literal 0 true) (.given fun v => if v 0 then 0 else 1) .nil)

private def highLabels : RecursiveKanJudgements.Term (VertexLabelKernel.codes (Fin 3)) 1 :=
  .compose () (.given fun _ => 1)
    (.cons (.literal 0 true) (.given fun v => if v 0 then 2 else 1) .nil)

private def argumentLabels : RecursiveKanJudgements.Term (VertexLabelKernel.codes Bool) 1 :=
  .compose () (.given fun _ => false) (.cons (.literal 0 true) (.given fun v => v 0) .nil)

private abbrev Written := MovingFaceGlueInference.TableCode 1 × (Vertex 1 → Sigma Grade)

def runWritten (highParameter : Dimension 2) : Option Written := do
  let param := moving.subst (CubeSub.close true)
  if interval.equal (highParameter.subst (CubeSub.close false)) .bottom &&
      interval.equal param (highParameter.subst (CubeSub.close true)) then
    let lo ← VertexLabelKernel.inferCode (Fin 2) lowLabels
    let hi ← VertexLabelKernel.inferCode (Fin 3) highLabels
    let grades ← VertexLabelKernel.inferCode Bool argumentLabels
    some ((param, grades), fun v => ⟨grades v, chooseGrade (lo v) (hi v) (grades v)⟩)
  else none

private def payload : Sigma Grade → Nat
  | ⟨false, label⟩ => label.val
  | ⟨true, label⟩ => label.val

#guard (runWritten moving).map (fun result =>
  (payload (result.2 (fun _ => false)), payload (result.2 (fun _ => true)))) == some (1, 2)
#guard (runWritten (.literal 0 true)).isNone

private def executed : Written := (runWritten moving).get (by rfl)

private theorem executed_exact : executed = (expected.site, expected.source) := by
  have site : executed.1 = expected.site := by
    have parameter : executed.1.1 = expected.site.1 := rfl
    apply Prod.ext parameter
    funext v
    change executed.1.2 v = (expectedLabels v).1
    conv => lhs; rw [vertex_one v]
    unfold expectedLabels
    cases v 0 <;> rfl
  have table : executed.2 = expectedLabels := by
    funext v
    conv => lhs; rw [vertex_one v]
    unfold expectedLabels
    cases v 0 <;> rfl
  exact Prod.ext site table

theorem executable_exact :
    runWritten moving = nested.inferCode.map (fun code => (code.site, code.source)) := by
  rw [nested_inferCode]
  exact congrArg some executed_exact

end Example

end NatCubical.Glue.Sections.MovingGlueAbstraction
