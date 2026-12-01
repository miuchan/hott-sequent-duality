import CubicalMovingGlueAbstraction
import CubicalRecursiveOpenCutEvaluation

namespace NatCubical.Glue.Sections.FiniteIndexedAbstraction

open BoundSides (CubeSub Dimension)
open AnnotatedJudgementCheck (CodedMap)
open ComposedKanInference (Family Term PiPresentation)
open MovingFaceGlueInference (stage interval)
open MovingGluePiKernel (forgetInterval transportedCodes transportedKernel)
open VertexLabelKernel (Vertex pre)
open ReadyCuts (Rooted)

variable {n : Nat} {b : Fin n → Type}
variable [BEq (Sigma b)] [LawfulBEq (Sigma b)]
variable [BEq ((i : Fin n) → b i)] [LawfulBEq ((i : Fin n) → b i)]
variable (defaultLabel : (i : Fin n) → b i)

private noncomputable abbrev oldDomain := VertexLabelKernel.family (Fin n)
private noncomputable abbrev oldTail := VertexLabelSigmaKernel.tail b defaultLabel
private noncomputable abbrev reference := VertexLabelPiKernel.presentation defaultLabel

/-- The signed ambient parameter is retained even though argument
labels come from a finite vertex carrier. -/
noncomputable abbrev domain (n : Nat) : Family :=
  NamedKernelPullback.pullFamily (VertexLabelPiKernel.domainFamily (Fin n)) forgetInterval

private noncomputable abbrev domainMap (n : Nat) :=
  (oldDomain (n := n)).family.reindexFamilyMap forgetInterval.map

private noncomputable def gradeMap (n : Nat) : CodedMap (domain n).codes.language (VertexLabelKernel.language (Fin n)) where
  map := (domainMap n).value
  encode value := value.source
  sound value := ((oldDomain (n := n)).family.reindexLift forgetInterval.map).lift_value
    (interval.denote value.site) ((VertexLabelKernel.codes (Fin n)).denote value.source) value.over |>.symm

noncomputable abbrev codomain := (oldTail defaultLabel).reindex (gradeMap n).map

noncomputable abbrev resultFamily : Family :=
  NamedKernelPullback.pullFamily (reference defaultLabel).resultFamily (gradeMap n)

private noncomputable abbrev relative :=
  NamedKernelPullback.pullFamily (reference defaultLabel).functionFamily forgetInterval

private noncomputable abbrev productIso :=
  (oldDomain (n := n)).pi_reindexIso (oldTail defaultLabel) forgetInterval.map

/-- This is the actual product after pulling back both the domain
and the dependent codomain, with its chosen composition. -/
noncomputable abbrev functionFamily : Family :=
  ⟨interval, (domain n).type.pi (codomain defaultLabel),
    .pi (domain n).formation (resultFamily defaultLabel).formation,
    transportedCodes (productIso defaultLabel) (relative defaultLabel).codes,
    transportedKernel (productIso defaultLabel) (relative defaultLabel).codes (relative defaultLabel).kernel⟩

private noncomputable def constantGrade (i : Fin n) : CodedMap interval (domain n).codes.language where
  map := ⟨fun site => ⟨site, fun _ => i⟩, fun _ _ => rfl⟩
  encode site := ⟨site, fun _ => i, rfl⟩
  sound _ := rfl

/-- Each branch lives in the actual dependent fibre along its constant
grade section. This includes the full signed context of the branch. -/
noncomputable abbrev branch (i : Fin n) : Family :=
  NamedKernelPullback.pullFamily (resultFamily defaultLabel) (constantGrade i)

private noncomputable abbrev branchMap (i : Fin n) :=
  (codomain defaultLabel).family.reindexFamilyMap (constantGrade i).map

private noncomputable abbrev tailMap :=
  (oldTail defaultLabel).family.reindexFamilyMap (gradeMap n).map

private abbrev labels (i : Fin n) (value : (branch defaultLabel i).At d) : Vertex d → b i :=
  value.2

omit [BEq (Sigma b)] [LawfulBEq (Sigma b)] [BEq ((i : Fin n) → b i)]
  [LawfulBEq ((i : Fin n) → b i)] in
private theorem payload_heq {x y : (oldTail defaultLabel).family.total.At d} (same : x = y) (v : Vertex d) :
    HEq (x.2 v) (y.2 v) := by cases same; rfl

private theorem label_natural (i : Fin n) (value : (branch defaultLabel i).At d) (sub : CubeSub d e)
    (v : Vertex e) :
    labels defaultLabel i ((branch defaultLabel i).restrict value sub) v =
      labels defaultLabel i value (pre sub v) := by
  have moves := ((branchMap defaultLabel i).value.thenMap (tailMap defaultLabel).value).natural value sub
  exact (eq_of_heq (payload_heq defaultLabel moves v)).symm

private theorem pre_compose (sub : CubeSub d e) (next : CubeSub e f) (v : Vertex f) :
    pre sub (pre next v) = pre (sub.thenDo next) v :=
  funext fun i => (VertexLabelKernel.evaluate_subst (sub i) next v).symm

private abbrev Many (d : Nat) := (i : Fin n) → (branch defaultLabel i).At d

/-- The semantic body is indexed by the grade of each actual vertex
of the supplied generalized argument. No default branch is used. -/
noncomputable def body (values : Many defaultLabel d) (sub : CubeSub d e) (argument : (domain n).At e) :
    (codomain defaultLabel).family.total.At e :=
  ⟨argument, fun v => labels defaultLabel (argument.2 v) (values (argument.2 v)) (pre sub v)⟩

noncomputable def sectionOf (site : stage.At d) (values : Many defaultLabel d) :
    DependentProduct.Section (domain n).type.family.projection (codomain defaultLabel).family.projection site where
  apply sub arg _ := body defaultLabel values sub arg
  atArgument _ _ _ := rfl
  natural sub arg _ next _ := by
    have indices :
        ((codomain defaultLabel).family.total.restrict (body defaultLabel values sub arg) next).1 =
          (body defaultLabel values (sub.thenDo next) ((domain n).restrict arg next)).1 := rfl
    apply Sigma.ext indices
    apply heq_of_eq
    funext v
    change labels defaultLabel (arg.2 (pre next v)) (values (arg.2 (pre next v))) (pre sub (pre next v)) =
      labels defaultLabel (arg.2 (pre next v)) (values (arg.2 (pre next v))) (pre (sub.thenDo next) v)
    rw [pre_compose]
  congruent {_ _ _} same arg _ _ := by
    apply Sigma.ext (rfl : arg = arg)
    apply heq_of_eq
    funext v
    exact congrArg (labels defaultLabel (arg.2 v) (values (arg.2 v))) (VertexLabelKernel.pre_congruent same v)

noncomputable def abstract (site : stage.At d) (values : Many defaultLabel d) : (functionFamily defaultLabel).At d :=
  ⟨site, sectionOf defaultLabel site values⟩

/-- β at every incoming signed cube and every actual indexed argument. -/
theorem beta_reindexed (site : stage.At d) (values : Many defaultLabel d)
    (sub : CubeSub d e) (arg : (domain n).At e)
    (fits : (domain n).type.family.projection.apply arg = stage.restrict site sub) :
    DependentProduct.evaluate ((functionFamily defaultLabel).restrict (abstract defaultLabel site values) sub) arg fits =
      body defaultLabel values sub arg := by
  have same : sub.thenDo (CubeSub.identity : CubeSub e e) = sub := cube_right_identity sub
  have before : (domain n).type.family.projection.apply arg = stage.restrict site (sub.thenDo CubeSub.identity) :=
    fits.trans (congrArg (stage.restrict site) same).symm
  change (sectionOf defaultLabel site values).apply (sub.thenDo CubeSub.identity) arg before = _
  exact (sectionOf defaultLabel site values).congruent (fun i truth => congrArg
    (fun s : CubeSub d e => (s i).erase.eval truth) same) arg before fits

theorem abstract_restrict (site : stage.At d) (values : Many defaultLabel d) (sub : CubeSub d e) :
    (functionFamily defaultLabel).restrict (abstract defaultLabel site values) sub =
      abstract defaultLabel (stage.restrict site sub) (fun i => (branch defaultLabel i).restrict (values i) sub) := by
  have index : ((functionFamily defaultLabel).restrict (abstract defaultLabel site values) sub).1 =
      (abstract defaultLabel (stage.restrict site sub) (fun i => (branch defaultLabel i).restrict (values i) sub)).1 := rfl
  apply Sigma.ext index
  apply heq_of_eq
  apply DependentProduct.Section.ext
  intro f next arg _
  apply Sigma.ext (rfl : arg = arg)
  apply heq_of_eq
  funext v
  change labels defaultLabel (arg.2 v) (values (arg.2 v)) (pre (sub.thenDo next) v) =
    labels defaultLabel (arg.2 v) ((branch defaultLabel (arg.2 v)).restrict (values (arg.2 v)) sub) (pre next v)
  rw [label_natural, pre_compose]


private abbrev oldTailCodes := VertexLabelSigmaKernel.tailCodes b defaultLabel

private theorem readBranch (i : Fin n) (code : (branch defaultLabel i).Code d) :
    (tailMap defaultLabel).value.apply ((branchMap defaultLabel i).value.apply ((branch defaultLabel i).codes.denote code)) =
      (oldTailCodes defaultLabel).denote code.source.source := by
  let domain := codomain defaultLabel
  let first := (domain.family.reindexLift (constantGrade i).map).lift_value
    (interval.denote code.site) ((resultFamily defaultLabel).codes.denote code.source) code.over
  let next := ((oldTail defaultLabel).family.reindexLift (gradeMap n).map).lift_value
    ((FiniteIndexedAbstraction.domain n).codes.denote code.source.site)
    ((oldTailCodes defaultLabel).denote code.source.source) code.source.over
  exact (congrArg (tailMap defaultLabel).value.apply first).trans next

private theorem codeGrade (i : Fin n) (code : (branch defaultLabel i).Code d) (v : Vertex d) :
    (code.source.source v).1 = i :=
  (congrArg (fun value : (oldTail defaultLabel).family.total.At d => value.1.2 v)
    (readBranch defaultLabel i code)).symm

private def codeLabel (i : Fin n) (code : (branch defaultLabel i).Code d) (v : Vertex d) : b i :=
  cast (congrArg b (codeGrade defaultLabel i code v)) (code.source.source v).2

private theorem codeLabel_exact (i : Fin n) (code : (branch defaultLabel i).Code d) (v : Vertex d) :
    codeLabel defaultLabel i code v = labels defaultLabel i ((branch defaultLabel i).codes.denote code) v :=
  eq_of_heq ((cast_heq _ _).trans (payload_heq defaultLabel (readBranch defaultLabel i code) v).symm)

private noncomputable abbrev project :=
  (oldDomain (n := n)).reindexedPiMap (oldTail defaultLabel) forgetInterval.map

private noncomputable abbrev lift :=
  (oldDomain (n := n)).reindexedPiLift (oldTail defaultLabel) forgetInterval.map

private abbrev BranchCodes (d : Nat) := (i : Fin n) → (branch defaultLabel i).Code d

/-- The literal parameter is explicit, so this construction includes
an empty finite domain without inventing a distinguished grade. -/
def writtenFunction (site : Dimension d) (codes : BranchCodes defaultLabel d) : (functionFamily defaultLabel).Code d :=
  (⟨site, fun v i => codeLabel defaultLabel i (codes i) v, rfl⟩ :
    NamedKernelPullback.PullCode forgetInterval (reference defaultLabel).functions d)

private theorem project_code (code : (functionFamily defaultLabel).Code d) :
    (project defaultLabel).value.apply ((functionFamily defaultLabel).codes.denote code) =
      (reference defaultLabel).functions.denote code.source := by
  let old := (reference defaultLabel).functionFamily.type
  let member := (functionFamily defaultLabel).codes.denote code
  have boundary := Fibrant.reindexIso_forward_project
    (source := (functionFamily defaultLabel).type) (target := old)
    (project defaultLabel) (lift defaultLabel)
    ((oldDomain (n := n)).reindexedPi_preserves (oldTail defaultLabel) forgetInterval.map) member
  have read := (productIso defaultLabel).forward_backward ((relative defaultLabel).codes.denote code)
  have expected := (old.family.reindexLift forgetInterval.map).lift_value
    (interval.denote code.site) ((reference defaultLabel).functions.denote code.source) code.over
  exact boundary.symm.trans ((congrArg (old.family.reindexFamilyMap forgetInterval.map).value.apply read).trans expected)

private theorem project_abstract (site : stage.At d) (values : Many defaultLabel d) :
    (project defaultLabel).value.apply (abstract defaultLabel site values) =
      VertexLabelPiKernel.denote (fun v i => labels defaultLabel i (values i) v) := by
  have index : ((project defaultLabel).value.apply (abstract defaultLabel site values)).1 = () := Unit.ext _ _
  apply Sigma.ext index
  apply DependentProduct.Section.dependent_ext index
  intro e sub arg _ _
  have read := ((oldDomain (n := n)).family.reindexLift forgetInterval.map).lift_value
    (stage.restrict site sub) arg (Unit.ext _ _)
  exact congrArg (fun (point : (oldDomain (n := n)).family.total.At e) =>
    (⟨point, fun v => labels defaultLabel (point.2 v) (values (point.2 v)) (pre sub v)⟩ :
      (oldTail defaultLabel).family.total.At e)) read

theorem written_exact (site : Dimension d) (codes : BranchCodes defaultLabel d) :
    (functionFamily defaultLabel).codes.denote (writtenFunction defaultLabel site codes) =
      abstract defaultLabel (interval.denote site) (fun i => (branch defaultLabel i).codes.denote (codes i)) := by
  apply (lift defaultLabel).ext
  · exact ((functionFamily defaultLabel).codes.sound (writtenFunction defaultLabel site codes)).symm
  · exact (project_code defaultLabel (writtenFunction defaultLabel site codes)).trans
      ((congrArg VertexLabelPiKernel.denote (funext fun v => funext fun i => codeLabel_exact defaultLabel i (codes i) v)).trans
        (project_abstract defaultLabel (interval.denote site) _).symm)

/-- Every branch is checked against the complete written signed name. -/
def check (site : Dimension d) (codes : BranchCodes defaultLabel d) : Bool :=
  (List.finRange n).all fun i => interval.equal (codes i).site site

theorem check_restrict (site : Dimension d) (codes : BranchCodes defaultLabel d)
    (accepted : check defaultLabel site codes = true) (sub : CubeSub d e) :
    check defaultLabel (interval.rename site sub) (fun i => (branch defaultLabel i).codes.rename (codes i) sub) = true := by
  apply List.all_eq_true.mpr
  intro i _
  change interval.equal (interval.rename (codes i).site sub) (interval.rename site sub) = true
  exact interval.equal_reindex _ _ (List.all_eq_true.mp accepted i (List.mem_finRange i)) sub


universe u

private def sequenceFin : (k : Nat) → {A : Fin k → Type u} →
    ((i : Fin k) → Option (A i)) → Option ((i : Fin k) → A i)
  | 0, _, _ => some (fun i => i.elim0)
  | k+1, _, tasks => (tasks 0).bind fun first =>
    (sequenceFin k (fun i => tasks i.succ)).map (Fin.cases first)

private def collectFin : (k : Nat) → {A : Fin k → Type u} →
    ((i : Fin k) → Rooted (A i)) → Rooted ((i : Fin k) → A i)
  | 0, _, _ => .atom (fun i => i.elim0)
  | k+1, _, tasks => (tasks 0).map₂ (collectFin k (fun i => tasks i.succ)) Fin.cases

private theorem collect_exact : (k : Nat) → {A : Fin k → Type u} →
    (tasks : (i : Fin k) → Rooted (A i)) →
    (collectFin k tasks).canonical = fun i => (tasks i).canonical
  | 0, _, _ => funext fun i => i.elim0
  | k+1, _, tasks => by
    rw [collectFin, Rooted.canonical_map₂, collect_exact]
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

private abbrev BranchFields (d : Nat) := (i : Fin n) → (branch defaultLabel i).Field d

/-- Assemble the finite table from actual scheduled branch fields.
Each branch is allocated once in the gathering graph. -/
noncomputable def build (site : Dimension d) (fields : BranchFields defaultLabel d) :
    (functionFamily defaultLabel).Field d :=
  let codes := fun i => (fields i).code
  let graph := collectFin n (fun i => (fields i).derive.compile)
  ⟨writtenFunction defaultLabel site codes, .ready (graph.map fun values =>
    ⟨abstract defaultLabel (interval.denote site) (fun i => (values i).val),
      (congrArg (abstract defaultLabel (interval.denote site))
        (funext fun i => (values i).property)).trans (written_exact defaultLabel site codes).symm⟩)⟩

theorem build_terminal (site : Dimension d) (fields : BranchFields defaultLabel d)
    {state : ReadyCuts.State (build defaultLabel site fields).derive.compile.program}
    (reaches : ReadyCuts.Reaches (ReadyCuts.initial (build defaultLabel site fields).derive.compile.program) state)
    (terminal : ReadyCuts.Terminal state) :
    ((state.values (build defaultLabel site fields).derive.compile.root).map
      (cast (build defaultLabel site fields).derive.compile.resultType)).map Subtype.val =
      some (abstract defaultLabel (interval.denote site) (fun i => (fields i).derive.compile.canonical.val)) := by
  rw [(build defaultLabel site fields).derive.terminal reaches terminal]
  exact congrArg some ((written_exact defaultLabel site _).trans (congrArg (abstract defaultLabel (interval.denote site))
    (funext fun i => (fields i).derive.compile.canonical.property.symm)))

open ComposedKanInference.NestedSystems (CheckedTerm)
open ComposedKanInference.NestedSystems.OpenPrograms (OpenExpr Environment ReadySchedule)

/-- A finite binder has an explicit signed context and one ordinary
open recursive expression for each argument grade. -/
structure Binder (Γ : List Family) (d : Nat) where
  site : Dimension d
  branches : (i : Fin n) → OpenExpr Γ (branch defaultLabel i) d

/-- Lower actual open expressions at the requested signed map and
environment. Their ordinary variables, systems, composition sides
and recursive cuts use the existing evaluator. The accepted result
is a checked term in the ordinary product family. -/
noncomputable def lowerAt (binder : Binder defaultLabel Γ d) (schedule : ReadySchedule)
    (sub : CubeSub d e) (environment : Environment Γ e) :
    Option (CheckedTerm (functionFamily defaultLabel) e) := do
  let fields ← sequenceFin n (fun i => do
    let checked ← (binder.branches i).evaluate schedule sub environment
    checked.program.infer)
  let site := interval.rename binder.site sub
  if check defaultLabel site (fun i => (fields i).code) then
    let field := build defaultLabel site fields
    some ⟨.known field, field.code, rfl⟩
  else none


private noncomputable def applicationCode (fn : (functionFamily defaultLabel).Code d)
    (arg : (domain n).Code d) : (resultFamily defaultLabel).Code d :=
  ⟨arg, (reference defaultLabel).application fn.source arg.source (Unit.ext _ _), (gradeMap n).sound arg⟩

private theorem application_exact (fn : (functionFamily defaultLabel).Code d) (arg : (domain n).Code d)
    (fits : (domain n).type.family.projection.apply ((domain n).codes.denote arg) =
      ((functionFamily defaultLabel).codes.denote fn).1) :
    (resultFamily defaultLabel).codes.denote (applicationCode defaultLabel fn arg) =
      DependentProduct.evaluate ((functionFamily defaultLabel).codes.denote fn) ((domain n).codes.denote arg) fits := by
  let f := (functionFamily defaultLabel).codes.denote fn
  let a := (domain n).codes.denote arg
  let tailLift := (oldTail defaultLabel).family.reindexLift (gradeMap n).map
  let old := reference defaultLabel
  have result := tailLift.lift_value a (old.outputs.denote (old.application fn.source arg.source (Unit.ext _ _)))
    ((gradeMap n).sound arg)
  apply tailLift.ext
  · exact (DependentProduct.evaluate_at f a fits).symm
  · have evaluateProjected := DependentProduct.productMap_evaluate (domainMap n) (tailMap defaultLabel)
      ((oldDomain (n := n)).family.reindexLift forgetInterval.map) f a fits (Unit.ext _ _)
    exact result.trans ((old.application_sound fn.source arg.source (Unit.ext _ _)).trans
      ((DependentProduct.evaluate_eq (project_code defaultLabel fn).symm ((gradeMap n).sound arg) _ _).trans
        evaluateProjected.symm))

/-- Apply a computed function in the actual dependent product. The
entire signed ambient coordinate is checked before application. -/
noncomputable def applyRule : ComposedKanInference.Binary
    (functionFamily defaultLabel) (domain n) (resultFamily defaultLabel) where
  valid fn arg := (domain n).type.family.projection.apply arg = fn.1
  check fn arg := interval.equal arg.site fn.site
  check_iff fn arg := (interval.equal_iff _ _).trans (by
    exact ⟨fun same => same.trans ((functionFamily defaultLabel).codes.sound fn),
      fun same => same.trans ((functionFamily defaultLabel).codes.sound fn).symm⟩)
  evaluate fn arg fit := DependentProduct.evaluate fn arg fit
  code fn arg _ := applicationCode defaultLabel fn arg
  sound := application_exact defaultLabel
  valid_restrict fit sub :=
    ((domain n).type.family.projection.natural _ sub).symm.trans (congrArg (fun site => stage.restrict site sub) fit)
  natural fit sub := DependentProduct.evaluate_natural _ _ fit sub _


namespace Example

open ComposedKanInference.NestedSystems (Expr)
open ComposedKanInference.NestedSystems.OpenPrograms (canonicalSchedule)

private abbrev Grade (i : Fin 3) := Fin (i.val + 2)

private abbrev gradeBEq (i : Fin 3) : BEq (Grade i) := inferInstance

private theorem gradeLawful (i : Fin 3) : @LawfulBEq (Grade i) (gradeBEq i) := by
  unfold gradeBEq
  infer_instance

private instance : BEq ((i : Fin 3) → Grade i) :=
  VertexLabelPiKernel.finiteFunctionBEq (List.finRange 3) gradeBEq

private instance : LawfulBEq ((i : Fin 3) → Grade i) :=
  VertexLabelPiKernel.finiteFunctionLawful (List.finRange 3) List.mem_finRange gradeBEq gradeLawful

private def zeroLabel (i : Fin 3) : Grade i := ⟨0, by omega⟩
private def upperLabel (i : Fin 3) : Grade i := ⟨i.val+1, by omega⟩

private def signed : Dimension 1 := .join (.literal 0 true) (.literal 0 false)
private def moving : Dimension 2 := .meet (.literal 0 true) (signed.subst CubeSub.weaken)

private def branchDatum (i : Fin 3) (site : Dimension d) (labels : Vertex d → Grade i) :
    (branch zeroLabel i).Code d :=
  ⟨site, ⟨⟨site, fun _ => i, rfl⟩, fun v => ⟨i, labels v⟩, rfl⟩, rfl⟩

private noncomputable def pointwise (i : Fin 3) (parameter : Dimension 2) : Expr (branch zeroLabel i) 1 :=
  .compose parameter (.ordinary (.given (branchDatum i .bottom fun _ => zeroLabel i)))
    (.cons (.literal 0 true)
      (.ordinary (.given (branchDatum i parameter fun v => if v 0 then upperLabel i else zeroLabel i))) .nil)

private noncomputable abbrev Γ := [branch zeroLabel (2 : Fin 3)]

private def empty : Environment [] 1 := fun {_} name => by cases name

private noncomputable def environment (parameter : Dimension 2) : Environment Γ 1 :=
  Environment.extend empty (pointwise 2 parameter)

private noncomputable def openBranch (i : Fin 3) : OpenExpr Γ (branch zeroLabel i) 1 := by
  by_cases known : i = 2
  · subst i
    exact .var .here
  · exact .closed (pointwise i moving)

private noncomputable def binder : Binder zeroLabel Γ 1 :=
  ⟨moving.subst (CubeSub.close true), openBranch⟩

private noncomputable def lowered : CheckedTerm (functionFamily zeroLabel) 1 :=
  (lowerAt zeroLabel binder canonicalSchedule CubeSub.identity (environment moving)).get (by rfl)

/-- The third branch is a genuine open variable supplied by the
surrounding environment. Replacing its site by top is rejected even
though that branch still checks by itself. -/
theorem mismatched_variable_rejected :
    ((pointwise 2 (.literal 0 true)).inferAt CubeSub.identity).isSome = true ∧
      lowerAt zeroLabel binder canonicalSchedule CubeSub.identity (environment (.literal 0 true)) = none :=
  ⟨rfl, rfl⟩

private def reverse : CubeSub 1 1 := fun i => .literal i false

theorem signed_recheck :
    (lowerAt zeroLabel binder canonicalSchedule reverse (Environment.reindex (environment moving) reverse)).isSome = true :=
  rfl

private noncomputable def applied (i : Fin 3) : Term (resultFamily zeroLabel) 1 :=
  .binary (applyRule zeroLabel) lowered.program (.given ⟨moving.subst (CubeSub.close true), fun _ => i, rfl⟩)

private noncomputable def field (i : Fin 3) : (resultFamily zeroLabel).Field 1 :=
  (applied i).infer.get (by
    refine Fin.cases rfl (Fin.cases rfl ?_) i
    exact fun k => Fin.cases rfl (fun impossible => impossible.elim0) k)

private def probe : Vertex 1 := fun _ => true

private def payload (p : Sigma Grade) : Nat := p.2.val

theorem three_indices :
    payload ((field 0).code.source probe) = 1 ∧
    payload ((field 1).code.source probe) = 2 ∧
    payload ((field 2).code.source probe) = 3 := ⟨rfl, rfl, rfl⟩

theorem terminal (i : Fin 3)
    {state : ReadyCuts.State (field i).derive.compile.program}
    (reaches : ReadyCuts.Reaches (ReadyCuts.initial (field i).derive.compile.program) state)
    (done : ReadyCuts.Terminal state) :
    ((state.values (field i).derive.compile.root).map (cast (field i).derive.compile.resultType)).map Subtype.val =
      some ((resultFamily zeroLabel).codes.denote (field i).code) :=
  (field i).derive.terminal reaches done

private def oneBranch (i : Fin 3) : RecursiveKanJudgements.Term (VertexLabelKernel.codes (Grade i)) 1 :=
  .compose () (.given fun _ => zeroLabel i)
    (.cons (.literal 0 true) (.given fun v => if v 0 then upperLabel i else zeroLabel i) .nil)

def runWritten (third : Dimension 2) : Option (List Nat) := do
  if interval.equal (moving.subst (CubeSub.close true)) (third.subst (CubeSub.close true)) then
    (List.finRange 3).mapM fun i =>
      (VertexLabelKernel.inferCode (Grade i) (oneBranch i)).map fun table => (table probe).val
  else none

#guard runWritten moving == some [1, 2, 3]
#guard (runWritten (.literal 0 true)).isNone

theorem executable_exact :
    runWritten moving = some ((List.finRange 3).map fun i => payload ((field i).code.source probe)) := rfl

end Example

end NatCubical.Glue.Sections.FiniteIndexedAbstraction
