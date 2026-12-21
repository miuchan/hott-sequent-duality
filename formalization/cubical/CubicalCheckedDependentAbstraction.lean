import CubicalFiniteIndexedAbstraction
import CubicalRecursiveOpenCutMachine

namespace NatCubical.Glue.Sections.CheckedDependentAbstraction

open BoundSides (CubeSub)
open ComposedKanInference (Family PiPresentation Term)
open ComposedKanInference.NestedSystems (CheckedTerm)
open ComposedKanInference.NestedSystems.OpenPrograms (OpenExpr Environment)
open ReadyCuts (Process)

variable {domain : Family} (presentation : PiPresentation domain)

abbrev Function (d : Nat) := presentation.functionFamily.At d
abbrev Value (d : Nat) := presentation.resultFamily.At d
abbrev Body {d : Nat} (site : domain.context.Code d) :=
  DependentProduct.Section domain.type.family.projection presentation.codomain.family.projection
    (domain.context.denote site)

/-- A certified body observation can ask about any signed incoming cube,
not just a vertex or an identity substitution. -/
structure Probe {d : Nat} (site : domain.context.Code d) where
  dim : Nat
  cube : CubeSub d dim
  arg : domain.Code dim
  fits : domain.type.family.projection.apply (domain.codes.denote arg) =
    domain.context.family.restrict (domain.context.denote site) cube

def Probe.observe {site : domain.context.Code d} (probe : Probe (domain := domain) site)
    (member : Function presentation d) (named : member.1 = domain.context.denote site) : Value presentation probe.dim :=
  member.2.apply probe.cube (domain.codes.denote probe.arg)
    (probe.fits.trans (congrArg (fun name => domain.context.family.restrict name probe.cube) named.symm))

theorem Probe.observe_eq {site : domain.context.Code d} (probe : Probe (domain := domain) site)
    {first next : Function presentation d} (same : first = next)
    (left : first.1 = domain.context.denote site) (right : next.1 = domain.context.denote site) :
    probe.observe presentation first left = probe.observe presentation next right := by
  subst next
  rfl

/-- At a probe, the body is reified by an ordinary open program and
its checked output. Its equation refers to actual dependent evaluation. -/
structure Witness {site : domain.context.Code d} (body : Body presentation site) where
  probe : Probe (domain := domain) site
  context : List Family
  expression : OpenExpr context presentation.resultFamily probe.dim
  environment : Environment context probe.dim
  checked : CheckedTerm presentation.resultFamily probe.dim
  lowers : (expression.process CubeSub.identity environment).result = some checked
  body_exact : presentation.outputs.denote checked.code =
    body.apply probe.cube (domain.codes.denote probe.arg) probe.fits

/-- Finite probes must separate actual functions over the named base.
This is an explicit property of the presentation and the chosen probes. -/
structure Certificate (site : domain.context.Code d) where
  body : Body presentation site
  witnesses : List (Witness presentation body)
  separates : ∀ (first next : Function presentation d)
    (left : first.1 = domain.context.denote site) (right : next.1 = domain.context.denote site),
    (∀ witness ∈ witnesses, witness.probe.observe presentation first left =
      witness.probe.observe presentation next right) → first = next

variable {site : domain.context.Code d} (body : Certificate presentation site)

def semantic : Function presentation d := ⟨domain.context.denote site, body.body⟩

private def baseTest (candidate : presentation.functionFamily.Code d) : Bool :=
  domain.context.equal (presentation.functions.encode candidate) site

private theorem baseTest_iff (candidate : presentation.functionFamily.Code d) :
    baseTest presentation (site := site) candidate = true ↔
      (presentation.functions.denote candidate).1 = domain.context.denote site := by
  unfold baseTest
  rw [domain.context.equal_iff, presentation.functions.sound]
  rfl

private theorem evaluate_restrict (value : Function presentation d)
    (sub : CubeSub d e) (arg : domain.At e)
    (fits : domain.type.family.projection.apply arg = domain.context.family.restrict value.1 sub) :
    DependentProduct.evaluate (presentation.functionFamily.restrict value sub) arg fits =
      value.2.apply sub arg fits := by
  have same : sub.thenDo (CubeSub.identity : CubeSub e e) = sub := cube_right_identity sub
  have before : domain.type.family.projection.apply arg =
      domain.context.family.restrict value.1 (sub.thenDo CubeSub.identity) :=
    fits.trans (congrArg (domain.context.family.restrict value.1) same).symm
  change value.2.apply (sub.thenDo CubeSub.identity) arg before = _
  exact value.2.congruent (fun i truth => congrArg (fun s : CubeSub d e => (s i).erase.eval truth) same) arg before fits

private theorem probe_fits (probe : Probe (domain := domain) site) (candidate : presentation.functionFamily.Code d)
    (named : baseTest presentation (site := site) candidate = true) :
    domain.type.family.projection.apply (domain.codes.denote probe.arg) =
      (presentation.functions.denote (presentation.functions.rename candidate probe.cube)).1 :=
  probe.fits.trans ((congrArg (fun value => domain.context.family.restrict value probe.cube)
    ((baseTest_iff presentation (site := site) candidate).mp named).symm).trans
      (congrArg Sigma.fst (presentation.functions.rename_denote candidate probe.cube)).symm)

private def appliedCode (probe : Probe (domain := domain) site) (candidate : presentation.functionFamily.Code d)
    (named : baseTest presentation (site := site) candidate = true) :
    presentation.resultFamily.Code probe.dim :=
  presentation.application (presentation.functions.rename candidate probe.cube) probe.arg
    (probe_fits presentation probe candidate named)

private theorem observed_code (probe : Probe (domain := domain) site) (candidate : presentation.functionFamily.Code d)
    (named : baseTest presentation (site := site) candidate = true) :
    presentation.outputs.denote (appliedCode presentation probe candidate named) =
      probe.observe presentation (presentation.functions.denote candidate)
        ((baseTest_iff presentation (site := site) candidate).mp named) := by
  refine (presentation.application_sound (presentation.functions.rename candidate probe.cube) probe.arg
    (probe_fits presentation probe candidate named)).trans ?_
  have atPulled : domain.type.family.projection.apply (domain.codes.denote probe.arg) =
      (presentation.functionFamily.restrict (presentation.functions.denote candidate) probe.cube).1 :=
    (probe_fits presentation probe candidate named).trans
      (congrArg Sigma.fst (presentation.functions.rename_denote candidate probe.cube))
  exact (DependentProduct.evaluate_eq (presentation.functions.rename_denote candidate probe.cube) rfl
    (probe_fits presentation probe candidate named) atPulled).trans
    (evaluate_restrict presentation _ _ _ atPulled)

private def probeTest (candidate : presentation.functionFamily.Code d)
    (named : baseTest presentation (site := site) candidate = true)
    (witness : Witness presentation body.body) : Bool :=
  presentation.outputs.equal (appliedCode presentation witness.probe candidate named) witness.checked.code

def check (candidate : presentation.functionFamily.Code d) : Bool :=
  if named : baseTest presentation (site := site) candidate = true then
    body.witnesses.all (probeTest presentation body candidate named)
  else false

/-- Finite checking is sound and complete for the candidate's exact
denotation, given the separately proved semantic separation property. -/
theorem check_iff (candidate : presentation.functionFamily.Code d) :
    check presentation body candidate = true ↔ presentation.functions.denote candidate = semantic presentation body := by
  constructor
  · intro passes
    have named : baseTest presentation (site := site) candidate = true := by
      by_cases found : baseTest presentation (site := site) candidate = true
      · exact found
      · simp [check, found] at passes
    have all : body.witnesses.all (probeTest presentation body candidate named) = true := by
      simpa [check, named] using passes
    apply body.separates _ _ ((baseTest_iff presentation (site := site) candidate).mp named) rfl
    intro witness traded
    have probeEq := (presentation.outputs.equal_iff _ _).mp (List.all_eq_true.mp all witness traded)
    exact (observed_code presentation witness.probe candidate named).symm.trans (probeEq.trans witness.body_exact)
  · intro same
    have named := (baseTest_iff presentation (site := site) candidate).mpr (congrArg Sigma.fst same)
    unfold check
    rw [dite_eq_left named]
    apply List.all_eq_true.mpr
    intro witness _
    apply (presentation.outputs.equal_iff _ _).mpr
    refine (observed_code presentation witness.probe candidate named).trans ?_
    exact (witness.probe.observe_eq presentation same
      ((baseTest_iff presentation (site := site) candidate).mp named) rfl).trans witness.body_exact.symm

/-- β is an equality of the actual indexed results on every signed
incoming cube, including arguments outside the finite probe list. -/
theorem beta (candidate : presentation.functionFamily.Code d) (accepted : check presentation body candidate = true)
    (sub : CubeSub d e) (arg : domain.At e)
    (fits : domain.type.family.projection.apply arg = domain.context.family.restrict (domain.context.denote site) sub)
    (named : domain.type.family.projection.apply arg =
      (presentation.functionFamily.restrict (presentation.functions.denote candidate) sub).1) :
    DependentProduct.evaluate (presentation.functionFamily.restrict (presentation.functions.denote candidate) sub) arg named =
      body.body.apply sub arg fits := by
  have code := (check_iff presentation body candidate).mp accepted
  exact (DependentProduct.evaluate_eq (congrArg (fun f => presentation.functionFamily.restrict f sub) code) rfl _ _).trans
    (evaluate_restrict presentation (semantic presentation body) sub arg fits)

/-- A certified body for the pulled section may use different probes.
Its finite tests still accept the renamed abstraction code. -/
theorem check_reindex (candidate : presentation.functionFamily.Code d) (accepted : check presentation body candidate = true)
    (sub : CubeSub d e) (pulled : Certificate presentation (domain.context.rename site sub))
    (agrees : semantic presentation pulled = presentation.functionFamily.restrict (semantic presentation body) sub) :
    check presentation pulled (presentation.functions.rename candidate sub) = true := by
  apply (check_iff presentation pulled _).mpr
  exact (presentation.functions.rename_denote candidate sub).trans
    ((congrArg (fun stored => presentation.functionFamily.restrict stored sub)
      ((check_iff presentation body candidate).mp accepted)).trans agrees.symm)


open ComposedKanInference.NestedSystems.OpenPrograms.CutReadback (graph)

private abbrev Observed (probe : Probe (domain := domain) site) (candidate : presentation.functionFamily.Code d)
    (named : baseTest presentation (site := site) candidate = true) :=
  {value : Value presentation probe.dim // value = presentation.outputs.denote (appliedCode presentation probe candidate named)}

/-- A probe executes its real open program and then visits the output
graph. Success carries the actual body value and its agreement with
the candidate's compiled application. -/
def runWitness (candidate : presentation.functionFamily.Code d)
    (named : baseTest presentation (site := site) candidate = true) (witness : Witness presentation body.body) :
    Process.{0,0} (Option (Observed presentation witness.probe candidate named)) :=
  (witness.expression.process CubeSub.identity witness.environment).checkedBind fun checked =>
    .visit (graph checked) fun stored =>
      .done (if pass : presentation.outputs.equal (appliedCode presentation witness.probe candidate named) checked.code = true
        then some ⟨stored.val, stored.property.trans ((presentation.outputs.equal_iff _ _).mp pass).symm⟩
        else none)

private theorem witness_success (candidate : presentation.functionFamily.Code d)
    (named : baseTest presentation (site := site) candidate = true) (witness : Witness presentation body.body) :
    (runWitness presentation body candidate named witness).result.isSome = probeTest presentation body candidate named witness := by
  unfold runWitness
  rw [Process.result_checkedBind, witness.lowers]
  change (if pass : _ then some (_ : Observed presentation witness.probe candidate named) else none).isSome = _
  unfold probeTest
  split <;> simp_all

private def scan (candidate : presentation.functionFamily.Code d)
    (named : baseTest presentation (site := site) candidate = true) :
    List (Witness presentation body.body) → Process.{0,0} (Option Unit)
  | [] => .done (some ())
  | witness :: rest =>
    (runWitness presentation body candidate named witness).checkedBind fun _ => scan candidate named rest

private theorem scan_exact (candidate : presentation.functionFamily.Code d)
    (named : baseTest presentation (site := site) candidate = true) (witnesses : List (Witness presentation body.body)) :
    (scan presentation body candidate named witnesses).result =
      if witnesses.all (probeTest presentation body candidate named) then some () else none := by
  induction witnesses with
  | nil => rfl
  | cons witness rest tail =>
    rw [scan, Process.result_checkedBind, List.all_cons]
    have tested := witness_success presentation body candidate named witness
    cases found : (runWitness presentation body candidate named witness).result with
    | none =>
      rw [found] at tested
      have failed : probeTest presentation body candidate named witness = false := tested.symm
      rw [failed]
      rfl
    | some value =>
      rw [found] at tested
      have passed : probeTest presentation body candidate named witness = true := tested.symm
      rw [passed]
      exact tail

private def asChecked (candidate : presentation.functionFamily.Code d) :
    CheckedTerm presentation.functionFamily d :=
  ⟨.given candidate, candidate, rfl⟩

/-- The abstraction compiler uses the explicit ordinary machine. It
checks the signed site and schedules each body probe before accepting. -/
def compile (candidate : presentation.functionFamily.Code d) :
    Process.{1,0} (Option (CheckedTerm presentation.functionFamily d)) :=
  .delay fun _ => if named : baseTest presentation (site := site) candidate = true then
    (scan presentation body candidate named body.witnesses).checkedBind fun _ =>
      .done (some (asChecked presentation candidate))
  else .done none

theorem compile_exact (candidate : presentation.functionFamily.Code d) :
    (compile presentation body candidate).result =
      if check presentation body candidate then some (asChecked presentation candidate) else none := by
  unfold compile check
  by_cases named : baseTest presentation (site := site) candidate = true
  · rw [dite_eq_left named]
    change ((scan presentation body candidate named body.witnesses).checkedBind _).result = _
    rw [Process.result_checkedBind, scan_exact]
    by_cases passes : body.witnesses.all (probeTest presentation body candidate named) = true <;>
      simp [passes, named, Process.result]
  · simp [named, Process.result]

theorem compile_terminal (candidate : presentation.functionFamily.Code d)
    {state : Process.State.{1,0} (Option (CheckedTerm presentation.functionFamily d))}
    (steps : Process.Steps (.prepare (compile presentation body candidate)) state)
    (finished : Process.Terminal state) :
    state = .finished (if check presentation body candidate then some (asChecked presentation candidate) else none) := by
  rw [Process.terminal_output steps finished, Process.run_exact, compile_exact]

/-- The output can be consumed by the existing recursive application
rule, with its actual lowered argument and chosen signed substitution. -/
def applyProcess (candidate : presentation.functionFamily.Code d)
    (argument : OpenExpr context domain d) (sub : CubeSub d e) (environment : Environment context e) :
    Process.{0,0} (Option (Value presentation e)) :=
  (compile presentation body candidate).checkedBind fun function =>
    (argument.process sub environment).checkedBind fun arg =>
      match ComposedKanInference.NestedSystems.certify (.binary presentation.rule (function.program.reindex sub) arg.program) with
      | none => .done none
      | some applied => .visit (graph applied) fun stored => .done (some stored.val)


/-- The application process satisfies β using the actual lowered
argument code. Its result retains the dependent output fibre. -/
theorem applyProcess_beta (candidate : presentation.functionFamily.Code d)
    (accepted : check presentation body candidate = true)
    (argument : OpenExpr context domain d) (sub : CubeSub d e) (environment : Environment context e)
    (checked : CheckedTerm domain e) (lowered : (argument.process sub environment).result = some checked)
    (fits : domain.type.family.projection.apply (domain.codes.denote checked.code) =
      domain.context.family.restrict (domain.context.denote site) sub) :
    (applyProcess presentation body candidate argument sub environment).result =
      some (body.body.apply sub (domain.codes.denote checked.code) fits) := by
  let code := presentation.functions.rename candidate sub
  let arg := domain.codes.denote checked.code
  have base : domain.type.family.projection.apply arg = (presentation.functions.denote code).1 :=
    fits.trans ((congrArg (fun x => domain.context.family.restrict x sub)
      (congrArg Sigma.fst ((check_iff presentation body candidate).mp accepted).symm)).trans
        (congrArg Sigma.fst (presentation.functions.rename_denote candidate sub)).symm)
  let program := Term.binary presentation.rule (.given code) checked.program
  let applied := presentation.application code checked.code base
  have correct : presentation.rule.check code checked.code = true :=
    (presentation.rule.check_iff _ _).mpr base
  have computed : program.inferCode = some applied := by
    unfold program
    simp only [Term.inferCode, checked.accepted, Option.bind_some, Option.bind_eq_bind]
    rw [dite_eq_left correct]
    rfl
  simp only [applyProcess, Process.result_checkedBind, compile_exact, ite_eq_left accepted, Option.bind_some, lowered]
  change (match ComposedKanInference.NestedSystems.certify program with
    | none => Process.done none
    | some ready => Process.visit (graph ready) (fun stored => .done (some stored.val))).result = _
  rw [ComposedKanInference.NestedSystems.OpenPrograms.certify_code computed]
  have later : domain.type.family.projection.apply arg =
      (presentation.functionFamily.restrict (presentation.functions.denote candidate) sub).1 :=
    base.trans (congrArg Sigma.fst (presentation.functions.rename_denote candidate sub))
  exact congrArg some ((graph ⟨program, applied, computed⟩).canonical.property.trans
    ((presentation.application_sound code checked.code base).trans
      ((DependentProduct.evaluate_eq (presentation.functions.rename_denote candidate sub) rfl base later).trans
        (beta presentation body candidate accepted sub arg fits later))))


namespace Example

open VertexLabelKernel (Vertex vertexSub)
open ComposedKanInference (Unary)
open ComposedKanInference.NestedSystems (Expr)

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
private def label (i : Fin 3) : Grade i := ⟨i.val + 1, by omega⟩

private noncomputable abbrev carrier := VertexLabelPiKernel.domainFamily (Fin 3)
noncomputable abbrev model := VertexLabelPiKernel.presentation zeroLabel
private noncomputable abbrev tail := VertexLabelSigmaKernel.tail Grade zeroLabel

private noncomputable def branchRule : Unary carrier model.resultFamily where
  value := ⟨fun arg => ⟨arg, fun v => label (arg.2 v)⟩, fun _ _ => rfl⟩
  code arg v := ⟨arg v, label (arg v)⟩
  sound _ := rfl

private def table : Vertex 0 → (i : Fin 3) → Grade i := fun _ => label

private def empty : Environment [] d := fun {_} name => nomatch name

private noncomputable def variableEnvironment (grade : Vertex d → Fin 3) : Environment [carrier] d :=
  Environment.extend empty (.ordinary (.given grade))

private noncomputable def expression : OpenExpr [carrier] model.resultFamily 0 :=
  .cut (.var .here) (.unary branchRule (.var .here))

private noncomputable def argument : OpenExpr [carrier] carrier 0 := .var .here

private noncomputable def probe (i : Fin 3) : Probe (domain := carrier) (d := 0) (() : Unit) :=
  ⟨0, CubeSub.identity, fun _ => i, Unit.ext _ _⟩

private abbrev sectionBody : Body model (d := 0) (() : Unit) := (VertexLabelPiKernel.denote table).2

private noncomputable def observed (i : Fin 3) : CheckedTerm model.resultFamily 0 :=
  ((expression.process CubeSub.identity (variableEnvironment (fun _ => i))).result).get (by rfl)

private noncomputable def witness (i : Fin 3) : Witness model sectionBody where
  probe := probe i
  context := [carrier]
  expression := expression
  environment := variableEnvironment fun _ => i
  checked := observed i
  lowers := rfl
  body_exact := rfl

private noncomputable abbrev witnesses := (List.finRange 3).map witness

private theorem tail_heq {first next : tail.family.total.At 0} (same : first = next) :
    HEq (first.2 Fin.elim0) (next.2 Fin.elim0) := by
  cases same
  rfl

private def observation (fn : Function model 0) (sub : CubeSub 0 0) (i : Fin 3) : Grade i :=
  let arg : carrier.At 0 := ⟨(), fun _ => i⟩
  let point := fn.2.apply sub arg (Unit.ext _ _)
  let castGrade := congrArg (fun label : carrier.At 0 => label.2 Fin.elim0)
    (fn.2.atArgument sub arg (Unit.ext _ _))
  cast (congrArg Grade castGrade) (point.2 Fin.elim0)

private theorem separates (first next : Function model 0)
    (firstName : first.1 = ()) (nextName : next.1 = ())
    (agrees : ∀ entry ∈ witnesses, entry.probe.observe model first firstName =
      entry.probe.observe model next nextName) : first = next := by
  rw [← VertexLabelPiKernel.denote_read first, ← VertexLabelPiKernel.denote_read next]
  apply congrArg VertexLabelPiKernel.denote
  funext v i
  have read := agrees (witness i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  have atIdentity : vertexSub v = (CubeSub.identity : CubeSub 0 0) := funext fun name => name.elim0
  change observation first (vertexSub v) i = observation next (vertexSub v) i
  rw [atIdentity]
  exact eq_of_heq ((cast_heq _ _).trans ((tail_heq read).trans (cast_heq _ _).symm))

noncomputable def certificate : Certificate model (d := 0) (() : Unit) where
  body := sectionBody
  witnesses := witnesses
  separates := separates

private def wrong : model.functionFamily.Code 0 :=
  fun _ i => if i = 2 then zeroLabel i else label i

def resultCode : model.functionFamily.Code 0 := table

theorem accepted : check model certificate resultCode = true := rfl

theorem bad_candidate_rejected : (compile model certificate wrong).run = none := by
  rw [Process.run_exact, compile_exact]
  rfl

private def generalized (v : Vertex 1) : Fin 3 := if v 0 then 2 else 0

private noncomputable def applied :=
  applyProcess model certificate resultCode argument (fun (i : Fin 0) => i.elim0)
    (variableEnvironment generalized)

private def expected : Value model 1 := ⟨⟨(), generalized⟩, fun v => label (generalized v)⟩

/-- The compiler checks three actual ordinary cuts at dimension zero.
The accepted abstraction then applies to a nonconstant generalized
argument on an incoming one-dimensional cube. -/
theorem generalized_beta : applied.run = some expected := by
  rw [Process.run_exact]
  let sub : CubeSub 0 1 := fun i => i.elim0
  let env : Environment [carrier] 1 := variableEnvironment generalized
  let checked := (argument.process sub env).result.get (by rfl)
  exact applyProcess_beta model certificate resultCode accepted argument sub env checked rfl (Unit.ext _ _)

theorem generalized_terminal {state : Process.State.{0,0} (Option (Value model 1))}
    (steps : Process.Steps (.prepare applied) state) (stopped : Process.Terminal state) :
    state = .finished (some expected) := by
  rw [Process.terminal_output steps stopped, generalized_beta]

end Example


namespace FiniteProbeObstruction

open VertexLabelKernel (Vertex)
open DependentVectors.RecursiveCircle (booleanVertices mem_booleanVertices)

private abbrev Label (_ : Nat) := Bool
private abbrev NatFunction := (VertexLabelPiKernel.PiDisplay Label).total.At 0

structure Observation where
  dim : Nat
  cube : CubeSub 0 dim
  arguments : Vertex dim → Nat

def Observation.read (observation : Observation) (value : NatFunction) :
    (VertexLabelSigmaKernel.tailDisplay Label).total.At observation.dim :=
  value.2.apply observation.cube ⟨(), observation.arguments⟩ (Unit.ext _ _)

private def labels (observation : Observation) : List Nat :=
  (booleanVertices observation.dim).map observation.arguments

private theorem below_bound {value : Nat} (values : List Nat) (listed : value ∈ values) :
    value ≤ values.foldr max 0 := by
  induction values with
  | nil => contradiction
  | cons head rest ih =>
    rcases List.mem_cons.mp listed with same | tail
    · subst head
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih tail) (Nat.le_max_right _ _)

/-- A separating family cannot in general be obtained just by taking
a finite list of representable argument observations. In an infinite
vertex-labelled domain a grade outside every supplied table can
distinguish two actual functions. -/
theorem no_finite_separation (observations : List Observation) :
    ∃ first next : NatFunction, first ≠ next ∧
      ∀ observation ∈ observations, observation.read first = observation.read next := by
  let written := observations.flatMap labels
  let fresh := written.foldr max 0 + 1
  let low : Vertex 0 → (i : Nat) → Label i := fun _ _ => false
  let high : Vertex 0 → (i : Nat) → Label i := fun _ i => decide (i = fresh)
  refine ⟨VertexLabelPiKernel.denote low, VertexLabelPiKernel.denote high, ?_, ?_⟩
  · intro same
    have table := (VertexLabelPiKernel.read_denote low).symm.trans
      ((congrArg VertexLabelPiKernel.read same).trans (VertexLabelPiKernel.read_denote high))
    have tested := congrFun (congrFun table Fin.elim0) fresh
    change false = decide (fresh = fresh) at tested
    simp at tested
  · intro observation seen
    apply Sigma.ext (rfl : (⟨(), observation.arguments⟩ : (VertexLabelKernel.display Nat).total.At observation.dim) = _)
    apply heq_of_eq
    funext v
    have recorded : observation.arguments v ∈ written := List.mem_flatMap.mpr
      ⟨observation, seen, List.mem_map.mpr ⟨v, mem_booleanVertices v, rfl⟩⟩
    have different : observation.arguments v ≠ fresh := by
      have bound := below_bound written recorded
      intro same
      simp only [same, fresh] at bound
      omega
    change false = decide (observation.arguments v = fresh)
    exact (decide_eq_false different).symm

end FiniteProbeObstruction

end NatCubical.Glue.Sections.CheckedDependentAbstraction
