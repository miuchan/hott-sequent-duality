import CubicalDependentAbstractionSynthesis

namespace NatCubical.Glue.Sections.OpenDependentResult

open BoundSides (CubeSub)
open ComposedKanInference (Family PiPresentation)
open ComposedKanInference.NestedSystems (CheckedTerm)
open ComposedKanInference.NestedSystems.OpenPrograms (OpenExpr Environment canonicalSchedule)
open ComposedKanInference.NestedSystems.OpenPrograms.CutReadback (capture graph)
open JudgementCompiler (ValueAt)
open ScheduledRussellProducts (Small)
open RecursiveKanJudgements (Codes Kernel)
open NamedKernelPullback (cubeLanguage namedMap pullFamily)
open ReadyCuts (Process)

/-- The result type is a displayed family on the whole ordinary
argument object, with its exact presented operation. -/
structure Motive (domain : Family) where
  type : Small domain.type.family.total
  formation : FormationCompiler.Derivation domain.type.family.total type
  codes : Codes domain.codes.language type
  kernel : Kernel codes

namespace Motive

variable {domain : Family}

def ofProduct (input : PiPresentation domain) : Motive domain :=
  ⟨input.codomain, input.formation, input.outputs, input.outputKernel⟩

abbrev family (motive : Motive domain) : Family :=
  ⟨domain.codes.language, motive.type, motive.formation, motive.codes, motive.kernel⟩

abbrev Stored (code : domain.Code e) := ValueAt (domain.codes.denote code)

abbrev named {code : domain.Code e} (argument : Stored code) :
    AnnotatedJudgementCheck.CodedMap (cubeLanguage e) domain.codes.language :=
  namedMap (old := domain.codes.language) code argument.val argument.property.symm

def selected (motive : Motive domain) {code : domain.Code e} (argument : Stored code) : Family :=
  pullFamily motive.family (named argument)

theorem selected_code (motive : Motive domain) {code : domain.Code e} (argument : Stored code) :
    (motive.selected argument).type = motive.type.classify.apply argument.val := rfl

end Motive

variable {domain : Family} (motive : Motive domain)

/-- The result keeps the actual argument, the selected member, and
its code in the named family at the generic cube. -/
structure Result (e : Nat) where
  argCode : domain.Code e
  argument : Motive.Stored argCode
  payload : motive.family.Code e
  code : (motive.selected argument).Code e
  member : (motive.selected argument).At e
  atGeneric : ((motive.selected argument).type.family.projection.apply member) = genericCube e
  reified : (motive.selected argument).codes.denote code = member
  back : (motive.type.family.reindexFamilyMap (nameMap argument.val)).value.apply member =
    motive.codes.denote payload

def Result.project (result : Result motive e) : motive.family.At e :=
  (motive.type.family.reindexFamilyMap (nameMap result.argument.val)).value.apply result.member

/-- Subsequent ordinary computations can use the code and actual
stored member in the selected family, without copying the earlier cut. -/
def Result.capture (result : Result motive e) : ComposedKanInference.Term (motive.selected result.argument) e :=
  .known ⟨result.code, .ready (.atom ⟨result.member, result.reified.symm⟩)⟩

/-- The projected result belongs to the fibre of the actual stored
argument, not just to a type with the same finite code. -/
theorem Result.atArgument (result : Result motive e) :
    motive.type.family.projection.apply result.project = result.argument.val := by
  let comparison := motive.type.family.reindexFamilyMap (nameMap result.argument.val)
  exact (comparison.over result.member).trans
    ((congrArg (nameMap result.argument.val).apply result.atGeneric).trans (nameMap_generic result.argument.val))

def pairAt (arg : CheckedTerm domain e) (stored : Motive.Stored arg.code)
    (body : CheckedTerm motive.family e) :=
  NamedKernelPullback.checkPair (Motive.named stored) motive.codes CubeSub.identity body.code

theorem pairAt_iff (arg : CheckedTerm domain e) (stored : Motive.Stored arg.code)
    (body : CheckedTerm motive.family e) :
    (pairAt motive arg stored body).isSome = true ↔
      motive.type.family.projection.apply (motive.codes.denote body.code) = stored.val := by
  let translated := (Motive.named stored).encode CubeSub.identity
  have exactIndex : domain.codes.language.denote translated = stored.val :=
    ((Motive.named stored).sound CubeSub.identity).trans (nameMap_generic stored.val)
  have exactPayload : domain.codes.language.denote (motive.codes.encode body.code) =
      motive.type.family.projection.apply (motive.codes.denote body.code) := motive.codes.sound _
  have compared := domain.codes.language.equal_iff (motive.codes.encode body.code) translated
  rw [exactIndex, exactPayload] at compared
  unfold pairAt NamedKernelPullback.checkPair
  by_cases checked : domain.codes.language.equal (motive.codes.encode body.code) translated = true
  · rw [dite_eq_left checked]
    exact ⟨fun _ => compared.mp checked, fun _ => rfl⟩
  · rw [dite_eq_right checked]
    exact ⟨fun impossible => False.elim (Bool.noConfusion impossible),
      fun exact => (checked (compared.mpr exact)).elim⟩

/-- Lift the actual body read with the checked incidence at the newly
named cube. The code check and the actual lift name the same member. -/
def land (arg : CheckedTerm domain e) (stored : Motive.Stored arg.code)
    (body : CheckedTerm motive.family e)
    (paired : NamedKernelPullback.PullCode (Motive.named stored) motive.codes e)
    (atPoint : paired.site = (CubeSub.identity : CubeSub e e)) (sameCode : paired.source = body.code)
    (value : ValueAt (motive.codes.denote body.code)) : Result motive e := by
  let lifting := motive.type.family.reindexLift (nameMap stored.val)
  have projectedAt : motive.type.family.projection.apply value.val = (nameMap stored.val).apply (genericCube e) :=
    (congrArg motive.type.family.projection.apply (value.property.trans (congrArg motive.codes.denote sameCode).symm)).trans
      (paired.over.trans (congrArg (fun site => (nameMap stored.val).apply ((cubeLanguage e).denote site)) atPoint))
  let member := lifting.lift (genericCube e) value.val projectedAt
  refine ⟨arg.code, stored, body.code, paired, member, lifting.lift_parameter _ _ _, ?_, ?_⟩
  · apply lifting.ext
    · exact (lifting.lift_parameter _ _ paired.over).trans
        ((congrArg (cubeLanguage e).denote atPoint).trans (lifting.lift_parameter _ _ projectedAt).symm)
    · exact (lifting.lift_value _ _ paired.over).trans
        ((congrArg motive.codes.denote sameCode).trans (value.property.symm.trans (lifting.lift_value _ _ projectedAt).symm))
  · exact (lifting.lift_value _ _ _).trans value.property

/-- An open cut with a result family indexed by the ordinary argument.
The written body is checked in the total displayed family. -/
structure Source (Γ : List Family) (d : Nat) where
  argument : OpenExpr Γ domain d
  body : OpenExpr (domain :: Γ) motive.family d

theorem pair_data (arg : CheckedTerm domain e) (stored : Motive.Stored arg.code)
    (body : CheckedTerm motive.family e)
    {pair : NamedKernelPullback.PullCode (Motive.named stored) motive.codes e}
    (found : pairAt motive arg stored body = some pair) :
    pair.site = (CubeSub.identity : CubeSub e e) ∧ pair.source = body.code := by
  unfold pairAt NamedKernelPullback.checkPair at found
  split at found
  · cases Option.some.inj found
    exact ⟨rfl, rfl⟩
  · contradiction

private def finalGraph (arg : CheckedTerm domain e) (stored : Motive.Stored arg.code)
    (checked : CheckedTerm motive.family e) : Process.{0,0} (Option (Result motive e)) :=
  if available : (pairAt motive arg stored checked).isSome = true then
    let pair := (pairAt motive arg stored checked).get available
    let facts := pair_data motive arg stored checked (Option.some_get available).symm
    .visit (graph checked) fun value => .done (some (land motive arg stored checked pair facts.1 facts.2 value))
  else .done none

/-- Select the actual argument first, before reading the body graph
and forming its checked value at the selected Russell type. -/
def execute (source : Source motive Γ d)
    (context : Environment Γ d) (sub : CubeSub d e) : Process.{0,0} (Option (Result motive e)) :=
  let current : Environment Γ e := Environment.reindex context sub
  (source.argument.process sub current).checkedBind fun arg =>
    .visit (graph arg) fun stored =>
      (source.body.process sub (Environment.extend current (capture arg stored))).checkedBind (finalGraph motive arg stored)


open ComposedKanInference.NestedSystems.OpenPrograms (related_members)
open ComposedKanInference.NestedSystems.OpenPrograms.CutReadback (capture_infer)

abbrev Reading (e : Nat) := domain.At e × motive.family.At e

def Result.read (stored : Result motive e) : Reading motive e :=
  (stored.argument.val, stored.project)

private def indexTest (arg : domain.Code e) (value : motive.family.Code e) : Bool :=
  domain.codes.language.equal (motive.codes.encode value) arg

private theorem indexTest_iff (arg : domain.Code e) (value : motive.family.Code e) :
    indexTest motive arg value = true ↔
      motive.type.family.projection.apply (motive.codes.denote value) = domain.codes.denote arg := by
  rw [indexTest, domain.codes.language.equal_iff, motive.codes.sound]

private def codeRead (arg : domain.Code e) (value : motive.family.Code e) : Option (Reading motive e) :=
  if indexTest motive arg value then some (domain.codes.denote arg, motive.codes.denote value) else none

private theorem codeRead_congr {first next : domain.Code e} {low high : motive.family.Code e}
    (same : domain.codes.denote first = domain.codes.denote next)
    (result : motive.codes.denote low = motive.codes.denote high) :
    codeRead motive first low = codeRead motive next high := by
  have tested : indexTest motive first low = indexTest motive next high := by
    apply Bool.eq_iff_iff.mpr
    rw [indexTest_iff, indexTest_iff, same, result]
  unfold codeRead
  rw [tested, same, result]

private theorem final_read (arg : CheckedTerm domain e) (stored : Motive.Stored arg.code)
    (body : CheckedTerm motive.family e) :
    (finalGraph motive arg stored body).result.map (Result.read motive) = codeRead motive arg.code body.code := by
  unfold finalGraph
  by_cases available : (pairAt motive arg stored body).isSome = true
  · rw [dite_eq_left available]
    have named : indexTest motive arg.code body.code = true :=
      (indexTest_iff motive arg.code body.code).mpr
        (((pairAt_iff motive arg stored body).mp available).trans stored.property)
    rw [codeRead, ite_eq_left named]
    let view := (pairAt motive arg stored body).get available
    let facts := pair_data motive arg stored body (Option.some_get available).symm
    let result := land motive arg stored body view facts.1 facts.2 (graph body).canonical
    change some (result.read) = _
    exact congrArg some (Prod.ext stored.property result.back)
  · rw [dite_eq_right available]
    have missing : indexTest motive arg.code body.code ≠ true := fun passes => available
      ((pairAt_iff motive arg stored body).mpr
        (((indexTest_iff motive arg.code body.code).mp passes).trans stored.property.symm))
    simp [codeRead, missing, Process.result]

private theorem open_read {target : Family} (term : OpenExpr Γ target d)
    (context : Environment Γ d) (sub : CubeSub d e) :
    ((term.process sub (Environment.reindex context sub)).result.map
      (fun checked => target.codes.denote checked.code)) = (term.inferAt context sub).map target.codes.denote := by
  rw [term.process_exact]
  simpa only [OpenExpr.inferAt, ComposedKanInference.NestedSystems.Expr.inferAt, Option.map_map, Function.comp_def]
    using related_members (term.evaluate_exact canonicalSchedule sub (Environment.along_reindex context sub))

def bodyEnvironment (source : Source motive Γ d) (context : Environment Γ d) : Environment (domain :: Γ) d :=
  Environment.extend context (source.argument.instantiate context)

private theorem pull_environment (source : Source motive Γ d) (context : Environment Γ d) (sub : CubeSub d e)
    (arg : CheckedTerm domain e) (stored : Motive.Stored arg.code)
    (code : domain.Code e) (accepted : source.argument.inferAt context sub = some code)
    (same : domain.codes.denote arg.code = domain.codes.denote code) :
    Environment.Along (bodyEnvironment motive source context)
      (Environment.extend (Environment.reindex context sub) (capture arg stored)) sub := by
  intro family index f probe
  cases index with
  | here =>
    obtain ⟨next, acceptedNext, semantics⟩ := source.argument.inferAt_stable context sub probe accepted
    change ((capture arg stored).inferAt probe).map domain.codes.denote =
      (source.argument.inferAt context (sub.thenDo probe)).map domain.codes.denote
    rw [capture_infer, acceptedNext, Option.map_some, Option.map_some, domain.codes.rename_denote, semantics, same]
  | there previous => exact Environment.along_reindex context sub previous probe

private theorem body_read (source : Source motive Γ d) (context : Environment Γ d) (sub : CubeSub d e)
    (arg : CheckedTerm domain e) (stored : Motive.Stored arg.code)
    (code : domain.Code e) (accepted : source.argument.inferAt context sub = some code)
    (same : domain.codes.denote arg.code = domain.codes.denote code) :
    ((source.body.process sub (Environment.extend (Environment.reindex context sub) (capture arg stored))).result.map
      (fun checked => motive.codes.denote checked.code)) =
      (source.body.inferAt (bodyEnvironment motive source context) sub).map motive.codes.denote := by
  rw [source.body.process_exact]
  simpa only [OpenExpr.inferAt, ComposedKanInference.NestedSystems.Expr.inferAt, Option.map_map, Function.comp_def]
    using related_members (source.body.evaluate_exact canonicalSchedule sub
      (pull_environment motive source context sub arg stored code accepted same))

/-- The usual principal-cut substitution, with the additional exact
incidence check in the dependent result motive. -/
def principal (source : Source motive Γ d) (context : Environment Γ d) (sub : CubeSub d e) :
    Option (Reading motive e) := do
  let arg ← source.argument.inferAt context sub
  let out ← source.body.inferAt (bodyEnvironment motive source context) sub
  codeRead motive arg out

theorem beta (source : Source motive Γ d) (context : Environment Γ d) (sub : CubeSub d e) :
    (execute motive source context sub).run.map (Result.read motive) = principal motive source context sub := by
  rw [Process.run_exact]
  have read := open_read source.argument context sub
  unfold execute principal
  rw [Process.result_checkedBind]
  cases lowered : (source.argument.process sub (Environment.reindex context sub)).result with
  | none =>
    rw [lowered] at read
    cases raw : source.argument.inferAt context sub with
    | none => rfl
    | some code => rw [raw] at read; contradiction
  | some arg =>
    rw [lowered] at read
    cases raw : source.argument.inferAt context sub with
    | none => rw [raw] at read; contradiction
    | some code =>
      rw [raw] at read
      let stored := (graph arg).canonical
      let continuation := source.body.process sub (Environment.extend (Environment.reindex context sub) (capture arg stored))
      have reads := body_read motive source context sub arg stored code raw (Option.some.inj read)
      change (continuation.checkedBind (finalGraph motive arg stored)).result.map (Result.read motive) =
        ((source.body.inferAt (bodyEnvironment motive source context) sub).bind (codeRead motive code))
      rw [Process.result_checkedBind]
      cases ran : continuation.result with
      | none =>
        change continuation.result.map _ = _ at reads
        rw [ran] at reads
        cases written : source.body.inferAt (bodyEnvironment motive source context) sub with
        | none => rfl
        | some => rw [written] at reads; contradiction
      | some checked =>
        change continuation.result.map _ = _ at reads
        rw [ran] at reads
        cases written : source.body.inferAt (bodyEnvironment motive source context) sub with
        | none => rw [written] at reads; contradiction
        | some exact =>
          rw [written] at reads
          change (finalGraph motive arg stored checked).result.map (Result.read motive) = codeRead motive code exact
          rw [final_read]
          exact codeRead_congr motive (Option.some.inj read) (Option.some.inj reads)


theorem principal_some (source : Source motive Γ d) (context : Environment Γ d) (sub : CubeSub d e)
    (value : Reading motive e) :
    principal motive source context sub = some value ↔
      ∃ arg out, source.argument.inferAt context sub = some arg ∧
        source.body.inferAt (bodyEnvironment motive source context) sub = some out ∧
        motive.type.family.projection.apply (motive.codes.denote out) = domain.codes.denote arg ∧
        value = (domain.codes.denote arg, motive.codes.denote out) := by
  simp only [principal, Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨arg, checked, out, bodyChecked, read⟩
    have accepted : indexTest motive arg out = true := by
      by_cases passes : indexTest motive arg out = true
      · exact passes
      · simp [codeRead, passes] at read
    rw [codeRead, ite_eq_left accepted] at read
    exact ⟨arg, out, checked, bodyChecked, (indexTest_iff motive arg out).mp accepted,
      (Option.some.inj read).symm⟩
  · rintro ⟨arg, out, checked, bodyChecked, accepted, read⟩
    refine ⟨arg, checked, out, bodyChecked, ?_⟩
    rw [codeRead, ite_eq_left ((indexTest_iff motive arg out).mpr accepted), read]

/-- Signed rechecking restricts both actual coordinates and the
entire selected Russell type, including its chosen Kan operation. -/
theorem recheck (source : Source motive Γ d) (context : Environment Γ d)
    (sub : CubeSub d e) (probe : CubeSub e f) {result : Result motive e}
    (computed : (execute motive source context sub).run = some result) :
    ∃ pulled : Result motive f,
      (execute motive source context (sub.thenDo probe)).run = some pulled ∧
      pulled.argument.val = domain.restrict result.argument.val probe ∧
      pulled.project = motive.family.restrict result.project probe ∧
      (motive.selected result.argument).type.reindex (cubeMap probe) = (motive.selected pulled.argument).type := by
  have read := beta motive source context sub
  rw [computed] at read
  obtain ⟨first, next, acceptedFirst, acceptedNext, incidence, before⟩ :=
    (principal_some motive source context sub (result.read motive)).mp read.symm
  obtain ⟨a, checkedA, aMeaning⟩ := source.argument.inferAt_stable context sub probe acceptedFirst
  obtain ⟨b, checkedB, bMeaning⟩ := source.body.inferAt_stable
    (bodyEnvironment motive source context) sub probe acceptedNext
  have lifted : motive.type.family.projection.apply (motive.codes.denote b) = domain.codes.denote a :=
    (congrArg motive.type.family.projection.apply bMeaning).trans
      ((motive.type.family.projection.natural (motive.codes.denote next) probe).symm.trans
        ((congrArg (fun value => domain.restrict value probe) incidence).trans aMeaning.symm))
  have aActual : domain.codes.denote a = domain.restrict result.argument.val probe :=
    aMeaning.trans (congrArg (fun value => domain.restrict value probe) (congrArg Prod.fst before).symm)
  have bActual : motive.codes.denote b = motive.family.restrict result.project probe :=
    bMeaning.trans (congrArg (fun value => motive.family.restrict value probe) (congrArg Prod.snd before).symm)
  have accepted : principal motive source context (sub.thenDo probe) =
      some (domain.codes.denote a, motive.codes.denote b) :=
    (principal_some motive source context (sub.thenDo probe) _).mpr ⟨a, b, checkedA, checkedB, lifted, rfl⟩
  have run := (beta motive source context (sub.thenDo probe)).trans accepted
  obtain ⟨pulled, found, output⟩ := Option.map_eq_some_iff.mp run
  have actualArgument := (congrArg Prod.fst output).trans aActual
  have actualResult := (congrArg Prod.snd output).trans bActual
  refine ⟨pulled, found, actualArgument, actualResult, ?_⟩
  change (motive.type.reindex (nameMap result.argument.val)).reindex (cubeMap probe) =
    motive.type.reindex (nameMap pulled.argument.val)
  exact (motive.type.reindex_compose (nameMap result.argument.val) (cubeMap probe)).trans
    ((congrArg motive.type.reindex (nameMap_restrict result.argument.val probe).symm).trans
      (congrArg motive.type.classify.apply actualArgument.symm))

theorem terminal_read (source : Source motive Γ d) (context : Environment Γ d) (sub : CubeSub d e)
    {state : Process.State.{0,0} (Option (Result motive e))}
    (steps : Process.Steps (.prepare (execute motive source context sub)) state)
    (terminal : Process.Terminal state) :
    ∃ output, state = .finished output ∧ output.map (Result.read motive) = principal motive source context sub :=
  ⟨_, Process.terminal_output steps terminal, beta motive source context sub⟩


namespace Example

open VertexLabelKernel (Vertex)
open ComposedKanInference (Term)
open ComposedKanInference.NestedSystems (Expr)
open MovingFaceGlueInference (glueFamily glueCodes)
open MovingGluePiKernel (forgetInterval)

private abbrev Grade : Bool → Type
  | false => Fin 1
  | true => Fin 3

private instance (grade : Bool) : DecidableEq (Grade grade) := by
  cases grade <;> (unfold Grade; infer_instance)
private abbrev gradeBEq (grade : Bool) : BEq (Grade grade) := inferInstance
private theorem gradeLawful (grade : Bool) : @LawfulBEq (Grade grade) (gradeBEq grade) := by
  unfold gradeBEq
  infer_instance

private instance : BEq ((grade : Bool) → Grade grade) :=
  VertexLabelPiKernel.finiteFunctionBEq [false, true] gradeBEq
private instance : LawfulBEq ((grade : Bool) → Grade grade) :=
  VertexLabelPiKernel.finiteFunctionLawful [false, true] (fun grade => by cases grade <;> simp) gradeBEq gradeLawful

private def fallback : (flag : Bool) → Grade flag
  | false => 0
  | true => 0

private def upper : (flag : Bool) → Grade flag
  | false => 0
  | true => 2

private noncomputable abbrev product := MovingGluePiKernel.presentation fallback
private noncomputable abbrev resultMotive := Motive.ofProduct product
private noncomputable abbrev Γ := [product.functionFamily, glueFamily]

private def signed : BoundSides.Dimension 1 := .join (.literal 0 true) (.literal 0 false)
private def moving : BoundSides.Dimension 2 := .meet (.literal 0 true) (signed.subst CubeSub.weaken)

private noncomputable def argumentValue : Term glueFamily 1 :=
  .compose moving (.given (.bottom, fun _ => false))
    (.cons (.literal 0 true) (.given (moving, fun v => v 0)) .nil)

private noncomputable def functionCode (site : BoundSides.Dimension d)
    (table : VertexLabelPiKernel.FunctionTable Grade d) : product.functionFamily.Code d :=
  (⟨site, table, rfl⟩ :
    NamedKernelPullback.PullCode forgetInterval (VertexLabelPiKernel.presentation fallback).functions d)

private noncomputable def functionValue : Term product.functionFamily 1 :=
  .compose moving (.given (functionCode .bottom fun _ => fallback))
    (.cons (.literal 0 true) (.given (functionCode moving fun v => if v 0 then upper else fallback)) .nil)

private def empty : Environment [] 1 := fun {_} name => nomatch name

private noncomputable def environment : Environment Γ 1 :=
  Environment.extend (Environment.extend empty (Expr.ordinary argumentValue)) (Expr.ordinary functionValue)

private noncomputable def source : Source resultMotive Γ 1 where
  argument := .cut (.var (.there .here)) (.var .here)
  body := .binary product.rule (.var (.there .here)) (.var .here)

private noncomputable def execution := execute resultMotive source environment CubeSub.identity

private theorem computes : execution.run.isSome = true := by
  have same := congrArg Option.isSome (beta resultMotive source environment CubeSub.identity)
  rw [Option.isSome_map] at same
  exact same.trans rfl

private noncomputable def result : Result resultMotive 1 := execution.run.get computes
private theorem result_found : execution.run = some result := (Option.some_get computes).symm

private noncomputable def lexicalArg : glueFamily.Code 1 :=
  (source.argument.inferAt environment CubeSub.identity).get (by rfl)

private noncomputable def lexicalBody : resultMotive.family.Code 1 :=
  (source.body.inferAt (bodyEnvironment resultMotive source environment) CubeSub.identity).get (by rfl)

/-- The body is higher order. It applies an ordinary function read
from the open environment to the computed and stored Glue argument. -/
theorem higher_order_beta :
    result.read resultMotive = (glueCodes.denote lexicalArg, resultMotive.codes.denote lexicalBody) := by
  have exactRead := beta resultMotive source environment CubeSub.identity
  change execution.run.map (Result.read resultMotive) = _ at exactRead
  rw [result_found] at exactRead
  exact Option.some.inj exactRead

theorem changed_grades :
    (lexicalArg.2 (fun _ => false) = false) ∧ (lexicalArg.2 (fun _ => true) = true) ∧
    lexicalBody.source (fun _ => false) = ⟨false, 0⟩ ∧ lexicalBody.source (fun _ => true) = ⟨true, 2⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

private def reversal : CubeSub 1 1 := fun i => .literal i false

theorem signed_recheck :
    ∃ next : Result resultMotive 1,
      (execute resultMotive source environment (CubeSub.identity.thenDo reversal)).run = some next ∧
      next.argument.val = glueFamily.restrict result.argument.val reversal ∧
      next.project = resultMotive.family.restrict result.project reversal ∧
      (resultMotive.selected result.argument).type.reindex (cubeMap reversal) =
        (resultMotive.selected next.argument).type :=
  recheck resultMotive source environment CubeSub.identity reversal result_found


/-- The actual selected closed fibres differ on the two incoming
vertices, even though both are obtained by rechecking the same open
source and its same previously computed higher-order argument. -/
theorem selected_fibres :
    ∃ left right : Result resultMotive 0,
      (execute resultMotive source environment (CubeSub.identity.thenDo (CubeSub.close false))).run = some left ∧
      (execute resultMotive source environment (CubeSub.identity.thenDo (CubeSub.close true))).run = some right ∧
      ((resultMotive.selected left.argument).type.family.fibre (genericCube 0)) = (Vertex 0 → Fin 1) ∧
      ((resultMotive.selected right.argument).type.family.fibre (genericCube 0)) = (Vertex 0 → Fin 3) := by
  obtain ⟨left, foundLeft, namedLeft, _, _⟩ :=
    recheck resultMotive source environment CubeSub.identity (CubeSub.close false) result_found
  obtain ⟨right, foundRight, namedRight, _, _⟩ :=
    recheck resultMotive source environment CubeSub.identity (CubeSub.close true) result_found
  have argExact : result.argument.val = glueCodes.denote lexicalArg := congrArg Prod.fst higher_order_beta
  refine ⟨left, right, foundLeft, foundRight, ?_, ?_⟩
  · change resultMotive.type.family.fibre ((nameMap left.argument.val).apply (genericCube 0)) = _
    rw [nameMap_generic, namedLeft, argExact]
    rfl
  · change resultMotive.type.family.fibre ((nameMap right.argument.val).apply (genericCube 0)) = _
    rw [nameMap_generic, namedRight, argExact]
    rfl

private noncomputable def wrongBody : Source resultMotive Γ 1 where
  argument := source.argument
  body := .binary product.rule (.var (.there .here))
    (.closed (.ordinary (.given (moving.subst (CubeSub.close true), fun _ => true))))

/-- The body still checks as an ordinary application. The dependent
cut rejects its member because it belongs to a different argument. -/
theorem wrong_argument_rejected :
    (wrongBody.body.inferAt (bodyEnvironment resultMotive wrongBody environment) CubeSub.identity).isSome = true ∧
      (execute resultMotive wrongBody environment CubeSub.identity).run = none := by
  refine ⟨rfl, ?_⟩
  have reading := beta resultMotive wrongBody environment CubeSub.identity
  have rejected : principal resultMotive wrongBody environment CubeSub.identity = none := rfl
  rw [rejected] at reading
  cases result : (execute resultMotive wrongBody environment CubeSub.identity).run
  · rfl
  · rw [result] at reading
    contradiction

end Example

end NatCubical.Glue.Sections.OpenDependentResult
