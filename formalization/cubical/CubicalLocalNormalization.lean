import CubicalDependentContexts
import CubicalDependentNormalization

namespace NatCubical.DependentVectors

open SimpleFunctions (Environment OpenNativeCode ReductionPath SymbolicValuation SymbolicValue Ty)

/-- Contextual reduction of terms with local dependent hypotheses.
    The exact cut uses both the weakened telescope and the instantiated
    result family. Checked ordinary Nat indices remain fixed within steps. -/
inductive LocalContextStep : {Γ : List Ty} → {d : Nat} → {ctx : LocalContext Γ d} →
    {type : Family Γ d} → LocalTerm Γ d ctx type → LocalTerm Γ d ctx type → Prop
  | beta {ctx : LocalContext Γ d} {lifted : LocalContext (.nat :: Γ) d} {body : Family (.nat :: Γ) d}
      (value : LocalTerm (.nat :: Γ) d lifted body) (extension : ctx.weakenNat = lifted)
      (index : NatIndex Γ d) (cut : body.instantiate index = result) :
      LocalContextStep ((LocalTerm.lamOf value extension).appOf index cut)
        (((value.castContext extension.symm).headCut index).castFamily cut)
  | replicateZero (length : NatIndex Γ d) (guard : natZero = length) (value : LocalTerm Γ d ctx (.base .nat)) :
      LocalContextStep (.replicate length value) (.inherited (.nilOf length guard))
  | replicateSucc (length : NatIndex Γ d) (value : LocalTerm Γ d ctx (.base .nat)) :
      LocalContextStep (.replicate (natSucc length) value) (.cons value (.replicate length value))
  | headCons (first : LocalTerm Γ d ctx (.base .nat)) (rest : LocalTerm Γ d ctx (.vec length)) :
      LocalContextStep (.head (.cons first rest)) first
  | tailCons (first : LocalTerm Γ d ctx (.base .nat)) (rest : LocalTerm Γ d ctx (.vec length)) :
      LocalContextStep (.tail (.cons first rest)) rest
  | inherited {left right : Term Γ d type} :
      ContextStep left right → LocalContextStep (.inherited (ctx := ctx) left) (.inherited right)
  | lamOf {ctx : LocalContext Γ d} {left right : LocalTerm (.nat :: Γ) d lifted body} (extension : ctx.weakenNat = lifted) :
      LocalContextStep left right → LocalContextStep (.lamOf left extension) (.lamOf right extension)
  | appOf {left right : LocalTerm Γ d ctx (.piNat body)} (index : NatIndex Γ d)
      (cut : body.instantiate index = result) :
      LocalContextStep left right → LocalContextStep (.appOf left index cut) (.appOf right index cut)
  | replicate {left right : LocalTerm Γ d ctx (.base .nat)} (length : NatIndex Γ d) :
      LocalContextStep left right → LocalContextStep (.replicate length left) (.replicate length right)
  | consHead {left right : LocalTerm Γ d ctx (.base .nat)} (rest : LocalTerm Γ d ctx (.vec length)) :
      LocalContextStep left right → LocalContextStep (.cons left rest) (.cons right rest)
  | consTail {left right : LocalTerm Γ d ctx (.vec length)} (first : LocalTerm Γ d ctx (.base .nat)) :
      LocalContextStep left right → LocalContextStep (.cons first left) (.cons first right)
  | head {left right : LocalTerm Γ d ctx (.vec (natSucc length))} :
      LocalContextStep left right → LocalContextStep (.head left) (.head right)
  | tail {left right : LocalTerm Γ d ctx (.vec (natSucc length))} :
      LocalContextStep left right → LocalContextStep (.tail left) (.tail right)

abbrev LocalContextSteps {Γ : List Ty} {d : Nat} {ctx : LocalContext Γ d} {type : Family Γ d} :=
  ReductionPath (LocalContextStep : LocalTerm Γ d ctx type → LocalTerm Γ d ctx type → Prop)

theorem LocalStep.toContext {left right : LocalTerm Γ d ctx type} (step : LocalStep left right) :
    LocalContextStep left right := by
  cases step with
  | beta value index => exact .beta value rfl index rfl
  | headCons first rest => exact .headCons first rest
  | tailCons first rest => exact .tailCons first rest

theorem LocalContextStep.castContext {left right : LocalTerm Γ d ctx type} (step : LocalContextStep left right)
    (same : ctx = next) : LocalContextStep (left.castContext same) (right.castContext same) := by
  cases same
  exact step

theorem LocalContextStep.castFamily {left right : LocalTerm Γ d ctx type} (step : LocalContextStep left right)
    (same : type = next) : LocalContextStep (left.castFamily same) (right.castFamily same) := by
  cases same
  exact step

private def pushFuture (first : OpenNativeCode v d) (rest : Nat → OpenNativeCode v d) : Nat → OpenNativeCode v d
  | 0 => first
  | n+1 => rest n

/-- Future inputs resolve the ordinary Nat binders. Actual telescope
    variables are neutral, and embedded inherited steps use their own
    strict cost with the same ordinary valuation and future inputs. -/
def LocalTerm.contextCost (numbers : Fin v → Nat) :
    (values : SymbolicValuation v d Γ) → (future : Nat → OpenNativeCode v d) → LocalTerm Γ d ctx type → Nat
  | values, future, .inherited term => term.contextCost numbers values future
  | _, _, .var _ => 1
  | values, future, .replicate length value =>
    (indexValue numbers values length + 1) * (value.contextCost numbers values future + 2) + 1
  | values, future, .cons first rest =>
    first.contextCost numbers values future + rest.contextCost numbers values future + 1
  | values, future, .head value => value.contextCost numbers values future + 1
  | values, future, .tail value => value.contextCost numbers values future + 1
  | values, future, .lamOf body _ =>
    body.contextCost numbers (values.extend (A := .nat) (future 0)) (fun n => future (n+1)) + 1
  | values, future, .appOf function index _ =>
    function.contextCost numbers values (pushFuture (index.evalSymbolic values) future) + 1

theorem LocalTerm.contextCost_castContext {term : LocalTerm Γ d ctx type} (same : ctx = next)
    (numbers : Fin v → Nat) (values : SymbolicValuation v d Γ) (future : Nat → OpenNativeCode v d) :
    (term.castContext same).contextCost numbers values future = term.contextCost numbers values future := by
  cases same
  rfl

theorem LocalTerm.contextCost_castFamily {term : LocalTerm Γ d ctx type} (same : type = next)
    (numbers : Fin v → Nat) (values : SymbolicValuation v d Γ) (future : Nat → OpenNativeCode v d) :
    (term.castFamily same).contextCost numbers values future = term.contextCost numbers values future := by
  cases same
  rfl

theorem LocalTerm.contextCost_substOrdinary (term : LocalTerm Γ d ctx type) (env : Environment Γ Δ d)
    (numbers : Fin v → Nat) (values : SymbolicValuation v d Δ) (future : Nat → OpenNativeCode v d) :
    (term.substOrdinary env).contextCost numbers values future =
      term.contextCost numbers (fun {_} name => (env name).evalSymbolic values) future := by
  induction term generalizing Δ with
  | inherited term => exact term.contextCost_subst env numbers values future
  | var name => rfl
  | replicate length value ih =>
    simp only [LocalTerm.substOrdinary, LocalTerm.contextCost, indexValue, SimpleFunctions.Term.evalSymbolic_subst]
    erw [ih env values future]
  | cons first rest ihFirst ihRest =>
    simp only [LocalTerm.substOrdinary, LocalTerm.contextCost]
    erw [ihFirst env values future, ihRest env values future]
  | head value ih =>
    simp only [LocalTerm.substOrdinary, LocalTerm.contextCost]
    erw [ih env values future]
  | tail value ih =>
    simp only [LocalTerm.substOrdinary, LocalTerm.contextCost]
    erw [ih env values future]
  | lamOf value extension ih =>
    simp only [LocalTerm.substOrdinary, LocalTerm.contextCost]
    erw [ih env.lift (values.extend (A := .nat) (future 0)) (fun n => future (n+1)),
      SimpleFunctions.SymbolicValuation.subst_extend (A := .nat) values env (future 0)]
  | appOf function index cut ih =>
    simp only [LocalTerm.substOrdinary, LocalTerm.contextCost]
    erw [ih env values _, SimpleFunctions.Term.evalSymbolic_subst]

private theorem evalSingle_eq (index : NatIndex Γ d) (values : SymbolicValuation v d Γ) :
    (fun {_} name => ((Environment.single index) name).evalSymbolic values :
      SymbolicValuation v d (.nat :: Γ)) =
        @SymbolicValuation.extend v d Γ .nat values (index.evalSymbolic values) := by
  funext type name
  cases name <;> rfl

/-- The exact telescope transport at a principal cut preserves the cost
    of the body evaluated with the cut argument. -/
theorem LocalTerm.contextCost_headCut {ctx : LocalContext Γ d} {type : Family (.nat :: Γ) d}
    (body : LocalTerm (.nat :: Γ) d ctx.weakenNat type) (index : NatIndex Γ d)
    (numbers : Fin v → Nat) (values : SymbolicValuation v d Γ) (future : Nat → OpenNativeCode v d) :
    (body.headCut index).contextCost numbers values future =
      body.contextCost numbers (values.extend (A := .nat) (index.evalSymbolic values)) future := by
  unfold LocalTerm.headCut
  erw [LocalTerm.contextCost_castContext, LocalTerm.contextCost_substOrdinary, evalSingle_eq]

/-- Strict decrease holds for any ordinary valuation, including the
    valuation extended by each possible future lambda argument. -/
theorem LocalContextStep.contextCost_decreases {left right : LocalTerm Γ d ctx type}
    (step : LocalContextStep left right) (numbers : Fin v → Nat)
    (values : SymbolicValuation v d Γ) (future : Nat → OpenNativeCode v d) :
    right.contextCost numbers values future < left.contextCost numbers values future := by
  induction step with
  | beta value extension index cut =>
    erw [LocalTerm.contextCost_castFamily, LocalTerm.contextCost_headCut, LocalTerm.contextCost_castContext]
    simp only [LocalTerm.contextCost, pushFuture]
    let cost := value.contextCost numbers (values.extend (A := .nat) (index.evalSymbolic values)) future
    change cost < cost + 1 + 1
    omega
  | replicateZero length guard value =>
    subst length
    simp only [LocalTerm.contextCost, Term.contextCost, indexValue_zero, Nat.zero_add, Nat.one_mul]
    omega
  | replicateSucc length value =>
    simp only [LocalTerm.contextCost, indexValue_succ, Nat.add_mul, Nat.one_mul]
    omega
  | headCons first rest => simp only [LocalTerm.contextCost]; omega
  | tailCons first rest => simp only [LocalTerm.contextCost]; omega
  | inherited step => exact step.contextCost_decreases numbers values future
  | lamOf extension step ih => exact Nat.add_lt_add_right (ih _ _) 1
  | appOf index cut step ih => exact Nat.add_lt_add_right (ih _ _) 1
  | replicate length step ih =>
    apply Nat.add_lt_add_right
    apply Nat.mul_lt_mul_of_pos_left
    · exact Nat.add_lt_add_right (ih values future) 2
    · exact Nat.zero_lt_succ _
  | consHead rest step ih => simp only [LocalTerm.contextCost]; have := ih values future; omega
  | consTail first step ih => simp only [LocalTerm.contextCost]; have := ih values future; omega
  | head step ih => exact Nat.add_lt_add_right (ih values future) 1
  | tail step ih => exact Nat.add_lt_add_right (ih values future) 1

private def zeroCode : OpenNativeCode 0 d := ⟨.zero, .zero⟩

private def zeroValue (d : Nat) : (type : Ty) → SymbolicValue 0 d type
  | .nat => zeroCode
  | .arrow _ result => fun _ => zeroValue d result

def LocalTerm.contextMeasure (term : LocalTerm Γ d ctx type) : Nat :=
  term.contextCost Fin.elim0 (fun {type} _ => zeroValue d type) (fun _ => zeroCode)

theorem LocalContextStep.measure_decreases {left right : LocalTerm Γ d ctx type} (step : LocalContextStep left right) :
    right.contextMeasure < left.contextMeasure :=
  step.contextCost_decreases Fin.elim0 (fun {type} _ => zeroValue d type) (fun _ => zeroCode)

theorem localContextStep_wellFounded (ctx : LocalContext Γ d) (type : Family Γ d) :
    WellFounded (fun next current : LocalTerm Γ d ctx type => LocalContextStep current next) :=
  Subrelation.wf (fun step => step.measure_decreases) (measure LocalTerm.contextMeasure).wf

theorem exists_localContextNormalForm (term : LocalTerm Γ d ctx type) :
    ∃ normal, LocalContextSteps term normal ∧ ∀ next, ¬ LocalContextStep normal next := by
  induction term using (localContextStep_wellFounded ctx type).induction with
  | h current earlier =>
    by_cases reducible : ∃ next, LocalContextStep current next
    · obtain ⟨next, step⟩ := reducible
      obtain ⟨normal, path, ended⟩ := earlier next step
      exact ⟨normal, .more step path, ended⟩
    · exact ⟨current, .refl current, fun next step => reducible ⟨next, step⟩⟩

namespace Examples

private def functionAndVector (d : Nat) : LocalContext [.nat] d :=
  [.piNat (.vec (natSucc (.var .here))), .vec (natSucc (.var .here))]

private def usesBoth : LocalTerm [.nat, .nat] d (functionAndVector d).weakenNat
    (.vec (natSucc (.var .here))) :=
  .cons (.head ((LocalTerm.var .here).app (.var .here)))
    (.replicate (.var .here) (.head (.var (.there .here))))

example (index : NatIndex [.nat] d) :
    LocalContextStep ((LocalTerm.lam usesBoth).app index) (usesBoth.headCut index) :=
  .beta usesBoth rfl index rfl

end Examples

theorem LocalContextStep.substOrdinary {left right : LocalTerm Γ d ctx type} (step : LocalContextStep left right)
    (env : Environment Γ Δ d) :
    LocalContextStep (left.substOrdinary env) (right.substOrdinary env) := by
  induction step generalizing Δ with
  | beta value extension index cut =>
    rw [LocalTerm.lamOf_headCut_substOrdinary value extension index cut env]
    exact .beta (value.substOrdinary env.lift) _ (index.subst env) _
  | replicateZero length guard value =>
    exact .replicateZero (length.subst env)
      ((natZero_subst env).symm.trans (congrArg (fun term => term.subst env) guard)) (value.substOrdinary env)
  | replicateSucc length value => exact .replicateSucc (length.subst env) (value.substOrdinary env)
  | headCons first rest => exact .headCons (first.substOrdinary env) (rest.substOrdinary env)
  | tailCons first rest => exact .tailCons (first.substOrdinary env) (rest.substOrdinary env)
  | inherited step => exact .inherited (step.subst env)
  | lamOf extension step ih => exact .lamOf _ (ih env.lift)
  | appOf index cut step ih => exact .appOf _ _ (ih env)
  | replicate length step ih => exact .replicate _ (ih env)
  | consHead rest step ih => exact .consHead _ (ih env)
  | consTail first step ih => exact .consTail _ (ih env)
  | head step ih => exact .head (ih env)
  | tail step ih => exact .tail (ih env)

theorem LocalContextStep.headCut {ctx : LocalContext Γ d} {body : Family (.nat :: Γ) d}
    {left right : LocalTerm (.nat :: Γ) d ctx.weakenNat body}
    (step : LocalContextStep left right) (index : NatIndex Γ d) :
    LocalContextStep (left.headCut index) (right.headCut index) :=
  (step.substOrdinary (Environment.single index)).castContext (ctx.weakenNat_instantiate index)

end NatCubical.DependentVectors
