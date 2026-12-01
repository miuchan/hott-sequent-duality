import CubicalBetaNormalization

namespace NatCubical.SimpleFunctions

open BoundSides (Covers Eqn Expr Profile Typed)

structure OpenNativeCode (v d : Nat) where
  code : Expr v d
  typed : Typed code

def OpenNativeCode.instantiate (code : Expr n d) (typed : Typed code)
    (inputs : Fin n → OpenNativeCode v d) : OpenNativeCode v d :=
  ⟨BoundSides.replace (fun i => (inputs i).code) code,
    typed.replaceTerms _ (fun i => (inputs i).typed)⟩

theorem OpenNativeCode.ext_code {left right : OpenNativeCode v d} (same : left.code = right.code) :
    left = right := by
  cases left
  cases right
  cases same
  rfl

def SymbolicValue (v d : Nat) : Ty → Type
  | .nat => OpenNativeCode v d
  | .arrow A B => SymbolicValue v d A → SymbolicValue v d B

abbrev SymbolicValuation (v d : Nat) (Γ : List Ty) := ∀ {A}, Var Γ A → SymbolicValue v d A

def SymbolicValuation.extend (values : SymbolicValuation v d Γ) (input : SymbolicValue v d A) :
    SymbolicValuation v d (A :: Γ) :=
  fun {_} name => match name with
    | .here => input
    | .there earlier => values earlier

/-- Evaluation with a common family of symbolic Nat variables in the ground
    values. Native payloads are interpreted by checked cubical substitution. -/
def Term.evalSymbolic (values : SymbolicValuation v d Γ) : Term Γ d A → SymbolicValue v d A
  | .var name => values name
  | .lam body => fun input => body.evalSymbolic (values.extend input)
  | .app function argument => function.evalSymbolic values (argument.evalSymbolic values)
  | .natOp code typed args =>
    OpenNativeCode.instantiate code typed (fun i => (args i).evalSymbolic values)

private theorem SymbolicValuation.rename_extend (values : SymbolicValuation v d Δ) (names : Renaming Γ Δ)
    (input : SymbolicValue v d A) :
    (fun {T} (name : Var (A :: Γ) T) => (values.extend input) (names.lift name)) =
      (SymbolicValuation.extend (fun {_} name => values (names name)) input : SymbolicValuation v d (A :: Γ)) := by
  funext type name
  cases name <;> rfl

theorem Term.evalSymbolic_rename (term : Term Γ d A) (names : Renaming Γ Δ) (values : SymbolicValuation v d Δ) :
    (term.rename names).evalSymbolic values = term.evalSymbolic (fun {_} name => values (names name)) := by
  induction term generalizing Δ with
  | var name => rfl
  | lam body ih =>
    funext argument
    simp only [Term.rename, Term.evalSymbolic, ih, SymbolicValuation.rename_extend]
  | app f a fIH aIH => simp only [Term.rename, Term.evalSymbolic, fIH, aIH]
  | natOp code typed args ih =>
    simp only [Term.rename, Term.evalSymbolic, ih]
    rfl

theorem SymbolicValuation.subst_extend (values : SymbolicValuation v d Δ) (env : Environment Γ Δ d)
    (input : SymbolicValue v d A) :
    (fun {T} (name : Var (A :: Γ) T) => (env.lift name).evalSymbolic (values.extend input)) =
      (SymbolicValuation.extend (fun {_} name => (env name).evalSymbolic values) input : SymbolicValuation v d (A :: Γ)) := by
  funext type name
  cases name with
  | here => rfl
  | there earlier => exact (env earlier).evalSymbolic_rename Var.there (values.extend input)

theorem Term.evalSymbolic_subst (term : Term Γ d A) (env : Environment Γ Δ d)
    (values : SymbolicValuation v d Δ) :
    (term.subst env).evalSymbolic values = term.evalSymbolic (fun {_} name => (env name).evalSymbolic values) := by
  induction term generalizing Δ with
  | var name => rfl
  | lam body ih =>
    funext argument
    simp only [Term.subst, Term.evalSymbolic, ih, SymbolicValuation.subst_extend]
  | app f a fIH aIH => simp only [Term.subst, Term.evalSymbolic, fIH, aIH]
  | natOp code typed args ih =>
    simp only [Term.subst, Term.evalSymbolic, ih]
    rfl

theorem evalSymbolic_beta (body : Term (A :: Γ) d B) (argument : Term Γ d A)
    (values : SymbolicValuation v d Γ) :
    (Term.app (.lam body) argument).evalSymbolic values = (beta body argument).evalSymbolic values := by
  rw [beta, Term.evalSymbolic_subst]
  change body.evalSymbolic (values.extend (argument.evalSymbolic values)) = _
  congr 1
  funext type name
  cases name <;> rfl

theorem evalSymbolic_eta (function : Term Γ d (.arrow A B)) (values : SymbolicValuation v d Γ) :
    (Term.lam (.app function.weaken (.var .here))).evalSymbolic values = function.evalSymbolic values := by
  funext argument
  change function.weaken.evalSymbolic (values.extend argument) argument = _
  rw [Term.weaken, Term.evalSymbolic_rename]
  rfl

theorem BetaStep.evalSymbolic_eq {left right : Term Γ d A} (step : BetaStep left right) :
    ∀ values : SymbolicValuation v d Γ, left.evalSymbolic values = right.evalSymbolic values := by
  induction step with
  | head body argument => exact evalSymbolic_beta body argument
  | lam _ ih =>
    intro values
    funext argument
    exact ih (values.extend argument)
  | appFun _ ih => intro values; simp only [Term.evalSymbolic, ih values]
  | appArg _ ih => intro values; simp only [Term.evalSymbolic, ih values]
  | natArg code typed index move ih =>
    intro values
    simp only [Term.evalSymbolic]
    apply congrArg (OpenNativeCode.instantiate code typed)
    funext slot
    by_cases chosen : slot = index
    · subst slot
      simpa [updateNatArg] using ih values
    · simp [updateNatArg, chosen]

theorem BetaSteps.evalSymbolic_eq {left right : Term Γ d A} (path : BetaSteps left right)
    (values : SymbolicValuation v d Γ) : left.evalSymbolic values = right.evalSymbolic values := by
  induction path with
  | refl => rfl
  | more step _ ih => exact (step.evalSymbolic_eq values).trans ih

/-- Specify which chart restrictions are tested by semantic functions.
    Ordinary refinement and the single-chart interpretation use the same
    evaluation and substitution proofs. -/
structure ChartAccess (d : Nat) where
  reaches : Profile d → Profile d → Prop
  refl (chart : Profile d) : reaches chart chart
  trans {a b c : Profile d} : reaches a b → reaches b c → reaches a c
  covers {outer inner : Profile d} : reaches outer inner → Covers outer inner

def chartRefinements (d : Nat) : ChartAccess d :=
  ⟨Covers, fun _ _ member => member, Covers.trans, id⟩

def singleChart (d : Nat) : ChartAccess d :=
  ⟨Eq, Eq.refl, Eq.trans, fun same => same ▸ fun _ member => member⟩

/-- At Nat compare checked cubical codes on the current chart. Function
    comparison tests related arguments on refinements allowed by `access`. -/
def SymbolicRelatedWith (access : ChartAccess d) (chart : Profile d) : (A : Ty) → SymbolicValue v d A → SymbolicValue v d A → Prop
  | .nat, left, right => Eqn chart left.code right.code
  | .arrow A B, left, right => ∀ {refined}, access.reaches refined chart →
    ∀ {x y : SymbolicValue v d A}, SymbolicRelatedWith access refined A x y → SymbolicRelatedWith access refined B (left x) (right y)

theorem SymbolicRelatedWith.restrict {access : ChartAccess d} {outer inner : Profile d} (covered : access.reaches outer inner)
    {left right : SymbolicValue v d A} (related : SymbolicRelatedWith access inner A left right) :
    SymbolicRelatedWith access outer A left right := by
  cases A with
  | nat => exact Eqn.restrict (access.covers covered) related
  | arrow _ _ =>
    intro refined finer x y args
    exact related (access.trans finer covered) args

private theorem symbolicLaws (v : Nat) (access : ChartAccess d) (A : Ty) :
    (∀ {chart} {a b : SymbolicValue v d A}, SymbolicRelatedWith access chart A a b → SymbolicRelatedWith access chart A b a) ∧
    (∀ {chart} {a b c : SymbolicValue v d A}, SymbolicRelatedWith access chart A a b →
      SymbolicRelatedWith access chart A b c → SymbolicRelatedWith access chart A a c) := by
  induction A with
  | nat => exact ⟨Eqn.symm, Eqn.trans⟩
  | arrow A B input output =>
    constructor
    · intro _ _ _ functions _ refines a b args
      exact output.1 (functions refines (input.1 args))
    · intro _ _ _ _ first second _ refines a b args
      have self := input.2 args (input.1 args)
      exact output.2 (first refines self) (second refines args)

theorem SymbolicRelatedWith.symm {access : ChartAccess d} {chart : Profile d} {left right : SymbolicValue v d A}
    (related : SymbolicRelatedWith access chart A left right) : SymbolicRelatedWith access chart A right left :=
  (symbolicLaws v access A).1 related

theorem SymbolicRelatedWith.trans {access : ChartAccess d} {chart : Profile d} {left middle right : SymbolicValue v d A}
    (first : SymbolicRelatedWith access chart A left middle) (second : SymbolicRelatedWith access chart A middle right) :
    SymbolicRelatedWith access chart A left right := (symbolicLaws v access A).2 first second

abbrev RelatedValuationsWith (access : ChartAccess d) (chart : Profile d) (left right : SymbolicValuation v d Γ) :=
  ∀ {A} (name : Var Γ A), SymbolicRelatedWith access chart A (left name) (right name)

theorem RelatedValuationsWith.extend {access : ChartAccess d} {chart refined : Profile d} {left right : SymbolicValuation v d Γ}
    (related : RelatedValuationsWith access chart left right) (covered : access.reaches refined chart)
    {a b : SymbolicValue v d A} (argument : SymbolicRelatedWith access refined A a b) :
    RelatedValuationsWith access refined (left.extend a) (right.extend b) := by
  intro T name
  cases name with
  | here => exact argument
  | there earlier => exact (related earlier).restrict covered

theorem Term.evalSymbolic_relatedWith {access : ChartAccess d} (term : Term Γ d A) {chart : Profile d}
    {left right : SymbolicValuation v d Γ} (related : RelatedValuationsWith access chart left right) :
    SymbolicRelatedWith access chart A (term.evalSymbolic left) (term.evalSymbolic right) := by
  induction term with
  | var name => exact related name
  | lam body ih =>
    intro refined covered a b argument
    exact ih (related.extend covered argument)
  | app f a fIH aIH => exact (fIH related) (access.refl _) (aIH related)
  | natOp code typed args ih =>
    exact BoundSides.replaceEnv_chart_eqn code typed _ _ chart (fun i => ih i related)


abbrev SymbolicRelated (chart : Profile d) (A : Ty) (left right : SymbolicValue v d A) :=
  SymbolicRelatedWith (chartRefinements d) chart A left right

abbrev RelatedValuations (chart : Profile d) (left right : SymbolicValuation v d Γ) :=
  RelatedValuationsWith (chartRefinements d) chart left right

theorem SymbolicRelated.restrict {outer inner : Profile d} (covered : Covers outer inner)
    {left right : SymbolicValue v d A} (related : SymbolicRelated inner A left right) :
    SymbolicRelated outer A left right := SymbolicRelatedWith.restrict covered related

theorem SymbolicRelated.symm {chart : Profile d} {left right : SymbolicValue v d A}
    (related : SymbolicRelated chart A left right) : SymbolicRelated chart A right left :=
  SymbolicRelatedWith.symm related

theorem SymbolicRelated.trans {chart : Profile d} {left middle right : SymbolicValue v d A}
    (first : SymbolicRelated chart A left middle) (second : SymbolicRelated chart A middle right) :
    SymbolicRelated chart A left right := SymbolicRelatedWith.trans first second

theorem RelatedValuations.extend {chart refined : Profile d} {left right : SymbolicValuation v d Γ}
    (related : RelatedValuations chart left right) (covered : Covers refined chart)
    {a b : SymbolicValue v d A} (argument : SymbolicRelated refined A a b) :
    RelatedValuations refined (left.extend a) (right.extend b) :=
  RelatedValuationsWith.extend related covered argument

theorem Term.evalSymbolic_related (term : Term Γ d A) {chart : Profile d}
    {left right : SymbolicValuation v d Γ} (related : RelatedValuations chart left right) :
    SymbolicRelated chart A (term.evalSymbolic left) (term.evalSymbolic right) :=
  term.evalSymbolic_relatedWith related

end NatCubical.SimpleFunctions
