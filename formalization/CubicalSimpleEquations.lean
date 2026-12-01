import CubicalSymbolicEvaluation

namespace NatCubical.SimpleFunctions

open BoundSides (Covers Eqn Expr Profile Typed)

def OpenNativeCode.applyTo (value : OpenNativeCode n d) (args : Fin n → Term Γ d .nat) : Term Γ d .nat :=
  .natOp value.code value.typed args

/-- Equations on the intrinsic simple syntax over one chart. The two native
    interface rules evaluate a variable payload and compose substitutions
    when each inner code is fed the same finite family of ordinary terms. -/
inductive SimpleEq {d : Nat} : Profile d → {Γ : List Ty} → {A : Ty} → Term Γ d A → Term Γ d A → Prop
  | refl (term : Term Γ d A) : SimpleEq chart term term
  | symm : SimpleEq chart left right → SimpleEq chart right left
  | trans : SimpleEq chart first middle → SimpleEq chart middle last → SimpleEq chart first last
  | restrict : Covers outer inner → SimpleEq inner left right → SimpleEq outer left right
  | empty (invalid : ¬ CCHMGeometry.Consistent (BoundSides.signed chart))
      (left right : Term Γ d A) : SimpleEq chart left right
  | lam {left right : Term (A :: Γ) d B} : SimpleEq chart left right → SimpleEq chart (.lam left) (.lam right)
  | app {left right : Term Γ d (.arrow A B)} {a b : Term Γ d A} :
      SimpleEq chart left right → SimpleEq chart a b → SimpleEq chart (.app left a) (.app right b)
  | beta (body : Term (A :: Γ) d B) (argument : Term Γ d A) :
      SimpleEq chart (.app (.lam body) argument) (SimpleFunctions.beta body argument)
  | eta (function : Term Γ d (.arrow A B)) :
      SimpleEq chart (.lam (.app function.weaken (.var .here))) function
  | subst {left right : Term Γ d A} (same : SimpleEq chart left right) (env : Environment Γ Δ d) :
      SimpleEq chart (left.subst env) (right.subst env)
  | natArgs (code : Expr n d) (typed : Typed code) {left right : Fin n → Term Γ d .nat} :
      (∀ i, SimpleEq chart (left i) (right i)) → SimpleEq chart (.natOp code typed left) (.natOp code typed right)
  | payload {left right : Expr n d} (same : Eqn chart left right) (args : Fin n → Term Γ d .nat) :
      SimpleEq chart (.natOp left same.typed.left args) (.natOp right same.typed.right args)
  | input (i : Fin n) (args : Fin n → Term Γ d .nat) :
      SimpleEq chart (.natOp (.var i) (.var i) args) (args i)
  | fusion (outer : OpenNativeCode n d) (children : Fin n → OpenNativeCode m d)
      (args : Fin m → Term Γ d .nat) :
      SimpleEq chart (outer.applyTo (fun i => (children i).applyTo args))
        ((OpenNativeCode.instantiate outer.code outer.typed children).applyTo args)

private theorem evalSymbolic_fusion (outer : OpenNativeCode n d) (children : Fin n → OpenNativeCode m d)
    (args : Fin m → Term Γ d .nat) (values : SymbolicValuation v d Γ) :
    (outer.applyTo (fun i => (children i).applyTo args)).evalSymbolic values =
      ((OpenNativeCode.instantiate outer.code outer.typed children).applyTo args).evalSymbolic values := by
  let interpreted := fun i => ((args i).evalSymbolic values).code
  apply OpenNativeCode.ext_code
  change BoundSides.replace (fun i => BoundSides.replace interpreted (children i).code) outer.code =
    BoundSides.replace interpreted (BoundSides.replace (fun i => (children i).code) outer.code)
  exact (BoundSides.replace_compose outer.code (fun i => (children i).code) interpreted).symm

private theorem symbolicEmpty {access : ChartAccess d} {chart : Profile d} (invalid : ¬ CCHMGeometry.Consistent (BoundSides.signed chart))
    (left right : SymbolicValue v d A) : SymbolicRelatedWith access chart A left right := by
  induction A generalizing chart with
  | nat => exact Eqn.empty invalid left.typed right.typed
  | arrow domain codomain _ resultIH =>
    intro refined covered x y _
    exact resultIH (fun valid => invalid ((access.covers covered).consistent valid)) (left x) (right y)

/-- Soundness is relative to every refinement of the declared chart, and
    compares related valuations. This lets restriction and lambda commute. -/
theorem SimpleEq.evalSymbolic_soundWith {access : ChartAccess d} {chart : Profile d} {left right : Term Γ d A}
    (same : SimpleEq chart left right) {refined : Profile d} (covered : Covers refined chart)
    {first second : SymbolicValuation v d Γ} (values : RelatedValuationsWith access refined first second) :
    SymbolicRelatedWith access refined A (left.evalSymbolic first) (right.evalSymbolic second) := by
  induction same generalizing refined with
  | refl term => exact term.evalSymbolic_relatedWith values
  | symm _ ih => exact (ih covered (fun name => (values name).symm)).symm
  | trans _ _ firstIH secondIH =>
    have diagonal : RelatedValuationsWith access refined first first := fun name => (values name).trans (values name).symm
    exact (firstIH covered diagonal).trans (secondIH covered values)
  | restrict refines _ ih => exact ih (covered.trans refines) values
  | empty invalid left right => exact symbolicEmpty (fun valid => invalid (covered.consistent valid)) _ _
  | lam _ ih =>
    intro next refines a b arguments
    exact ih ((access.covers refines).trans covered) (values.extend refines arguments)
  | app _ _ fIH aIH => exact (fIH covered values) (access.refl _) (aIH covered values)
  | beta body argument =>
    rw [evalSymbolic_beta body argument first]
    exact (SimpleFunctions.beta body argument).evalSymbolic_relatedWith values
  | eta function =>
    rw [evalSymbolic_eta function first]
    exact function.evalSymbolic_relatedWith values
  | subst _ env ih =>
    rw [Term.evalSymbolic_subst, Term.evalSymbolic_subst]
    exact ih covered (fun name => (env name).evalSymbolic_relatedWith values)
  | natArgs code typed _ ih =>
    exact BoundSides.replaceEnv_chart_eqn code typed _ _ refined (fun i => ih i covered values)
  | payload same args =>
    exact (BoundSides.replaceEnv_chart_eqn _ same.typed.left _ _ refined
        (fun i => (args i).evalSymbolic_relatedWith values)).trans
      ((same.restrict covered).replaceTerms _ (fun i => ((args i).evalSymbolic second).typed))
  | input i args => exact (args i).evalSymbolic_relatedWith values
  | fusion outer children args =>
    rw [evalSymbolic_fusion outer children args first]
    exact ((OpenNativeCode.instantiate outer.code outer.typed children).applyTo args).evalSymbolic_relatedWith values


theorem SimpleEq.evalSymbolic_sound {chart : Profile d} {left right : Term Γ d A}
    (same : SimpleEq chart left right) {refined : Profile d} (covered : Covers refined chart)
    {first second : SymbolicValuation v d Γ} (values : RelatedValuations refined first second) :
    SymbolicRelated refined A (left.evalSymbolic first) (right.evalSymbolic second) :=
  same.evalSymbolic_soundWith covered values

theorem SimpleEq.natArg (code : Expr n d) (typed : Typed code)
    (args : Fin n → Term Γ d .nat) (i : Fin n) {result : Term Γ d .nat}
    (changed : SimpleEq chart (args i) result) :
    SimpleEq chart (.natOp code typed args) (.natOp code typed (updateNatArg args i result)) := by
  apply SimpleEq.natArgs code typed
  intro j
  by_cases chosen : j = i
  · subst j
    simpa [updateNatArg] using changed
  · simpa [updateNatArg, chosen] using (SimpleEq.refl (chart := chart) (args j))

theorem BetaStep.simpleEq (chart : Profile d) {left right : Term Γ d A} (step : BetaStep left right) :
    SimpleEq chart left right := by
  induction step with
  | head body argument => exact .beta body argument
  | lam _ ih => exact .lam (ih chart)
  | appFun _ ih => exact .app (ih chart) (.refl _)
  | appArg _ ih => exact .app (.refl _) (ih chart)
  | natArg code typed i _ ih => exact SimpleEq.natArg code typed _ i (ih chart)

theorem BetaSteps.simpleEq (chart : Profile d) {left right : Term Γ d A} (path : BetaSteps left right) :
    SimpleEq chart left right := by
  induction path with
  | refl => exact .refl _
  | more step _ ih => exact (step.simpleEq chart).trans ih

end NatCubical.SimpleFunctions
