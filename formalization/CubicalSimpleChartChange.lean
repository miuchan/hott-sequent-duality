import CubicalSimpleEquations

namespace NatCubical.SimpleFunctions

open BoundSides (Covers CubeSub Eqn Profile)

/-- A target chart forces the source chart pulled back along a cube map. -/
abbrev ChartImage (sub : CubeSub d e) (source : Profile d) (target : Profile e) : Prop :=
  ∃ pulled ∈ BoundSides.pullCube sub source, Covers target pulled

def OpenNativeCode.reindex (value : OpenNativeCode n d) (sub : CubeSub d e) : OpenNativeCode n e :=
  ⟨BoundSides.substituteCube sub value.code, value.typed.substituteCube sub⟩

theorem OpenNativeCode.applyTo_reindex (value : OpenNativeCode n d) (sub : CubeSub d e)
    (args : Fin n → Term Γ d .nat) :
    (value.applyTo args).reindex sub = (value.reindex sub).applyTo (fun i => (args i).reindex sub) := rfl

theorem OpenNativeCode.instantiate_reindex (outer : OpenNativeCode n d) (sub : CubeSub d e)
    (children : Fin n → OpenNativeCode m d) :
    (OpenNativeCode.instantiate outer.code outer.typed children).reindex sub =
      OpenNativeCode.instantiate (outer.reindex sub).code (outer.reindex sub).typed
        (fun i => (children i).reindex sub) := by
  apply OpenNativeCode.ext_code
  exact BoundSides.replace_substituteCube outer.code (fun i => (children i).code) sub

/-- A source equation reindexes whenever the target chart forces its
    pulled-back source chart. This includes fusion inside native boxes. -/
theorem SimpleEq.reindex {source : Profile d} {left right : Term Γ d A}
    (same : SimpleEq source left right) (sub : CubeSub d e) {target : Profile e}
    (forced : ChartImage sub source target) :
    SimpleEq target (left.reindex sub) (right.reindex sub) := by
  induction same generalizing e with
  | refl term => exact .refl _
  | symm _ ih => exact (ih sub forced).symm
  | trans _ _ firstIH secondIH => exact (firstIH sub forced).trans (secondIH sub forced)
  | restrict covered _ ih => exact ih sub (BoundSides.pullCube_restrict sub covered forced)
  | empty invalid left right => exact .empty (BoundSides.pullCube_inconsistent sub invalid forced) _ _
  | lam _ ih => exact .lam (ih sub forced)
  | app _ _ functionIH argumentIH => exact .app (functionIH sub forced) (argumentIH sub forced)
  | beta body argument =>
    rw [beta_reindex]
    exact .beta (body.reindex sub) (argument.reindex sub)
  | eta function =>
    simpa only [Term.reindex, Term.weaken, Term.reindex_rename] using
      (SimpleEq.eta (chart := target) (function.reindex sub))
  | subst _ env ih =>
    rw [Term.reindex_subst, Term.reindex_subst]
    exact (ih sub forced).subst (fun {_} name => (env name).reindex sub)
  | natArgs code typed _ ih => exact .natArgs _ (typed.substituteCube sub) (fun i => ih i sub forced)
  | payload eq args => exact .payload (eq.substituteCube sub forced) (fun i => (args i).reindex sub)
  | input index args => exact .input index (fun i => (args i).reindex sub)
  | fusion outer children args =>
    simp only [OpenNativeCode.applyTo_reindex, OpenNativeCode.instantiate_reindex]
    exact .fusion (outer.reindex sub) (fun i => (children i).reindex sub) (fun i => (args i).reindex sub)

private theorem Term.rename_substitution (term : Term Γ d A) (names : Renaming Γ Δ) :
    term.rename names = term.subst (fun {_} name => .var (names name)) := by
  have law := term.subst_rename names (Environment.identity (Γ := Δ))
  simpa only [Term.subst_identity, Environment.identity] using law

theorem SimpleEq.rename {chart : Profile d} {left right : Term Γ d A}
    (same : SimpleEq chart left right) (names : Renaming Γ Δ) :
    SimpleEq chart (left.rename names) (right.rename names) := by
  rw [left.rename_substitution, right.rename_substitution]
  exact same.subst (fun {_} name => .var (names name))

theorem Term.subst_simpleEq {chart : Profile d} (term : Term Γ d A) (first next : Environment Γ Δ d)
    (related : ∀ {B} (name : Var Γ B), SimpleEq chart (first name) (next name)) :
    SimpleEq chart (term.subst first) (term.subst next) := by
  induction term generalizing Δ with
  | var name => exact related name
  | lam body ih =>
    apply SimpleEq.lam (ih first.lift next.lift ?_)
    intro type name
    cases name with
    | here => exact .refl _
    | there old => exact (related old).rename Var.there
  | app function argument functionIH argumentIH =>
    exact .app (functionIH first next related) (argumentIH first next related)
  | natOp code typed arguments ih => exact .natArgs code typed (fun i => ih i first next related)

theorem SimpleEq.subst_related {chart : Profile d} {left right : Term Γ d A}
    (same : SimpleEq chart left right) (first next : Environment Γ Δ d)
    (related : ∀ {B} (name : Var Γ B), SimpleEq chart (first name) (next name)) :
    SimpleEq chart (left.subst first) (right.subst next) :=
  (same.subst first).trans (right.subst_simpleEq first next related)

theorem SimpleEq.beta_congr {chart : Profile d} {left right : Term (A :: Γ) d B} {a b : Term Γ d A}
    (body : SimpleEq chart left right) (arg : SimpleEq chart a b) :
    SimpleEq chart (SimpleFunctions.beta left a) (SimpleFunctions.beta right b) := by
  apply body.subst_related
  intro type name
  cases name with
  | here => exact arg
  | there _ => exact .refl _

end NatCubical.SimpleFunctions
