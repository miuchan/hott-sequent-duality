import CubicalSimpleFunctions

namespace NatCubical.SimpleFunctions

/-- Replace one ordinary argument of a native Nat operation. -/
def updateNatArg (arguments : Fin n → Term Γ d .nat) (index : Fin n)
    (result : Term Γ d .nat) : Fin n → Term Γ d .nat :=
  fun j => if j = index then result else arguments j

/-- Ordinary typed beta, closed under lambda, application and a single
    argument of a native Nat operation. The native code is unchanged. -/
inductive BetaStep : {Γ : List Ty} → {d : Nat} → {A : Ty} → Term Γ d A → Term Γ d A → Prop
  | head (body : Term (A :: Γ) d B) (argument : Term Γ d A) :
      BetaStep (.app (.lam body) argument) (beta body argument)
  | lam {left right : Term (A :: Γ) d B} :
      BetaStep left right → BetaStep (.lam left) (.lam right)
  | appFun {left right : Term Γ d (.arrow A B)} {argument : Term Γ d A} :
      BetaStep left right → BetaStep (.app left argument) (.app right argument)
  | appArg {function : Term Γ d (.arrow A B)} {left right : Term Γ d A} :
      BetaStep left right → BetaStep (.app function left) (.app function right)
  | natArg (code : BoundSides.Expr n d) (typed : BoundSides.Typed code)
      {arguments : Fin n → Term Γ d .nat} (index : Fin n) {result : Term Γ d .nat} :
      BetaStep (arguments index) result →
      BetaStep (.natOp code typed arguments) (.natOp code typed (updateNatArg arguments index result))

/-- An ordinary beta step preserves the simple-function denotation in
    every valuation, including inside a native Nat argument. -/
theorem BetaStep.denote_eq {left right : Term Γ d A} (step : BetaStep left right) :
    ∀ values : Valuation Γ d, left.denote values = right.denote values := by
  induction step with
  | head body argument =>
    exact denote_beta body argument
  | lam _ ih =>
    intro values
    funext argument
    exact ih (values.extend argument)
  | appFun _ ih =>
    intro values
    simp only [Term.denote, ih values]
  | appArg _ ih =>
    intro values
    simp only [Term.denote, ih values]
  | @natArg n dimensions context code typed arguments index result _ ih =>
    intro values
    have same : (fun i => (arguments i).denote values) =
        (fun i => (updateNatArg arguments index result i).denote values) := by
      funext i
      by_cases selected : i = index
      · subst i
        simpa [updateNatArg] using ih values
      · simp [updateNatArg, selected]
    simp only [Term.denote]
    rw [same]

end NatCubical.SimpleFunctions
